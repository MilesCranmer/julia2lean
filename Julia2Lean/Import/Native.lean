import Lean.Meta.Eval
import Julia2Lean.Import.Dispatch

/-!
# Method choices by compiled code

Which method a call runs depends on many comparisons of types. The compiled interpreter makes them much faster than the
kernel evaluates them. This file reads the exported types and signatures into values for it. No proof rests on that: the
kernel checks each choice.
-/

namespace J2L.Import

open Lean Meta

/-- What the constants that stand for types are. -/
abbrev ReadM := StateRefT (Std.HashMap Name JType) MetaM

/-- `e` as a constructor with its arguments. -/
partial def constructor (e : Expr) : ReadM (Name × Array Expr) := do
  let e := e.consumeMData.headBeta
  -- Lean writes a long list with local definitions.
  if let .letE _ _ v b _ := e then return ← constructor (b.instantiate1 v)
  let .const c _ := e.getAppFn | throwError "no constructor:{indentExpr e}"
  match (← getEnv).find? c with
  | some (.ctorInfo _) => return (c, e.getAppArgs)
  | some (.defnInfo d) => constructor (d.value.beta e.getAppArgs)
  | _ => throwError "no constructor:{indentExpr e}"

def readNat (e : Expr) : ReadM Nat := do
  let some n := e.nat? <|> e.rawNatLit? | throwError "no number:{indentExpr e}"
  return n

def readBool (e : Expr) : ReadM Bool := return (← constructor e).1 == ``Bool.true

def readOption (read : Expr → ReadM α) (e : Expr) : ReadM (Option α) := do
  match ← constructor e with
  | (``Option.some, #[_, x]) => some <$> read x
  | _ => return none

def readList (read : Expr → ReadM α) (e : Expr) : ReadM (List α) := do
  let mut found := #[]
  let mut e := e
  repeat
    let (``List.cons, #[_, x, rest]) ← constructor e | break
    found := found.push (← read x)
    e := rest
  return found.toList

partial def readMap (read : Expr → ReadM α) (e : Expr) : ReadM (IdMap α) := do
  match ← constructor e with
  | (``IdMap.node, #[_, here, zero, one]) => return .node (← readOption read here) (← readMap read zero) (← readMap read one)
  | _ => return .empty

def readBuiltin (e : Expr) : ReadM Builtin := do
  let some (.ctorInfo c) := (← getEnv).find? (← constructor e).1 | throwError "no builtin:{indentExpr e}"
  return .ofNat c.cidx

mutual

partial def readType (e : Expr) : ReadM JType := do
  if let .const c _ := e then if let some t := (← get)[c]? then return t
  let t ← match ← constructor e with
    | (``JType.dt, #[n, ps]) => .dt <$> readNat n <*> readList readParam ps
    | (``JType.union, #[ts]) => .union <$> readList readType ts
    | (``JType.unionAll, #[v, b]) => .unionAll <$> readVar v <*> readType b
    | (``JType.var, #[i]) => .var <$> readNat i
    | (``JType.bottom, _) => pure .bottom
    | (``JType.vararg, #[t, n]) => .vararg <$> readOption readType t <*> readOption readParam n
    | _ => throwError "no type:{indentExpr e}"
  if let .const c _ := e then modify (·.insert c t)
  return t

partial def readParam (e : Expr) : ReadM TParam := do
  match ← constructor e with
  | (``TParam.ty, #[t]) => .ty <$> readType t
  | (``TParam.val, #[v]) => .val <$> readVal v
  | _ => throwError "no type parameter:{indentExpr e}"

partial def readVar (e : Expr) : ReadM TVar := do
  let (_, #[i, n, l, u]) ← constructor e | throwError "no type variable:{indentExpr e}"
  return .mk (← readNat i) (← readNat n) (← readType l) (← readType u)

partial def readVal (e : Expr) : ReadM Val := do
  match ← constructor e with
  | (``Val.bits, #[t, w, b]) =>
    let (``BitVec.ofNat, #[_, n]) := b.getAppFnArgs | throwError "no bits:{indentExpr b}"
    let w ← readNat w
    return .bits (← readType t) w (.ofNat w (← readNat n))
  | (``Val.struct_, #[t, vs]) => .struct_ <$> readType t <*> readList readVal vs
  | (``Val.obj, #[a]) => .obj <$> readNat a
  | (``Val.type_, #[t]) => .type_ <$> readType t
  | (``Val.tvar, #[v]) => .tvar <$> readVar v
  | (``Val.sym, #[i]) => .sym <$> readNat i
  | (``Val.svec, #[vs]) => .svec <$> readList readVal vs
  | (``Val.module_, #[i]) => .module_ <$> readNat i
  | (``Val.typeName, #[i]) => .typeName <$> readNat i
  | (``Val.pointer, #[t, p, x]) =>
    let place ← match ← constructor p with
      | (``Allocation.object, #[i]) => Allocation.object <$> readNat i
      | (``Allocation.layout, #[i]) => Allocation.layout <$> readNat i
      | (``Allocation.session, #[i]) => Allocation.session <$> readNat i
      | _ => throwError "no allocation:{indentExpr p}"
    let (``Offset.mk, #[stride, index]) ← constructor x | throwError "no offset:{indentExpr x}"
    return .pointer (← readType t) place ⟨← readNat stride, ← readNat index⟩
  | (``Val.str, #[bytes]) => .str <$> readList (fun b => return .ofNat (← readNat (b.getArg! 1))) bytes
  | (``Val.builtin, #[b]) => .builtin <$> readBuiltin b
  | _ => throwError "no value:{indentExpr e}"

end

def readKind (e : Expr) : ReadM TypeKind := do
  match ← constructor e with
  | (``TypeKind.primitive, #[n]) => .primitive <$> readNat n
  | (``TypeKind.struct_, #[m]) => .struct_ <$> readBool m
  | (``TypeKind.abstract, _) => return .abstract
  | _ => return .special

/-- The declaration of a type, without what only printing and reflection use. -/
def readTypeName (e : Expr) : ReadM TypeNameDef := do
  let (_, #[_, params, super, kind, fieldNames, fieldTypes, constFields, atomicFields, nInitialized, _]) ← constructor e
    | throwError "no declaration of a type:{indentExpr e}"
  return { name := "", params := ← readList readVar params, super := ← readType super, kind := ← readKind kind
           fieldNames := ← readList readNat fieldNames, fieldTypes := ← readList readType fieldTypes
           constFields := ← readList readNat constFields, atomicFields := ← readList readNat atomicFields
           nInitialized := ← readNat nInitialized }

def readBuiltinType (e : Expr) : ReadM (Builtin × JType) := do
  let (``Prod.mk, #[_, _, b, t]) ← constructor e | throwError "no pair:{indentExpr e}"
  return (← readBuiltin b, ← readType t)

/-- The declaration of a method without its code. -/
def readMethod (e : Expr) : ReadM MethodDef := do
  let (_, #[_, sig, nargs, isva, nsparams, minWorld, maxWorld, moreSpecificThan, _, _]) ← constructor e
    | throwError "no declaration of a method:{indentExpr e}"
  return { name := "", sig := ← readType sig, nargs := ← readNat nargs, isva := ← readBool isva, nsparams := ← readNat nsparams
           minWorld := ← readNat minWorld, maxWorld := ← readNat maxWorld
           moreSpecificThan := ← readList readNat moreSpecificThan, body := none }

/-- What compiled code knows about a world: its types, and where to read its methods. -/
structure NativeWorld where
  world : World
  methods : Expr
  types : Std.HashMap Name JType
  deriving Inhabited

/-- `e` without the constants that stand for types. -/
partial def expanded (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun e => do
    let .const c _ := e | return .continue
    let some (.defnInfo d) := (← getEnv).find? c | return .continue
    return if d.type.isConstOf ``JType then .visit d.value else .continue)

unsafe def readWorldUnsafe (world : Expr) : MetaM NativeWorld := do
  let ((w, methods), types) ← (go).run {}
  return { world := w, methods, types }
where
  go : ReadM (World × Expr) := do
    let (_, args) ← constructor world
    let some fields := getStructureInfo? (← getEnv) ``World | throwError "no fields"
    let field (n : Name) : Expr := args[fields.fieldNames.idxOf n]!
    let wk ← evalExpr WellKnown (mkConst ``WellKnown) (← expanded (field `wk))
    let typenames ← readMap readTypeName (field `typenames)
    let builtinTypes ← readList readBuiltinType (field `builtinTypes)
    return ({ (default : World) with age := ← readNat (field `age), wk, typenames, builtinTypes }, field `methods)

/-- Read the types that `world` declares. -/
@[implemented_by readWorldUnsafe] opaque readWorld (world : Expr) : MetaM NativeWorld

/-- The term at the key `k` of a map. -/
partial def termAt? (map : Expr) (k : Nat) : ReadM (Option Expr) := do
  let (``IdMap.node, #[_, here, zero, one]) ← constructor map | return none
  if k == 0 then
    let (``Option.some, #[_, x]) ← constructor here | return none
    return some x
  termAt? (if k % 2 == 0 then zero else one) (k / 2)

/-- `w` with the methods `ids`. -/
def NativeWorld.withMethods (w : NativeWorld) (ids : List Nat) : ReadM World := do
  let mut methods := .empty
  for id in ids do
    let some m ← termAt? w.methods id | throwError "missing method declaration"
    methods := methods.insert id (← readMethod m)
  return { w.world with methods }

deriving instance ToExpr for Builtin
deriving instance ToExpr for Allocation
deriving instance ToExpr for Offset
deriving instance ToExpr for JType, TParam, TVar, Val

end J2L.Import
