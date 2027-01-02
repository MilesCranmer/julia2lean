import Julia2Lean.Import.Readable
import Julia2Lean.Import.MemoryData

/-!
# Readable values

`DataTy` says how the values of a Lean type are made of numbers. It is used in both directions: an
argument is taken apart into the numbers that the machine starts with, and what the machine returns
is put together again. The structs of a program are Lean structures that `translator/types.jl` wrote.
-/

namespace J2L.Import

open Lean Meta

/-! ## The Lean types written for a program -/

/-- What a Lean type that `import_julia` wrote stands for. -/
inductive DataKind where
  /-- An immutable struct. -/
  | struct
  /-- A mutable struct. -/
  | object
  /-- A number type of its own, such as `Char`: a structure around the unsigned number with its bits. -/
  | bits
  /-- An `@enum` type. `values` has the number of each constructor. -/
  | enum (values : List Int)
  /-- An abstract type: one constructor for each concrete subtype. -/
  | union
  /-- `Type{T}`, whose only value is the type `T`. -/
  | type
  deriving Inhabited

structure DataType where
  name : Name
  /-- The type as Julia writes it. -/
  julia : String
  kind : DataKind
  deriving Inhabited

initialize dataTypes : SimplePersistentEnvExtension DataType (NameMap DataType) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m x => m.insert x.name x
    addImportedFn := fun xss => xss.foldl (init := {}) fun m xs => xs.foldl (init := m) fun m x => m.insert x.name x }

syntax dataKind := &"struct" <|> &"object" <|> &"bits" <|> &"union" <|> &"type" <|> (&"enum" (ppSpace "-"? num)*)

/-- `julia_type T "Point{2, Float64}" struct` records that the structure `T` stands for that Julia type. -/
syntax (name := juliaTypeEntry) "julia_type " ident str dataKind : command

open Elab Command in
@[command_elab juliaTypeEntry] def elabJuliaTypeEntry : CommandElab := fun stx => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload stx[1]
  let some julia := stx[2].isStrLit? | throwUnsupportedSyntax
  let kind := stx[3][0]
  let kind ← match kind.getKind with
    | `token.struct => pure DataKind.struct
    | `token.object => pure DataKind.object
    | `token.bits => pure DataKind.bits
    | `token.union => pure DataKind.union
    | `token.type => pure DataKind.type
    | _ =>
      let word := if kind.isAtom then kind.getAtomVal else kind[0].getAtomVal
      match word with
      | "struct" => pure .struct
      | "object" => pure .object
      | "bits" => pure .bits
      | "union" => pure .union
      | "type" => pure .type
      | "enum" =>
        let numbers := kind[1].getArgs.filterMap fun a =>
          a[1].isNatLit?.map fun n => if a[0].isMissing || a[0].getNumArgs == 0 then (n : Int) else -(n : Int)
        pure (.enum numbers.toList)
      | _ => throwError "unknown kind `{word}`"
  modifyEnv (dataTypes.addEntry · { name, julia, kind })

/-! ## How a value is made -/

inductive DataTy where
  | prim (t : Ty)
  | nothing
  | string
  | symbol
  /-- Two elements or more. -/
  | tuple (parts : List DataTy)
  /-- A structure. Its Julia type is mutable if `object`. -/
  | struct (name : Name) (object : Bool) (parts : List DataTy)
  | bits (name : Name) (p : Prim)
  /-- The only value of the type `Type{T}`. -/
  | typeValue (name : Name)
  /-- A `Vector`. -/
  | vector (t : Ty)
  | matrix (t : Ty)
  | memory (t : Ty)
  /-- One of several constructors, each with nothing or one value. `type` is the Lean type. -/
  | cases (type : Expr) (alternatives : List (Expr × DataTy))
  /-- A constructor of an `@enum` type has no value: Julia stores the number `n` for it. -/
  | enumerator (type : Expr) (width : Nat) (n : Int)
  deriving Inhabited

def Ty.memoryElem (t : Ty) : Expr := match t with
  | .string | .symbol _ => mkApp (mkConst ``Option [0]) t.E
  | _ => t.E

partial def DataTy.E : DataTy → Expr
  | .prim t => t.E
  | .nothing => mkConst ``Unit
  | .string => mkConst ``String
  | .symbol => mkConst ``JuliaSymbol
  | .tuple parts => prodTy (parts.map E)
  | .struct name _ _ | .bits name _ | .typeValue name => mkConst name
  | .cases type _ | .enumerator type _ _ => type
  | .vector t => (Ty.array t).E
  | .matrix t => mkApp (mkConst ``JuliaMatrix) t.E
  | .memory t => mkApp (mkConst ``JuliaMemory) t.memoryElem

/-- The type as Julia writes it. -/
partial def DataTy.julia (env : Environment) : DataTy → String
  | .prim (.int p) => p.name
  | .prim .float64 => "Float64"
  | .prim .float32 => "Float32"
  | .prim .bool => "Bool"
  | .prim .string => "String"
  | .prim (.symbol _) => "Symbol"
  | .prim .unit => "Nothing"
  | .prim (.struct (some name) _) | .prim (.object name _) | .prim (.enumeration name) => ((dataTypes.getState env).find? name).elim name.toString (·.julia)
  | .prim (.choice a b) => s!"Union\{{julia env (.prim a)}, {julia env (.prim b)}}"
  | .prim (.struct none parts) => s!"Tuple\{{", ".intercalate (parts.map fun (_, t) => julia env (.prim t))}}"
  | .prim .count | .prim (.array _) => "Int64"
  | .prim (.vector t) => (DataTy.vector t).julia env
  | .vector t => s!"Vector\{{(DataTy.prim t).julia env}}"
  | .matrix t => s!"Matrix\{{(DataTy.prim t).julia env}}"
  | .memory t => s!"Memory\{{(DataTy.prim t).julia env}}"
  | .nothing => "Nothing"
  | .string => "String"
  | .symbol => "Symbol"
  | .tuple parts => s!"Tuple\{{", ".intercalate (parts.map (julia env))}}"
  | .struct name .. | .bits name _ | .typeValue name => ((dataTypes.getState env).find? name).elim name.toString (·.julia)
  | .enumerator type .. => ((dataTypes.getState env).find? type.constName!).elim "" (·.julia)
  | .cases type alternatives => match type.constName?.bind (dataTypes.getState env).find? with
    | some t => t.julia
    | none => s!"Union\{{", ".intercalate (alternatives.map fun (_, t) => t.julia env)}}"

def primTy? (type : Expr) : Option Ty :=
  if type.isConstOf ``Float then some .float64 else if type.isConstOf ``Float32 then some .float32 else
  if type.isConstOf ``Bool then some .bool else (prims.find? fun p => type.isConstOf p.type).map .int

/-- How the values of a Lean type are made, or `none` if it stands for no Julia type. `world` is the session of the symbols
in the elements of vectors. -/
partial def DataTy.of? (type : Expr) (world : Expr := default) : MetaM (Option DataTy) := do
  let type := (← instantiateMVars type).cleanupAnnotations
  if let some t := primTy? type then return some (.prim t)
  match type.getAppFnArgs with
  | (``Unit, _) | (``PUnit, _) => return some .nothing
  | (``String, _) => return some .string
  | (``JuliaSymbol, _) => return some .symbol
  | (``Prod, #[a, b]) =>
    let some a ← of? a world | return none
    let some b ← of? b world | return none
    return some (.tuple (a :: match b with | .tuple parts => parts | b => [b]))
  | (``Array, #[a]) => return (← Ty.of? world a).map .vector
  | (``JuliaMatrix, #[a]) => return (← Ty.of? world a).map .matrix
  | (``JuliaMemory, #[a]) =>
    let some t ← Ty.of? world (if a.isAppOf ``Option then a.appArg! else a) | return none
    return if t.memoryElem == a then some (.memory t) else none
  | (``Maybe, #[a]) =>
    let some t ← of? a world | return none
    let a := t.E
    return some (.cases (mkApp (mkConst ``Maybe) a) [(mkApp (mkConst ``Maybe.nothing) a, .nothing), (mkApp (mkConst ``Maybe.some) a, t)])
  | (``Sum, #[a, b]) =>
    let some s ← of? a world | return none
    let some t ← of? b world | return none
    let (a, b) := (s.E, t.E)
    return some (.cases (mkApp2 (mkConst ``Sum [0,0]) a b) [(mkApp2 (mkConst ``Sum.inl [0,0]) a b, s), (mkApp2 (mkConst ``Sum.inr [0,0]) a b, t)])
  | (name, #[]) =>
    let env ← getEnv
    let some entry := (dataTypes.getState env).find? name | return none
    let fieldTypes (ctor : Name) : MetaM (Option (List DataTy)) := do
      let parts ← forallTelescope (← getConstInfo ctor).type fun xs _ => xs.mapM fun x => do of? (← inferType x) world
      return parts.toList.mapM id
    let .inductInfo info ← getConstInfo name | return none
    match entry.kind with
    | .struct | .object =>
      let some parts ← fieldTypes info.ctors.head! | return none
      return some (.struct name (entry.kind matches .object) parts)
    | .bits =>
      let some [.prim (.int p)] ← fieldTypes info.ctors.head! | return none
      return some (.bits name p)
    | .type => return some (.typeValue name)
    | .enum values =>
      let some inst ← synthInstance? (mkApp (mkConst ``JuliaEnum) type) | return none
      let some width ← getNatValue? (← whnf (mkApp2 (mkConst ``JuliaEnum.width) type inst)) | return none
      return some (.cases type ((info.ctors.zip values).map fun (c, n) => (mkConst c, .enumerator type width n)))
    | .union =>
      let alternatives ← info.ctors.mapM fun c => do
        let some [t] ← fieldTypes c | return none
        return some (mkConst c, t)
      return (alternatives.mapM id).map (.cases type ·)
  | _ => return none

/-- Can a value of this type have objects, which a method can change? -/
partial def DataTy.hasObjects : DataTy → Bool
  | .struct _ object parts => object || parts.any hasObjects
  | .tuple parts => parts.any hasObjects
  | .cases _ alternatives => alternatives.any (·.2.hasObjects)
  | .vector _ | .matrix _ | .memory _ => true
  | _ => false

/-- String inputs, including fields, have a size condition even though they add no objects. -/
partial def DataTy.needsPlacement : DataTy → Bool
  | .struct _ object parts => object || parts.any needsPlacement
  | .tuple parts => parts.any needsPlacement
  | .cases _ alternatives => alternatives.any (·.2.needsPlacement)
  | .string | .vector _ | .matrix _ | .memory _ => true
  | _ => false

/-- What is known about a value: the numbers, strings and symbols in it, and the constructor for each choice. -/
inductive Given where
  | number (x : Expr)
  /-- There is only one such value. -/
  | constant
  | parts (ks : List Given)
  | alternative (i : Nat) (k : Given)
  deriving Inhabited

/-- Every way to choose the constructors. The numbers are still open. -/
partial def DataTy.shapes : DataTy → List Given
  | .prim _ | .bits .. | .vector _ | .matrix _ | .memory _ | .string | .symbol => [.number default]
  | .nothing | .typeValue _ | .enumerator .. => [.constant]
  | .tuple parts | .struct _ _ parts => (all parts).map .parts
  | .cases _ alternatives => alternatives.zipIdx.flatMap fun ((_, t), i) => t.shapes.map (.alternative i)
where
  all : List DataTy → List (List Given)
    | [] => [[]]
    | t :: ts => let rest := all ts; t.shapes.flatMap fun k => rest.map (k :: ·)

/-- The constructors that `k` chooses, in order. -/
partial def Given.path : Given → List Nat
  | .number _ | .constant => []
  | .parts ks => ks.flatMap path
  | .alternative i k => i :: k.path

partial def Given.numbers : Given → List Expr
  | .number x => [x]
  | .constant => []
  | .parts ks => ks.flatMap numbers
  | .alternative _ k => k.numbers

/-- `k` with the numbers `xs`. -/
partial def Given.fill (k : Given) (xs : List Expr) : Given := (go k xs).1
where
  go : Given → List Expr → Given × List Expr
    | .number _, x :: xs => (.number x, xs)
    | .parts ks, xs =>
      let (ks, xs) := ks.foldl (init := ([], xs)) fun (ks, xs) k => let (k, xs) := go k xs; (k :: ks, xs)
      (.parts ks.reverse, xs)
    | .alternative i k, xs => let (k, xs) := go k xs; (.alternative i k, xs)
    | k, xs => (k, xs)

/-- For the numbers in `k`: what to call them, and what they are: `prim`, `bits`, `vector`, `string` or `symbol`. -/
partial def DataTy.numberTypes (name : Name) : DataTy → Given → MetaM (List (Name × DataTy))
  | t@(.prim _), _ | t@(.vector _), _ | t@(.matrix _), _ | t@(.memory _), _ | t@(.bits ..), _ | t@.string, _ | t@.symbol, _ => return [(name, t)]
  | .tuple parts, .parts ks => return (← (parts.zip ks).zipIdx.mapM fun ((t, k), i) => t.numberTypes (name.appendAfter s!"_{i+1}") k).flatten
  | .struct s _ parts, .parts ks => do
    let fields := getStructureFields (← getEnv) s
    return (← (parts.zip ks).zipIdx.mapM fun ((t, k), i) => t.numberTypes (name.appendAfter s!"_{fields[i]!}") k).flatten
  | .cases _ alternatives, .alternative i k => match alternatives[i]? with
    | some (_, t) => t.numberTypes name k
    | none => return []
  | _, _ => return []

/-- The Lean value with the numbers and constructors `k`. -/
partial def DataTy.term : DataTy → Given → Expr
  | .prim _, .number x | .vector _, .number x | .matrix _, .number x | .memory _, .number x | .string, .number x | .symbol, .number x => x
  | .bits name _, .number x => mkApp (mkConst (name ++ `mk)) x
  | .typeValue name, _ => mkConst (name ++ `mk)
  | .tuple parts, .parts ks => tupleE ((parts.zip ks).map fun (t, k) => (t.E, t.term k))
  | .struct name _ parts, .parts ks => mkAppN (mkConst (name ++ `mk)) ((parts.zip ks).map fun (t, k) => t.term k).toArray
  | .cases _ alternatives, .alternative i k => match alternatives[i]? with
    | some (c, .enumerator ..) => c
    | some (c, t) => if c.isAppOf ``Maybe.nothing then c else mkApp c (t.term k)
    | none => default
  | _, _ => mkConst ``Unit.unit

def juliaTypeInst (world type : Expr) : MetaM Expr := synthInstance (mkApp2 (mkConst ``JuliaType) world type)

/-- The Julia type of `type`, in the interpreter's terms. -/
def tagE (world type : Expr) : MetaM Expr :=
  return mkApp3 (mkConst ``JuliaType.type) world type (← juliaTypeInst world type)

/-- `JuliaType.represents heap x : Val → Prop` -/
def representsE (world heap type x : Expr) : MetaM Expr :=
  return mkAppN (mkConst ``JuliaType.represents) #[world, type, ← juliaTypeInst world type, heap, x]

/-- `JuliaType.placed x : Placing` -/
def placedE (world type x : Expr) : MetaM Expr :=
  return mkAppN (mkConst ``JuliaType.placed) #[world, type, ← juliaTypeInst world type, x]

def enumeratorValue (world type : Expr) (width : Nat) (n : Int) : MetaM Expr :=
  return mkApp3 (mkConst ``Val.bits) (← tagE world type) (mkNatLit width)
    (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit width) (mkNatLit (n % 2 ^ width).toNat))

/-- `heap` with one more object, a mutable struct of the type `tag` with the fields `vs`, and the value that refers to it. -/
def placeObject (heap tag vs : Expr) : MetaM (Expr × Expr) := do
  let object := mkConst ``HeapObject
  let field := mkApp (mkConst ``Option [0]) (mkConst ``Val)
  let fields := mkApp2 (mkConst ``List.toArray [0]) field
    (mkApp4 (mkConst ``List.map [0,0]) (mkConst ``Val) field (mkApp (mkConst ``Option.some [0]) (mkConst ``Val)) vs)
  let o := mkApp4 (mkConst ``HeapObject.mk) tag fields (← mkNone (mkConst ``MemoryData)) (← mkListLit (← mkAppM ``Prod #[mkConst ``Nat, mkConst ``String]) [])
  return (mkApp (mkConst ``Val.obj) (mkApp2 (mkConst ``Array.size [0]) object heap), mkApp3 (mkConst ``Array.push [0]) object heap o)

private def unsupportedElement {α : Type} (name : String) : MetaM α :=
  throwError "elements of type `{name}` are not supported here. Use numbers of up to 64 bits, Bool, Char, String, Symbol, enums, or immutable structs and tuples of these with nonzero size"

/-- `JuliaVector world t`, and how a session stores the elements of a `Vector` of `t`: `memoryStorage`. -/
def storageOf (world : Expr) (t : Ty) : MetaM (Expr × Expr × Expr) := do
  let some inst ← synthInstance? (mkApp2 (mkConst ``JuliaVector) world t.E)
    | unsupportedElement ((DataTy.prim t).julia (← getEnv))
  let parameters := mkApp3 (mkConst ``JuliaVector.parameters) world t.E inst
  let type := mkApp2 (mkConst ``JType.dt) (mkApp (mkConst ``WellKnown.genericMemory) (mkApp (mkConst ``World.wk) world)) parameters
  let storageTy := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``ElementStorage) (mkConst ``Bool)
  let found ← normalForm world (mkApp (mkConst ``Result) storageTy) (mkApp2 (mkConst ``memoryStorage) world type)
  return (inst, found.appArg!.getArg! 2, found.appArg!.appArg!)

/-- The machine's value, where `k` has the machine's value for each number. Its objects go into the memory that is the
state, in the order of `JuliaType.placed`. -/
partial def DataTy.value (world : Expr) (t : DataTy) (k : Given) : StateT Expr MetaM Expr := do
  let fields (parts : List DataTy) (ks : List Given) : StateT Expr MetaM Expr := do
    mkListLit (mkConst ``Val) (← (parts.zip ks).mapM fun (t, k) => t.value world k)
  match t, k with
  | .prim _, .number v | .bits .., .number v | .string, .number v | .symbol, .number v => return v
  | .nothing, _ => return mkApp (mkConst ``nothingVal) world
  | .typeValue _, _ => return mkApp (mkConst ``Val.type_) (mkApp (mkConst ``typeArgument) (← tagE world t.E))
  | .enumerator type width n, _ => enumeratorValue world type width n
  | .tuple parts, .parts ks | .struct _ false parts, .parts ks =>
    return mkApp2 (mkConst ``Val.struct_) (← tagE world t.E) (← fields parts ks)
  | .memory _, .number v =>
    let before ← get
    set (mkApp v before)
    return mkApp (mkConst ``Val.obj) (mkApp2 (mkConst ``Array.size [0]) (mkConst ``HeapObject) before)
  | .vector _, .number v | .matrix _, .number v =>
    -- `v` is `withVector ...` or `withArray ...`, without the memory before it.
    let home := v.getArg! 7
    -- The objects of the elements are in front of the array.
    let before ← if home.isFVar then pure home else get
    set (mkAppN v.getAppFn (v.getAppArgs.set! 7 before))
    return mkApp (mkConst ``Val.obj) (mkApp2 (mkConst ``Array.size [0]) (mkConst ``HeapObject) before)
  | .struct _ true parts, .parts ks =>
    let vs ← fields parts ks
    let (v, heap) ← placeObject (← get) (← tagE world t.E) vs
    set heap
    return v
  | .cases _ alternatives, .alternative i k =>
    let some (_, t) := alternatives[i]? | throwError "no such constructor"
    t.value world k
  | _, _ => throwError "an argument of type `{t.julia (← getEnv)}` is not supported yet"

/-! ## What the machine returns -/

def isTag (world tag : Expr) (field : Name) : MetaM Bool := do
  let (``JType.dt, #[k, _]) := tag.getAppFnArgs | return false
  return (Kernel.isDefEq (← getEnv) (← getLCtx) k (mkApp (mkConst field) (mkApp (mkConst ``World.wk) world))) matches .ok true

/-- The Lean type written for the Julia type `tag`. -/
def writtenType? (world tag : Expr) : MetaM (Option Name) := do
  let env ← evaluationEnv
  for (name, _) in dataTypes.getState env do
    let some inst ← synthInstance? (mkApp2 (mkConst ``JuliaType) world (mkConst name)) | continue
    if (Kernel.isDefEq env (← getLCtx) (mkApp3 (mkConst ``JuliaType.type) world (mkConst name) inst) tag) matches .ok true then
      return some name
  return none

/-- The Lean type for the Julia type `tag`, if there is one. -/
partial def leanType? (world tag : Expr) : MetaM (Option Expr) := do
  if let (``JType.union, #[members]) := tag.getAppFnArgs then
    let some (_, [a, b]) := members.listLit? | return none
    let some a ← leanType? world a | return none
    let some b ← leanType? world b | return none
    if a.isConstOf ``Unit then return some (mkApp (mkConst ``Maybe) b)
    if b.isConstOf ``Unit then return some (mkApp (mkConst ``Maybe) a)
    return some (mkApp2 (mkConst ``Sum [0,0]) a b)
  if let some t ← tyFor? world tag then return some t.E
  if ← isJuliaType world tag ``WellKnown.nothing then return some (mkConst ``Unit)
  if ← isJuliaType world tag ``WellKnown.string then return some (mkConst ``String)
  if ← isJuliaType world tag ``WellKnown.symbol then return some (mkConst ``JuliaSymbol)
  let written : MetaM (Option Expr) := return (← writtenType? world tag).map (mkConst ·)
  if ← isJuliaType world tag ``WellKnown.array then
    let (``JType.dt, #[_, parameters]) := tag.getAppFnArgs | return none
    let some (_, element :: _) := parameters.listLit? | return none
    unless element.isAppOfArity ``TParam.ty 1 do return none
    let some α ← leanType? world element.appArg! | return none
    let some inst ← synthInstance? (mkApp2 (mkConst ``JuliaVector) world α) | return none
    let isVector := Kernel.isDefEq (← getEnv) (← getLCtx) (mkApp3 (mkConst ``JuliaVector.vector) world α inst) tag matches .ok true
    return if isVector then some (mkApp (mkConst ``Array [0]) α) else none
  unless ← isJuliaType world tag ``WellKnown.tuple do return ← written
  let (``JType.dt, #[_, parameters]) := tag.getAppFnArgs | return none
  let some (_, parameters) := parameters.listLit? | return none
  let _ :: _ :: _ := parameters | written
  let last := parameters.getLast!
  if last.isAppOfArity ``TParam.ty 1 then if ← isJuliaType world last.appArg! ``WellKnown.tuple then return ← written
  let mut types := []
  for p in parameters.reverse do
    unless p.isAppOfArity ``TParam.ty 1 do return none
    let some type ← leanType? world p.appArg! | return none
    types := type :: types
  return some (prodTy types)

/-- How the payloads of the Julia type `tag` are read: numbers, also those of a type of its own such as `Char`, texts and the
elements of vectors. -/
def payloadTy? (world tag : Expr) : MetaM (Option Ty) := do
  if tag.isAppOfArity ``enumBits 2 then return some (.enumeration (tag.getArg! 0).constName!)
  if let some t ← tyFor? world tag then return some t
  unless tag.isAppOfArity ``JType.dt 2 do return none
  if let some type ← writtenType? world tag then
    if let some t ← Ty.of? world (mkConst type) then
      unless t matches .enumeration _ do return some t
  -- A local primitive need not have an exported Lean type. Preserve all its bits,
  -- including discriminants that do not name a constructor.
  let (``Option.some, #[_, bits]) := (← kw (mkApp2 (mkConst ``primitiveWidth) world tag)).getAppFnArgs | return none
  let some width ← getNatValue? (← whnf bits) | return none
  return (prim width false).map .int

/-- The Julia name of the type `tag`. -/
def typeName (world tag : Expr) : MetaM String := do
  let (``JType.dt, #[_, _]) := tag.getAppFnArgs | return "another type"
  let v := mkApp2 (mkConst ``Val.struct_) tag (mkApp (mkConst ``List.nil [0]) (mkConst ``Val))
  return ((← evalString? (mkApp2 (mkConst ``typeNameOf) world v)).getD "another type").replace "Core." ""

/-- The object at the address `a`: its type and its fields. -/
partial def storedObject? (heap a : Expr) : MetaM (Option (Expr × List Expr)) := do
  let found ← kw (← mkAppM ``GetElem?.getElem? #[heap, a])
  let (``Option.some, #[_, o]) := found.getAppFnArgs | return none
  let (``HeapObject.mk, #[tag, fields, memory, _]) := (← kw o).getAppFnArgs | return none
  unless (← kw memory).isAppOf ``Option.none do return none
  let (``Array.mk, #[_, fields]) := (← kw fields).getAppFnArgs | return none
  let rec items (l : Expr) : MetaM (Option (List Expr)) := do
    match (← kw l).getAppFnArgs with
    | (``List.nil, _) => return some []
    | (``List.cons, #[_, x, rest]) =>
      let (``Option.some, #[_, v]) := (← kw x).getAppFnArgs | return none
      return (← items rest).map (v :: ·)
    | _ => return none
  return (← items fields).map fun vs => (tag, vs)

/-- How the value `v` is made, if a method can return it. -/
partial def valueTy (world heap v : Expr) : MetaM DataTy := do
  let element (tag : Expr) : MetaM Ty := do
    if let some type ← leanType? world tag then
      if let some t ← Ty.of? world type then
        if (← synthInstance? (mkApp2 (mkConst ``JuliaVector) world type)).isSome then return t
    unsupportedElement (← typeName world tag)
  let written (tag : Expr) : MetaM DataTy := do
    if let some name ← writtenType? world tag then
      if let some t ← DataTy.of? (mkConst name) world then return t
    throwError "it returns a value of type `{← typeName world tag}`, which has no Lean type yet"
  match v.getAppFnArgs with
  | (``Val.bits, #[tag, _, _]) =>
    if let some t ← tyFor? world tag then return .prim t
    written tag
  | (``Val.struct_, #[tag, vs]) =>
    if ← isTag world tag ``WellKnown.nothing then return .nothing
    unless ← isTag world tag ``WellKnown.tuple do return ← written tag
    let some (_, vs) := vs.listLit? | throwError "it returns a tuple of unknown length"
    -- `α × β × γ` stands for a flat tuple. A shorter one, or one that ends in a tuple, has a structure.
    let _ :: _ :: _ := vs | written tag
    if let (``Val.struct_, #[last, _]) := vs.getLast!.getAppFnArgs then
      if ← isTag world last ``WellKnown.tuple then return ← written tag
    return .tuple (← vs.mapM (valueTy world heap))
  | (``Val.str, _) => return .string
  | (``Val.sym, _) => return .symbol
  | (``Val.obj, #[a]) =>
    if let some (dims, _, mem) := arrayAt? heap a then
      let t ← element mem.tag
      match dims with
      | [_] => return .vector t
      | [_, _] => return .matrix t
      | _ => throwError "it returns an array with {dims.length} dimensions"
    if let some mem := memoryAt? heap a then
      if ← isJuliaType world (mem.o.getArg! 0) ``WellKnown.string then
        throwError "it returns a newly allocated string inside another value. Returning the string on its own is supported"
      return .memory (← element mem.tag)
    let some (tag, _) ← storedObject? heap a
      | throwError "it returns an object from memory, such as an array or a string made at run time, which has no Lean type yet"
    written tag
  | _ => throwError "it returns a type, a function or another value that has no Lean type"

/-- One type for all the values that a method returns: `Maybe T` for `T` or `nothing`, and `S ⊕ T` for two others. -/
def joinTypes (world : Expr) (types : Array DataTy) : MetaM DataTy := do
  let distinct := types.foldl (init := #[]) fun ts (t : DataTy) => if ts.any (·.E == t.E) then ts else ts.push t
  let some last := distinct.back? | throwError "it never returns a value"
  if distinct.size == 1 then return last
  -- The value of a union does not say which one it is.
  let (nothings, others) := distinct.partition (· matches .nothing)
  let mut type := others.back!.E
  for t in others.pop.reverse do type := mkApp2 (mkConst ``Sum [0,0]) t.E type
  if !nothings.isEmpty then type := mkApp (mkConst ``Maybe) type
  let some t ← DataTy.of? type world | throwError "it returns values of types that have no common Lean type"
  return t

/-- The text of a Julia string, given by its bytes. -/
def stringOf (bytes : Expr) : MetaM String := do
  if isChosenText bytes then
    textUse.set .read
    throwError "it turns values into text and returns the text, which is only supported for the message of an error"
  let some bytes ← bytesOf? bytes | throwError "it returns a string that is not fixed"
  let some s := String.fromUTF8? bytes | throwError "it returns a string that is not valid UTF-8"
  return s

/-- The elements of the memory `m`, whose readable type is `t`. -/
def vectorElements (world : Expr) (t : Ty) (m : MemoryAt) : MetaM Elements := do
  let some e ← elementsOf? world m.size m.layout m.tag (some t.E) (leanType? world)
    | unsupportedElement ((DataTy.prim t).julia (← getEnv))
  return e

/-- What a session says about the memory of a `Vector` of `t`. -/
structure ElementStore where
  /-- `JuliaVector world t` -/
  inst : Expr
  storage : Expr
  zeroinit : Expr
  size : Expr
  layout : Expr
  elements : Elements

def elementStore (world : Expr) (t : Ty) : MetaM ElementStore := do
  let (inst, storage, zeroinit) ← storageOf world t
  let some (size, layout) := storedAs? storage | unsupportedElement ((DataTy.prim t).julia (← getEnv))
  let tag ← normalForm world (mkConst ``JType) (mkApp3 (mkConst ``JuliaVector.element) world t.E inst)
  let some elements ← elementsOf? world size layout tag (some t.E) (leanType? world)
    | unsupportedElement ((DataTy.prim t).julia (← getEnv))
  return { inst, storage, zeroinit, size, layout, elements }

def movableInst (world type : Expr) : MetaM Expr := do
  synthInstance (mkApp3 (mkConst ``Movable) world type (← juliaTypeInst world type))

/-- `h`, seen as a proof of `p`, which is the same once evaluated, for functions of `e : type`. -/
def overElement (type : Expr) (k : Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `e type fun e => do mkLambdaFVars #[e] (← k e)

private def choiceProof (world heap : Expr) (a b : Ty) (p : Part) (x : Expr) (encode : Bool)
    (prove : Ty → Part → Expr → MetaM Expr) : MetaM Expr := do
  let some (l, r) := p.alternatives | throwError "no member layouts for a union"
  let maybe := a matches .unit
  let member (t : Ty) (p : Part) := overElement (if encode then t.E else p.type) (prove t p)
  let name := match encode, maybe with
    | true, true => ``encodedMaybe
    | false, true => ``loadedMaybe
    | true, false => ``encodedSum
    | false, false => ``loadedSum
  applyTo name [(`w, world), (`heap, heap), (`A, l.type), (`B, r.type), (`α, a.E), (`β, b.E),
    (`f, l.val), (`f', l.val), (`g, r.val), (`u, ← overElement l.type fun x => return a.load x),
    (`v, ← overElement r.type fun x => return b.load x), (`l, ← member a l), (`r, ← member b r), (`x, x)] (last := `x)

/-- `∀ v, JuliaType.represents world heap x v → ∃ e, v = p.val e ∧ t.load e = x` -/
partial def encodedProof (world heap : Expr) (t : Ty) (p : Part) (x : Expr) : MetaM Expr := do
  let simple (name : Name) := mkApp3 (mkConst name) world heap x
  let val := mkConst ``Val
  let load ← overElement p.type fun e => return t.load e
  match t with
  | .struct name parts =>
    let claim ← representsE world heap t.E x
    let some fields := p.fields | do
      -- A number type of its own, such as `Char`.
      let e := t.stored x
      let same ← withLocalDeclD `v val fun v => do
        let eq ← mkEq v (p.val.beta #[e])
        withLocalDeclD `h (mkApp claim v) fun h => do mkLambdaFVars #[v, h] (mkApp2 (mkConst ``id [0]) eq h)
      let hx ← castEq (load.beta #[e]) x (← mkEqRefl x)
      return mkAppN (mkConst ``encodedValue) #[t.E, p.type, p.val, load, x, claim, e, same, mkApp2 (mkConst ``id [0]) (← mkEq (mkApp load e) x) hx]
    let xs := Ty.parts name parts x
    let claimTy ← mkArrow val (.sort 0)
    -- From the last field to the first: the claims, what is known about the machine's value, and the proof.
    let rec go : List ((Name × Ty) × Part × Expr) → MetaM (List Part × List Expr × Expr × Expr)
      | [] => return ([], [], .lam `e (mkConst ``Unit) (mkConst ``True) .default, mkConst ``encodedFields_none)
      | ((_, t), p, x) :: rest => do
        let h ← encodedProof world heap t p x
        let P ← representsE world heap t.E x
        let R ← overElement p.type fun e => do mkEq (t.load e) x
        if rest.isEmpty then return ([p], [P], R, mkAppN (mkConst ``encodedFields_last) #[p.type, P, p.val, R, h])
        let (ps, Ps, R', h') ← go rest
        let type := prodTy (ps.map (·.type))
        let vals ← overElement type fun e => mkListLit val (Part.values ps e)
        let both ← overElement (mkApp2 (mkConst ``Prod [0,0]) p.type type) fun e =>
          return mkAnd (R.beta #[mkApp3 (mkConst ``Prod.fst [0,0]) p.type type e]) (R'.beta #[mkApp3 (mkConst ``Prod.snd [0,0]) p.type type e])
        return (p :: ps, P :: Ps, both, mkAppN (mkConst ``encodedFields_next) #[p.type, type, P, ← mkListLit claimTy Ps, p.val, vals, R, R', h, h'])
    let (_, claims, R, h) ← go (parts.zip (fields.zip xs))
    let vals ← overElement p.type fun e => mkListLit val (Part.values fields e)
    let hR ← overElement p.type fun e => do
      withLocalDeclD `h (R.beta #[e]) fun h => do
        let mut h' := h
        let mut same ← mkEqRefl (Ty.constructor name parts)
        for i in [0:parts.length] do
          if i + 1 == parts.length then same ← mkCongr same h' else
            same ← mkCongr same (← mkAppM ``And.left #[h'])
            h' ← mkAppM ``And.right #[h']
        mkLambdaFVars #[h] (mkApp2 (mkConst ``id [0]) (← mkEq (mkApp load e) x) same)
    let tag := (p.val.bindingBody!).getArg! 0
    return mkApp2 (mkConst ``id [0]) (← claimed load claim) (mkAppN (mkConst ``encodedStruct) #[t.E, p.type, tag, ← mkListLit claimTy claims, vals, R, load, x, h, hR])
  | .unit | .enumeration _ => return mkApp2 (mkConst ``id [0]) (← claimed load (← representsE world heap t.E x)) (← literalProof load)
  | .choice a b => choiceProof world heap a b p x true (encodedProof world heap)
  | t => return simple (`J2L.Import ++ Name.mkSimple s!"encoded_{t.E}")
where
  claimed (load claim : Expr) : MetaM Expr :=
    withLocalDeclD `v (mkConst ``Val) fun v => do
      let all ← overElement p.type fun e => return mkAnd (← mkEq v (p.val.beta #[e])) (← mkEq (mkApp load e) x)
      mkForallFVars #[v] (← mkArrow (mkApp claim v) (mkApp2 (mkConst ``Exists [1]) p.type all))
  literalProof (load : Expr) : MetaM Expr := do
    let claim ← representsE world heap t.E x
    let e := t.stored x
    let same ← withLocalDeclD `v (mkConst ``Val) fun v => do
      let eq ← mkEq v (p.val.beta #[e])
      withLocalDeclD `h (mkApp claim v) fun h => do mkLambdaFVars #[v, h] (mkApp2 (mkConst ``id [0]) eq h)
    return mkAppN (mkConst ``encodedValue) #[t.E, p.type, p.val, load, x, claim, e, same, mkApp2 (mkConst ``id [0]) (← mkEq (mkApp load e) x) (← mkEqRefl x)]

/-- `JuliaType.represents world heap (t.load e) (p.val e)` -/
partial def loadedProof (world heap : Expr) (t : Ty) (p : Part) (e : Expr) : MetaM Expr := do
  let claim := mkApp (← representsE world heap t.E (t.load e)) (p.val.beta #[e])
  match t, p.fields with
  | .choice a b, _ => choiceProof world heap a b p e false (loadedProof world heap)
  | .struct _ parts, some fields =>
    let all ← (parts.zip (fields.zip (projections (fields.map (·.type)) e))).mapM fun ((_, t), p, e) => do
      return (mkApp (← representsE world heap t.E (t.load e)) (p.val.beta #[e]), ← loadedProof world heap t p e)
    let (_, h) := all.foldr (init := (mkConst ``True, mkConst ``True.intro)) fun (q, h) (p, h') => (mkAnd q p, mkApp4 (mkConst ``And.intro) q p h h')
    let claims ← mkListLit (← mkArrow (mkConst ``Val) (.sort 0)) (all.map fun (q, _) => q.appFn!)
    let value := p.val.beta #[e]
    return mkApp2 (mkConst ``id [0]) claim (mkApp4 (mkConst ``structOf) (value.getArg! 0) claims (value.getArg! 1) h)
  | .struct .., none | .unit, _ | .enumeration _, _ => return mkApp2 (mkConst ``id [0]) claim (← mkEqRefl (p.val.beta #[e]))
  | t, _ => return mkApp3 (mkConst (`J2L.Import ++ Name.mkSimple s!"loaded_{t.E}")) world heap e

/-- Derive a session's two-bank layout from the exported type information. -/
elab "packed_element" : term <= expected => do
  let (``PackedElement, #[world, α, _, _]) := (← instantiateMVars expected).getAppFnArgs
    | throwError "expected a PackedElement"
  let some t ← Ty.of? world α | throwError "unknown union element {α}"
  let store ← elementStore world t
  let (``Layout.union, #[_, ts, ls]) := store.layout.getAppFnArgs | throwError "expected an inline union"
  let e := store.elements
  let hr ← overElement (mkConst ``Heap) fun heap => overElement e.type (loadedProof world heap t e.part)
  let hl ← overElement (mkConst ``Heap) fun heap => overElement t.E (encodedProof world heap t e.part)
  applyTo ``PackedElement.mk [(`w, world), (`α, α), (`E, e.type), (`C, e.coding), (`ts, ts), (`ls, ls),
    (`z, store.zeroinit), (`val, e.val), (`load, t.loader?.get!), (`S, e.stores), (`hr, hr), (`hl, hl)]

/-! ## Elements that have objects -/

/-- Does an element of this type refer to an object that a method can change? -/
partial def Ty.hasObjects : Ty → Bool
  | .vector _ | .object .. => true
  | .struct _ parts => parts.any (·.2.hasObjects)
  | _ => false

/-- The machine's type for an object of the Julia type `tag` that an element refers to. -/
def rawType? (world tag : Expr) : MetaM (Option Expr) := do
  let some type ← leanType? world tag | return none
  let some t ← Ty.of? world type | return none
  return if t matches .vector _ | .object .. then some t.machine else none

/-- The elements `t` of a vector as functions of the addresses of their objects. -/
structure InnerStore where
  inst : Expr
  storage : Expr
  zeroinit : Expr
  /-- The elements where each object is at its address in `home`. -/
  elements : Elements
  size : Expr
  /-- `elements.coding`, as a function of the addresses. -/
  family : Expr
  /-- How the fields of a mutable struct are stored, as a function of the addresses. -/
  val : Expr

/-- A part that depends on the addresses, for the addresses `id` and as a function. -/
def overAddresses (k : Expr → MetaM α) (terms : α → List Expr) : MetaM (α × List Expr) := do
  let address := Expr.forallE `a (mkConst ``Nat) (mkConst ``Nat) .default
  let here ← k (mkApp (mkConst ``id [1]) (mkConst ``Nat))
  let families ← withLocalDeclD `g address fun g => do (terms (← k g)).mapM fun e => mkLambdaFVars #[g] e
  return (here, families)

def innerStore (world : Expr) (t : Ty) : MetaM InnerStore := do
  let (inst, storage, zeroinit) ← storageOf world t
  let some (size, layout) := storedAs? storage | unsupportedElement ((DataTy.prim t).julia (← getEnv))
  let tag ← normalForm world (mkConst ``JType) (mkApp3 (mkConst ``JuliaVector.element) world t.E inst)
  let make (address : Expr) : MetaM Elements := do
    let some e ← elementsOf? world size layout tag (some t.E) (leanType? world) (some (address, rawType? world))
      | unsupportedElement ((DataTy.prim t).julia (← getEnv))
    return e
  let (elements, families) ← overAddresses make fun e => [e.coding, e.val]
  return { inst, storage, zeroinit, elements, size, family := families[0]!, val := families[1]! }

/-- The fields of a mutable struct among the objects of an argument: how each is stored, for the addresses `id`, and the list of their
values as a function of the addresses. -/
def innerFields (world : Expr) (t : Ty) (parts : List (Name × Ty)) : MetaM (List Part × Expr) := do
  let tag ← normalForm world (mkConst ``JType) (← tagE world t.E)
  let layouts ← normalForm world (mkApp (mkConst ``Result) (mkApp (mkConst ``List [0]) (mkConst ``JType))) (mkApp2 (mkConst ``fieldTypes) world tag)
  let some (_, tags) := layouts.appArg!.listLit? | unsupportedElement t.E.constName!.toString
  let make (address : Expr) : MetaM (List Part × Expr) := do
    let ps ← (parts.zip tags).mapM fun ((_, part), tag) => do
      -- A number in an object is stored as it is. Only its value matters here.
      let some layout ← valueLayout tag part | unsupportedElement ((DataTy.prim part).julia (← getEnv))
      let some p ← partOf? world tag layout none (leanType? world) (some (address, rawType? world))
        | unsupportedElement ((DataTy.prim part).julia (← getEnv))
      return p
    let type := prodTy (ps.map (·.type))
    let vals ← withLocalDeclD `e type fun e => do mkLambdaFVars #[e] (← mkListLit (mkConst ``Val) (Part.values ps e))
    return (ps, vals)
  let ((ps, _), families) ← overAddresses make fun (_, vals) => [vals]
  return (ps, families[0]!)
where
  valueLayout (tag : Expr) (part : Ty) : MetaM (Option Expr) := do
    if part matches .vector _ | .object .. | .string | .symbol _ then return some (mkConst ``Layout.ref)
    let layout := mkApp (mkConst ``Result) (mkConst ``Layout)
    let found ← normalForm world layout (mkApp3 (mkConst ``layoutOf) world (mkNatLit 64) tag)
    return if found.isAppOf ``Result.ok then some found.appArg! else none

mutual

/-- The claim that `home` holds the objects of the element `e` of the type `t`: a function of `e`. -/
partial def innerClaim (world lo home : Expr) (t : Ty) : MetaM Expr := do
  let type := t.machine
  match t with
  | .vector b => do
    let s ← innerStore world b
    let good ← innerClaim world lo home b
    withLocalDeclD `r type fun r => do
      let identity := mkApp (mkConst ``id [1]) (mkConst ``Nat)
      mkLambdaFVars #[r] (mkAppN (mkConst ``RawArray.Good) #[world, b.E, s.inst, b.element, mkApp s.family identity, s.elements.layout, s.storage, s.zeroinit,
        good, lo, home, r])
  | .object _ parts => do
    let (_, vals) ← innerFields world t parts
    let good ← fieldClaims world lo home (parts.map (·.2))
    withLocalDeclD `r type fun r => do
      let identity := mkApp (mkConst ``id [1]) (mkConst ``Nat)
      mkLambdaFVars #[r] (mkAppN (mkConst ``RawObject.Good) #[← tagE world t.E, type.appArg!, mkApp vals identity, good, lo, home, r])
  | .struct _ parts => if t.hasObjects then fieldClaims world lo home (parts.map (·.2)) else return .lam `e type (mkConst ``True) .default
  | _ => return .lam `e type (mkConst ``True) .default

/-- The claims about the fields `ts`, which the machine has as a tuple. -/
partial def fieldClaims (world lo home : Expr) (ts : List Ty) : MetaM Expr := do
  let claims ← ts.mapM (innerClaim world lo home)
  withLocalDeclD `e (prodTy (ts.map (·.machine))) fun e => do
    let all := (claims.zip (projections (ts.map (·.machine)) e)).map fun (c, x) => c.beta #[x]
    mkLambdaFVars #[e] (match all.reverse with
      | [] => mkConst ``True
      | last :: rest => rest.foldl (fun all c => mkAnd c all) last)

end

/-- The relation between the element `x` of the type `t` and the values that stand for it. -/
partial def innerRelation (world lo home : Expr) (t : Ty) (x : Expr) : MetaM Expr := do
  let fields (name : Option Name) (parts : List (Name × Ty)) : MetaM Expr := do
    let claims ← (parts.zip (Ty.parts name parts x)).mapM fun ((_, t), x) => innerRelation world lo home t x
    mkListLit (← mkArrow (mkConst ``Val) (.sort 0)) claims
  if !t.hasObjects then return ← representsE world home t.E x
  match t with
  | .vector b => do
    let inst ← synthInstance (mkApp2 (mkConst ``JuliaVector) world b.E)
    return mkAppN (mkConst ``ArrayIn) #[world, b.E, ← juliaTypeInst world b.E, inst, lo, home, x]
  | .object name parts => return mkApp4 (mkConst ``ObjectIn) lo home (← tagE world t.E) (← fields (some name) parts)
  | .struct name parts => return mkApp2 (mkConst ``StructOf) (← tagE world t.E) (← fields name parts)
  | _ => throwError "no objects"

/-- `∀ v, innerRelation x v → ∃ e, v = p.val e ∧ t.load e = x ∧ innerClaim e` -/
partial def innerEncoded (world lo home : Expr) (t : Ty) (p : Part) (x : Expr) : MetaM Expr := do
  let relation ← innerRelation world lo home t x
  let good ← innerClaim world lo home t
  let load ← overElement p.type fun e => return t.load e
  let typed (h : Expr) : MetaM Expr := do
    let claim ← withLocalDeclD `v (mkConst ``Val) fun v => do
      let all ← overElement p.type fun e => return mkAnd (← mkEq v (p.val.beta #[e])) (mkAnd (← mkEq (mkApp load e) x) (good.beta #[e]))
      mkForallFVars #[v] (← mkArrow (mkApp relation v) (mkApp2 (mkConst ``Exists [1]) p.type all))
    return mkApp2 (mkConst ``id [0]) claim h
  if !t.hasObjects then
    return ← typed (mkAppN (mkConst ``encodedPlain) #[t.E, p.type, p.val, ← withLocalDeclD `x t.E fun y => do mkLambdaFVars #[y] (← representsE world home t.E y),
      load, x, ← encodedProof world home t p x])
  match t with
  | .vector b => do
    let s ← innerStore world b
    let good ← innerClaim world lo home b
    let identity := mkApp (mkConst ``id [1]) (mkConst ``Nat)
    let hl ← withLocalDeclD `x b.E fun x => do mkLambdaFVars #[x] (← innerEncoded world lo home b s.elements.part x)
    let h ← applyTo ``encodedArray [(`w, world), (`α, b.E), (`E, b.element), (`C, mkApp s.family identity), (`l, s.elements.layout), (`val, s.elements.val),
      (`st, s.storage), (`z, s.zeroinit), (`good, good), (`lo, lo), (`home, home), (`S, s.elements.stores), (`load, b.loader?.getD (mkApp (mkConst ``id [1]) b.E)),
      (`stored, storedProof s.storage s.size s.elements.layout), (`hl, hl), (`x, x)] (last := `x)
    typed h
  | .object name parts | .struct (some name) parts => fields (some name) parts typed load
  | .struct none parts => fields none parts typed load
  | _ => throwError "no objects"
where
  fields (name : Option Name) (parts : List (Name × Ty)) (typed : Expr → MetaM Expr) (load : Expr) : MetaM Expr := do
    let isObject := t matches .object ..
    let (ps, vals) ← if isObject then innerFields world t parts else do
      let some ps := p.fields | throwError "expected the fields of an element"
      let vals ← overElement p.type fun e => mkListLit (mkConst ``Val) (Part.values ps e)
      pure (ps, vals)
    let vals := if isObject then vals.beta #[mkApp (mkConst ``id [1]) (mkConst ``Nat)] else vals
    let type := prodTy (ps.map (·.type))
    let val := mkConst ``Val
    let claimTy ← mkArrow val (.sort 0)
    let xs := Ty.parts name parts x
    let known ← (parts.zip (ps.zip xs)).mapM fun ((_, t), p, x) => do
      let good ← innerClaim world lo home t
      let R ← overElement p.type fun e => return mkAnd (← mkEq (t.load e) x) (good.beta #[e])
      return (p, ← innerRelation world lo home t x, R, ← innerEncoded world lo home t p x)
    let rec go : List (Part × Expr × Expr × Expr) → MetaM (Expr × Expr)
      | [] => return (.lam `e (mkConst ``Unit) (mkConst ``True) .default, mkConst ``encodedFields_none)
      | [(p, P, R, h)] => return (R, mkAppN (mkConst ``encodedFields_last) #[p.type, P, p.val, R, h])
      | (p, P, R, h) :: rest => do
        let (R', h') ← go rest
        let ps := rest.map (·.1)
        let type := prodTy (ps.map (·.type))
        let vals ← overElement type fun e => mkListLit val (Part.values ps e)
        let both ← overElement (mkApp2 (mkConst ``Prod [0,0]) p.type type) fun e =>
          return mkAnd (R.beta #[mkApp3 (mkConst ``Prod.fst [0,0]) p.type type e]) (R'.beta #[mkApp3 (mkConst ``Prod.snd [0,0]) p.type type e])
        return (both, mkAppN (mkConst ``encodedFields_next) #[p.type, type, P, ← mkListLit claimTy (rest.map (·.2.1)), p.val, vals, R, R', h, h'])
    let (R, h) ← go known
    let claims ← mkListLit claimTy (known.map (·.2.1))
    let each (e h : Expr) : MetaM (List Expr) := do
      let mut out := []
      let mut h := h
      for i in [0:known.length] do
        if i + 1 == known.length then out := h :: out else
          out := (← mkAppM ``And.left #[h]) :: out
          h ← mkAppM ``And.right #[h]
      let _ := e
      return out.reverse
    let loadFields ← overElement type fun e => return (Ty.struct name parts).load e
    let hR ← overElement type fun e => withLocalDeclD `h (R.beta #[e]) fun h => do
      let mut same ← mkEqRefl (Ty.constructor name parts)
      for h in ← each e h do same ← mkCongr same (← mkAppM ``And.left #[h])
      mkLambdaFVars #[h] (mkApp2 (mkConst ``id [0]) (← mkEq (mkApp loadFields e) x) same)
    let good ← fieldClaims world lo home (parts.map (·.2))
    let hG ← overElement type fun e => withLocalDeclD `h (R.beta #[e]) fun h => do
      let hs ← (← each e h).mapM fun h => mkAppM ``And.right #[h]
      let all ← match hs.reverse with
        | [] => pure (mkConst ``True.intro)
        | last :: rest => rest.foldlM (fun all h => mkAppM ``And.intro #[h, all]) last
      mkLambdaFVars #[h] (mkApp2 (mkConst ``id [0]) (good.beta #[e]) all)
    let tag ← tagE world t.E
    let given := [(`α, t.E), (`E, type), (`t, tag), (`rs, claims), (`vals, vals), (`R, R), (`good, good), (`load, loadFields), (`x, x), (`lo, lo), (`home, home),
      (`h, h), (`hx, hR), (`hg, hG)]
    let _ := load
    typed (← applyTo (if isObject then ``encodedObject else ``encodedInner) given (last := `hg))

mutual

/-- `DataTy.read` for a vector of the size `n` whose memory is known. Its first element is at the address `p`. -/
partial def DataTy.readKnown (world heap : Expr) (facts : Facts) (t : Ty) (a n p : Expr) (mem : MemoryAt) : MetaM (Expr × Expr) := do
  let some ⟨_, count⟩ ← getBitVecValue? n | do
    trace[julia.run] "vector size {n}, storage {mem.cells}, length {mem.length}"
    throwError "it returns a vector of unknown size"
  let (some first, some length) := ((mem.position? p).bind fun i => i.nat? <|> i.rawNatLit?, mem.length.nat? <|> mem.length.rawNatLit?)
    | throwError "it returns a vector at an unknown place"
  let inst ← juliaTypeInst world t.E
  let vector ← synthInstance (mkApp2 (mkConst ``JuliaVector) world t.E)
  let element := mkApp3 (mkConst ``JuliaVector.element) world t.E vector
  let result := mkApp (mkConst ``Result) (mkConst ``Val)
  let holds (i : Nat) (xs : Expr) := mkAppN (mkConst ``Holds) #[world, t.E, inst, vector, heap, mem.a, mem.md, mkNatLit i, xs]
  let mut xs := mkApp (mkConst ``List.nil [0]) t.E
  let mut h := asProof (holds (first + count.toNat) xs) (mkConst ``True.intro)
  for k in (List.range count.toNat).reverse do
    let i := first + k
    let read := mkAppN (mkConst ``J2L.readElement) #[world, ← mkDefault (mkConst ``Config), element, mem.a, mem.md, mkNatLit i]
    let (``Result.ok, #[_, y]) := (← normalForm world result read).getAppFnArgs
      | throwError "it returns a vector with elements that it never sets, such as `Vector\{Int}(undef, n)`, so they can be anything"
    let ok (y : Expr) := mkApp2 (mkConst ``Result.ok) (mkConst ``Val) y
    -- What the bytes of a number were written from.
    let (y', hy) ← match ← loaded? y.appArg! with
      | some (b, hb) => pure (mkApp y.appFn! b, ← mkCongrArg (mkApp (mkConst ``Result.ok) (mkConst ``Val)) (← mkCongrArg y.appFn! hb))
      | none => pure (y, ← mkEqRefl (ok y))
    let some type ← DataTy.of? t.E world | throwError "it returns a vector of elements that have no Lean type yet"
    let (x, hx) ← type.read world heap facts y'
    let claim ← withLocalDeclD `y (mkConst ``Val) fun y => do
      mkLambdaFVars #[y] (mkAnd (eqE result read (ok y)) (mkApp (← representsE world heap t.E x) y))
    let here := mkApp4 (mkConst ``Exists.intro [1]) (mkConst ``Val) claim y' (← mkAppM ``And.intro #[asProof (eqE result read (ok y')) hy, hx])
    let xs' := mkApp3 (mkConst ``List.cons [0]) t.E x xs
    h := asProof (holds i xs') (← mkAppM ``And.intro #[here, h])
    xs := xs'
  let proof ← applyTo ``isVector_known [(`w, world), (`α, t.E), (`heap, heap), (`xs, xs), (`a, a), (`m, mem.a), (`size, mem.size), (`first, mkNatLit first),
    (`o, mem.o), (`md, mem.md), (`h, h)]
  unless first + count.toNat ≤ length do throwError "it returns a vector that does not lie inside its memory"
  return (mkApp2 (mkConst ``List.toArray [0]) t.E xs, proof)

/-- The Julia value `v` as a readable `x`, with a proof of `JuliaType.represents world heap x v`. -/
partial def DataTy.read (world heap : Expr) (facts : Facts) (ty : DataTy) (v : Expr) : MetaM (Expr × Expr) := do
  -- The parts of a struct or a tuple: their readable values, the claims about them, and a proof of the claims.
  let readParts (parts : List DataTy) (vs : List Expr) : MetaM (List Expr × Expr × Expr) := do
    unless parts.length == vs.length do throwError "a struct with a field that is not set"
    let read ← (parts.zip vs).mapM fun (t, v) => t.read world heap facts v
    let claimTy ← mkArrow (mkConst ``Val) (.sort 0)
    let claims ← mkListLit claimTy (← (parts.zip read).mapM fun (t, x, _) => representsE world heap t.E x)
    let proof ← read.foldrM (init := (mkConst ``True, mkConst ``trivial)) fun (_, h) (p, all) => do
      let q ← inferType h
      return (mkAnd q p, mkApp4 (mkConst ``And.intro) q p h all)
    return (read.map (·.1), claims, proof.2)
  -- Keep the shape proof out of the returned expression for an updated argument.
  let rec updatedMatrix (t : Ty) (rows cols data : Expr) : Option Expr := do
    if let (``Array.setAt, #[α, xs, k, y]) := data.getAppFnArgs then
      return mkApp4 (mkConst ``JuliaMatrix.setLinear) α (← updatedMatrix t rows cols xs) k y
    let (``JuliaMatrix.rows, #[E, m]) := rows.getAppFnArgs | none
    guard (cols == mkApp2 (mkConst ``JuliaMatrix.cols) E m)
    let original := mkApp2 (mkConst ``JuliaMatrix.data) E m
    guard (data == (Ty.array t).load original)
    return t.loader?.elim m fun load => mkApp4 (mkConst ``JuliaMatrix.map) E t.E load m
  -- A string or a symbol that is not known: `h` says that `v` is `t.load s`.
  let known (t : Ty) (s h : Expr) : MetaM (Expr × Expr) := do
    let (x, same) ← readVariable t facts s
    if x == t.load s then return (x, h)
    let F ← withLocalDeclD `x t.E fun x => do mkLambdaFVars #[x] (mkApp (← representsE world heap t.E x) v)
    return (x, ← mkEqMP (← mkCongrArg F same) (mkApp2 (mkConst ``id [0]) (F.beta #[t.load s]) h))
  match ty with
  | .prim t =>
    let (x, h) ← lift t facts v.appArg!
    let h ← match t with
      | .float64 | .float32 => mkAppM ``And.intro #[← mkEqRefl v.getAppArgs[0]!, h]
      | _ => mkCongrArg v.appFn! h
    return (x, h)
  | .bits name p =>
    let (x, h) ← lift (.int p) facts v.appArg!
    return (mkApp (mkConst (name ++ `mk)) x, ← mkCongrArg v.appFn! h)
  | .nothing => return (mkConst ``Unit.unit, ← mkEqRefl v)
  | .string =>
    if let .proj ``SomeString 0 s := v.appArg! then return ← known .string s (mkApp (mkConst ``SomeString.val) s)
    return (mkStrLit (← stringOf v.appArg!), ← mkEqRefl v)
  | .symbol =>
    if let .proj ``SomeSymbol 0 s := v.appArg! then return ← known (.symbol world) s (mkApp2 (mkConst ``SomeSymbol.val) world s)
    let found ← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``World.symbols) world, v.appArg!]
    let some name ← evalString? found | throwError "it returns an unknown symbol"
    let known ← mkEqRefl (← mkAppM ``Option.some #[mkStrLit name])
    return (mkApp (mkConst ``JuliaSymbol.mk) (mkStrLit name), mkApp4 (mkConst ``knownSymbol) world v.appArg! (mkStrLit name) known)
  | .tuple parts =>
    let some (_, vs) := v.appArg!.listLit? | throwError "it returns a tuple of unknown length"
    let (xs, claims, h) ← readParts parts vs
    return (tupleE ((parts.map (·.E)).zip xs), mkApp4 (mkConst ``structOf) v.getAppArgs[0]! claims v.appArg! h)
  | .struct name false parts =>
    let some (_, vs) := v.appArg!.listLit? | throwError "it returns a struct of unknown size"
    let (xs, claims, h) ← readParts parts vs
    return (mkAppN (mkConst (name ++ `mk)) xs.toArray, mkApp4 (mkConst ``structOf) v.getAppArgs[0]! claims v.appArg! h)
  | .memory t =>
    let a := v.appArg!
    let some mem := memoryAt? heap a | throwError "it returns something other than a memory"
    let st := mem.md.getArg! 0
    let z := mem.md.getArg! 1
    let n := if mem.length.isAppOf ``count then mem.length.appArg! else mem.length
    let given := [(`w, world), (`heap, heap), (`a, a), (`st, st), (`z, z)]
    if t matches .unit | .string | .symbol _ then
      let (``Array.size, #[_, data]) := n.getAppFnArgs | throwError "the returned memory has no known contents"
      let x := mkApp2 (mkConst ``JuliaMemory.mk) t.memoryElem data
      if t matches .symbol _ then
        let (``symbolData, #[_, raw]) := data.getAppFnArgs | throwError "the returned symbols are not known"
        return (x, ← applyTo ``isSymbolMemory ((`raw, raw) :: given))
      return (x, ← applyTo (if t matches .unit then ``isUnitMemory else ``isStringMemory) ((`x, x) :: given))
    let some (_, _, c, _, xs) := fillParts? mem.cells | throwError "it returns a memory whose elements are not known"
    let e ← vectorElements world t mem
    let (x, hx) ← liftArray t facts xs
    let hx ← if t.loader?.isSome then pure hx else mkEqTrans (← mkAppM ``Array.map_id #[xs]) hx
    let goal ← mkEq n (mkApp2 (mkConst ``Array.size [0]) e.type xs)
    let some hn ← arithmetic? (facts ++ (← standing)) goal (products := false) | do
      trace[julia.run] "memory length {goal} from {← facts.mapM inferType}"
      throwError "it returns a memory with elements it never sets"
    if mem.indexed then
      let some hb ← arithmetic? (facts ++ (← standing)) (mkNatLE (mkNatMul mem.size n) (mkNatLit (2 ^ 41))) (products := false)
        | throwError "the returned memory may be too large"
      let h ← applyTo ``PackedElement.isMemory (given ++ [(`α, t.E), (`x, x), (`xs, xs), (`c, c), (`n, n),
        (`hx, hx), (`hn, hn), (`hb, hb), (`plain, ← fitCells world mem.size mem.layout c e facts)])
      return (mkApp2 (mkConst ``JuliaMemory.mk) t.E x, h)
    let h ← applyTo ``isMemory (given ++ [(`α, t.E), (`movable, ← movableInst world t.E), (`E, e.type), (`C, e.coding), (`l, e.layout),
      (`val, e.val), (`x, x), (`xs, xs), (`c, c), (`n, n), (`S, e.stores), (`load, t.loader?.getD (mkApp (mkConst ``id [1]) t.E)),
      (`hx, hx), (`hn, hn), (`plain, ← fitCells world mem.size mem.layout c e facts), (`stored, storedProof st mem.size mem.layout),
      (`hr, ← overElement e.type (loadedProof world heap t e.part))])
    return (mkApp2 (mkConst ``JuliaMemory.mk) t.E x, h)
  | .vector t | .matrix t =>
    let a := v.appArg!
    let some (dims, p, mem) := arrayAt? heap a | throwError "it returns something other than an array"
    if let [n] := dims then
      if (fillParts? mem.cells).isNone && !mem.length.isAppOf ``count then return ← DataTy.readKnown world heap facts t a n p mem
      unless n.isAppOf ``sizeBits do
        throwError "it returns a vector with elements that it never sets, such as `Vector\{Int}(undef, n)`, so they can be anything"
    let some (_, _, c, first, xs) := fillParts? mem.cells | throwError "it returns an array whose elements are not known"
    let e ← vectorElements world t mem
    let (x, hx) ← liftArray t facts xs
    let hx ← if t.loader?.isSome then pure hx else mkEqTrans (← mkAppM ``Array.map_id #[xs]) hx
    let prove (p : Expr) : MetaM Expr := do
      let some h ← arithmetic? facts p (products := false) | do
        trace[julia.run] "vector bound {p} from {← facts.mapM inferType}"
        throwError "it returns a vector that may not lie inside its memory"
      return h
    let size (xs : Expr) := mkApp2 (mkConst ``Array.size [0]) e.type xs
    let bits := mkApp2 (mkConst ``sizeBits) e.type xs
    let (shape, n, hn, result) ← match dims with
      | [n] => do
        let hn ← castEq n bits
          (← mkCongrArg (mkApp (mkConst ``BitVec.ofNat) (mkNatLit 64)) (← prove (← mkEq (← mkAppM ``Array.size #[n.appArg!]) (size xs))))
        pure (mkConst ``ArrayShape.vector, n, hn, x)
      | [r, s] => do
        unless r.isAppOf ``BitVec.ofNat && s.isAppOf ``BitVec.ofNat do throwError "the dimensions of a matrix are not known"
        let (rows, cols) := (r.appArg!, s.appArg!)
        let matrix ← match updatedMatrix t rows cols x with
          | some m => pure m
          | none => do
            let len ← prove (← mkEq (← mkAppM ``Array.size #[x]) (mkNatMul rows cols))
            pure (mkApp5 (mkConst ``JuliaMatrix.mk) t.E rows cols x len)
        let shape := Expr.lam `n (mkApp (mkConst ``BitVec) (mkNatLit 64)) (mkApp2 (mkConst ``ArrayShape.matrix) rows cols) .default
        pure (shape, bits, ← mkEqRefl bits, matrix)
      | _ => throwError "it returns an array with {dims.length} dimensions"
    let stored := if mem.indexed then [] else [(`hs, storedProof (mem.md.getArg! 0) mem.size mem.layout)]
    let h ← applyTo (if mem.indexed then ``PackedElement.isVector else ``isArray) (stored ++ [(`shape, shape), (`w, world), (`α, t.E), (`E, e.type), (`C, e.coding), (`l, e.layout), (`val, e.val), (`heap, heap), (`x, x), (`xs, xs),
      (`a, a), (`m, mem.a), (`first, first), (`o, mem.o), (`md, mem.md), (`c, c), (`n, n), (`S, e.stores),
      (`load, t.loader?.getD (mkApp (mkConst ``id [1]) t.E)), (`hx, hx), (`hn, hn), (`plain, ← fitCells world mem.size mem.layout c e facts),
      (`hin, ← prove (mkNatLE (mkNatAdd first (size xs)) mem.length)), (`hwin, ← prove (mkNatLE (mkNatMul mem.size mem.length) (mkNatLit (2 ^ 41)))),
      (`hr, ← overElement e.type (loadedProof world heap t e.part))])
    return (result, h)
  | .struct name true parts =>
    let some (tag, vs) ← storedObject? heap v.appArg! | throwError "it returns an object with a field that is not set"
    let (xs, claims, h) ← readParts parts vs
    let vals ← mkListLit (mkConst ``Val) vs
    let found ← mkAppM ``GetElem?.getElem? #[heap, v.appArg!]
    return (mkAppN (mkConst (name ++ `mk)) xs.toArray,
      mkAppN (mkConst ``objectOf) #[heap, v.appArg!, tag, claims, vals, ← mkEqRefl found, h])
  | .cases _ alternatives =>
    if let (_, .enumerator _ width _) :: _ := alternatives then
      if let (``enumBits, #[_, _, x]) := v.appArg!.getAppFnArgs then
        let (y, h) ← liftParts facts x
        return (y, ← mkCongrArg v.appFn! (← mkCongrArg v.appArg!.appFn! h))
      let some k := (← kw (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit width) v.appArg!)).rawNatLit?
        | throwError "it returns a value of `{ty.julia (← getEnv)}` that it computes as a number, which has no readable form yet"
      let some (c, _) := alternatives.find? fun | (_, .enumerator _ _ n) => (n % 2 ^ width).toNat == k | _ => false
        | throwError "it returns the number {k} as a `{ty.julia (← getEnv)}`, which no name stands for"
      return (c, ← mkEqRefl v)
    let t ← valueTy world heap v
    let rec find (ty : DataTy) : Option (Expr → Expr) := match ty with
      | .cases _ alternatives => alternatives.findSome? fun (c, s) =>
        if c.isAppOf ``Maybe.nothing then if t matches .nothing then some fun _ => c else none else
        if s.E == t.E then some (mkApp c) else (find s).map fun f => mkApp c ∘ f
      | _ => none
    let some wrap := find ty | throwError "it returns a value of type `{t.julia (← getEnv)}` where `{ty.julia (← getEnv)}` is expected"
    let (x, h) ← t.read world heap facts v
    return (wrap x, h)
  | .typeValue _ | .enumerator .. => throwError "it returns a type or another value that has no Lean type"

end

/-! ## Arguments

The machine gets arbitrary bits, including noncanonical NaNs. Only their decoded value may occur in the
readable function. -/

/-- A number, a string or a symbol that the machine starts with. -/
structure Input where
  /-- What the readable function sees. -/
  param : Expr
  /-- A variable for the bits, or `param` itself where a number has just one encoding. For a string or a symbol, a
  `SomeString` or a `SomeSymbol`. -/
  raw : Expr
  /-- The machine's value. -/
  value : Expr
  /-- `param` in terms of `raw`. -/
  decoded : Expr
  /-- The theorem that covers all encodings of a number, if there are several. -/
  cover : Option Name
  /-- For a vector: the machine's elements, variables that the readable function never sees, and what is known about them. -/
  hidden : Array Expr := #[]
  /-- For a vector whose elements have objects. Then `hidden` starts with the memory that holds these. -/
  inner : Option InnerStart := none
  deriving Inhabited

/-- A memory is one allocation. Only the encoding of the elements and any padding are hidden. -/
def withMemoryInput {α : Type} [Inhabited α] (world : Expr) (name : Name) (t : Ty) (param : Expr) (next : Input → MetaM α) : MetaM α := do
  let (_, st, z) ← storageOf world t
  let inst ← synthInstance (mkApp2 (mkConst ``MemoryElement) world t.memoryElem)
  let make (n c : Expr) := mkAppN (mkConst ``withMemory) #[world, t.memoryElem, inst, st, z, n, c]
  let data := mkApp2 (mkConst ``JuliaMemory.data) t.memoryElem param
  let n := mkApp2 (mkConst ``Array.size [0]) t.memoryElem data
  if t matches .symbol _ then
    let sym := mkApp (mkConst ``SomeSymbol) world
    let rawTy := mkApp (mkConst ``Array [0]) (mkApp (mkConst ``Option [0]) sym)
    return ← withLocalDeclD name rawTy fun raw => do
      let data := mkApp2 (mkConst ``symbolData) world raw
      let decoded := mkApp2 (mkConst ``JuliaMemory.mk) t.memoryElem data
      let n := mkApp2 (mkConst ``Array.size [0]) t.memoryElem data
      let slots ← mkAppM ``Array.map #[mkApp (mkConst ``symbolSlot) world, raw]
      let cells ← mkAppM ``refCells #[mkApp (mkConst ``symbolRef) world, slots]
      withLocalDeclD holdsFor (mkNatLE (mkNatMul (mkNatLit 8) n) (mkNatLit (2 ^ 41))) fun h =>
        next { param, raw, decoded, value := make n cells, cover := some ``allPlacedSymbolMemory, hidden := #[h] }
  if t matches .unit | .string then
    let (c, bound) ← if t matches .unit then
      pure (mkConst ``emptyMemoryCells, mkNatLE n (mkNatLit (2 ^ 63 - 2)))
    else do
      let slots ← mkAppM ``Array.map #[mkConst ``stringSlot, data]
      pure (← mkAppM ``refCells #[mkConst ``stringRef, slots], mkNatLE (mkNatMul (mkNatLit 8) n) (mkNatLit (2 ^ 41)))
    return ← withLocalDeclD holdsFor bound fun h =>
      next { param, raw := param, decoded := param, value := make n c, cover := none, hidden := #[h] }
  let store ← elementStore world t
  let e := store.elements
  let go (raw decoded xs length : Expr) := withLocalDeclD `others (mkConst ``Cells) fun c => do
    let bytes := mkNatMul store.size length
    let packed := st.isAppOf ``ElementStorage.union
    let claims := #[mkNatLE bytes (mkNatLit (2 ^ 41)), mkApp3 (mkConst ``Cells.Fit) store.size store.layout c]
    let claims := if packed then claims else claims.push (mkApp (mkConst ``Cells.Fixed) c)
    withLocalDeclsDND (claims.map (holdsFor, ·)) fun hs => do
      let cells := if packed then
          mkAppN (mkConst ``Packing.fill) #[e.type, e.coding, mkApp (mkConst ``count) length, c, mkNatLit 0, xs]
        else mkAppN (mkConst ``Coding.fill) #[e.type, e.coding, c, mkNatLit 0, xs]
      next { param, raw, value := make length cells, decoded, cover := if t.encoded then some ``allPlacedMemory else none, hidden := #[c] ++ hs }
  if !t.encoded then return ← go param param ((Ty.array t).stored data) n
  withLocalDeclD name (Ty.array t).machine fun raw => do
    let xs := (Ty.array t).load raw
    go raw (mkApp2 (mkConst ``JuliaMemory.mk) t.E xs) raw (mkApp2 (mkConst ``Array.size [0]) t.E xs)

def readableInputs (inputs : Array Input) (e : Expr) : Expr :=
  inputs.foldl (init := e) fun e i =>
    if i.cover.isNone then e else e.replace fun a => do
      if a == i.decoded then return i.param
      if let (``JuliaMatrix.map, #[E, α, load, m]) := i.decoded.getAppFnArgs then
        let data := mkApp2 (mkConst ``JuliaMatrix.data) E m
        if a == mapE E α load data then
          return mkApp2 (mkConst ``JuliaMatrix.data) α i.param
        for field in [``JuliaMatrix.rows, ``JuliaMatrix.cols] do
          if a == mkApp2 (mkConst field) E m then return mkApp2 (mkConst field) α i.param
      let (``JuliaMemory.mk, #[α, data]) := i.decoded.getAppFnArgs | none
      let visible := mkApp2 (mkConst ``JuliaMemory.data) α i.param
      if a == data then return visible
      let (``SomeSymbol.name, #[_, sym]) := a.getAppFnArgs | none
      let (``symbolAt, #[_, raw, index, _]) := sym.getAppFnArgs | none
      guard (raw == i.raw)
      return mkApp2 (mkConst ``symbolName) visible index

/-- No objects. -/
def emptyHeap : Expr := mkApp2 (mkConst ``List.toArray [0]) (mkConst ``HeapObject) (mkApp (mkConst ``List.nil [0]) (mkConst ``HeapObject))

/-- The machine's value for the argument `k`, whose numbers are the `param`s of inputs, and the memory with its objects
right behind those of `heap`. -/
def DataTy.start (world : Expr) (inputs : Array Input) (t : DataTy) (k : Given) (heap : Expr := emptyHeap) : MetaM (Expr × Expr) := do
  let values ← k.numbers.mapM fun x => do
    let some i := inputs.find? (·.param == x) | throwError "unknown number {x}"
    return i.value
  (t.value world (k.fill values)).run heap

/-- `e` while the first `n` inputs are still bits. -/
def whileBits (inputs : Array Input) (n : Nat) (e : Expr) : Expr := (inputs.extract 0 n).foldl (init := e) fun e i =>
  if i.cover.isNone then e else e.replaceFVar i.param i.decoded

/-- `P` is a claim about the machine's value of an argument, in terms of the `param`s. `h` proves it for the value of
`k`, in terms of the decoded bits of every input up to the last one in `k`. The result proves
`∀ v, JuliaType.represents world #[] x v → P v` for the readable value `x` of `k`. -/
partial def DataTy.cover (world : Expr) (inputs : Array Input) (n : Nat) (t : DataTy) (k : Given) (P : Expr → MetaM Expr) (h : Expr) :
    MetaM Expr := do
  let val := mkConst ``Val
  let before := whileBits inputs
  let constant : MetaM Expr := do
    let predicate ← withLocalDeclD `v val fun v => do mkLambdaFVars #[v] (before n (← P v))
    return mkApp3 (mkConst ``allEq) (← t.start world inputs k).1 predicate h
  let struct_ (parts : List DataTy) (ks : List Given) : MetaM Expr := do
    let tag ← tagE world t.E
    let fields := (parts.zip ks).toArray
    let values ← fields.mapM fun (t, k) => return (← t.start world inputs k).1
    let claims ← fields.mapM fun (t, k) => representsE world emptyHeap t.E (t.term k)
    -- What remains to be shown when the first fields have the values `given`.
    let rec claim (given : List Expr) : MetaM Expr := do
      match claims[given.length]? with
      | none => P (mkApp2 (mkConst ``Val.struct_) tag (← mkListLit val given))
      | some r => withLocalDeclD `v val fun v => do mkForallFVars #[v] (← mkArrow (mkApp r v) (← claim (given ++ [v])))
    let mut h := h
    for (t, k) in fields.reverse, i in (List.range fields.size).reverse do
      let given := (values.extract 0 i).toList
      let earlier := (fields.extract 0 i).foldl (init := n) fun n (_, k) => n + k.numbers.length
      h ← DataTy.cover world inputs earlier t k (fun v => claim (given ++ [v])) h
    let predicate ← withLocalDeclD `v val fun v => do mkLambdaFVars #[v] (before n (← P v))
    let rs ← mkListLit (← mkArrow val (.sort 0)) (claims.toList.map (before n))
    return mkApp4 (mkConst ``allStruct) tag rs predicate h
  match t, k with
  | .prim _, .number x | .bits .., .number x | .string, .number x | .symbol, .number x =>
    let some n := inputs.findIdx? (·.param == x) | throwError "unknown number {x}"
    let some cover := inputs[n]!.cover | constant
    let i := inputs[n]!
    let motive ← withLocalDeclD `v val fun v => do mkLambdaFVars #[i.param, v] (before n (← P v))
    return mkApp4 (mkConst cover) world motive (← mkLambdaFVars #[i.raw] h) i.param
  | .tuple parts, .parts ks | .struct _ _ parts, .parts ks => struct_ parts ks
  | .cases _ alternatives, .alternative i k => match alternatives[i]? with
    | some (_, t) => DataTy.cover world inputs n t k P h
    | none => throwError "no such constructor"
  | _, _ => constant

/-- `cover` for an argument that can have objects, where the memory `heap` has those of the arguments before it. `prove` proves
the claim where the bits of its first argument are known. `P` is a claim
about the machine's value and the memory with the objects of this argument. The result proves
`∀ v after, JuliaType.placed x heap v after → P v after`. -/
partial def DataTy.coverPlaced (world : Expr) (inputs earlier : Array Input) (t : DataTy) (k : Given) (heap : Expr)
    (P : Expr → Expr → MetaM Expr) (prove : Array Input → Expr → Expr → MetaM Expr) : MetaM Expr := do
  let val := mkConst ``Val
  let memory := mkConst ``Heap
  let before := whileBits earlier earlier.size
  let predicate ← withLocalDeclD `v val fun v => withLocalDeclD `after memory fun after => do
    mkLambdaFVars #[v, after] (before (← P v after))
  -- `whole` makes the argument from the values of its fields and the memory with their objects.
  let fields (lemma_ : Name) (parts : List DataTy) (ks : List Given) (whole : Expr → List Expr → Expr → MetaM (Expr × Expr)) :
      MetaM Expr := do
    let tag ← tagE world t.E
    let places ← (parts.zip ks).mapM fun (t, k) => placedE world t.E (t.term k)
    -- What remains to be shown when the first fields have the values `given`.
    let rec claim (given : List Expr) (heap : Expr) : MetaM Expr := do
      let some p := places[given.length]? | let (v, after) ← whole tag given heap; P v after
      withLocalDeclD `v val fun v => withLocalDeclD `after memory fun after => do
        mkForallFVars #[v, after] (← mkArrow (mkApp3 p heap v after) (← claim (given ++ [v]) after))
    let rec go (earlier : Array Input) (given : List Expr) (heap : Expr) : List (DataTy × Given) → MetaM Expr
      | [] => do
        let (v, after) ← whole tag given heap
        prove earlier v after
      | (t, k) :: rest =>
        t.coverPlaced world inputs earlier k heap (fun v after => claim (given ++ [v]) after) fun earlier v after =>
          go earlier (given ++ [v]) after rest
    let ps ← mkListLit (mkConst ``Placing) (places.map before)
    return mkAppN (mkConst lemma_) #[tag, ps, heap, predicate, ← go earlier [] heap (parts.zip ks)]
  match t, k with
  | .tuple parts, .parts ks | .struct _ false parts, .parts ks =>
    fields ``allPlacedStruct parts ks fun tag vs after => return (mkApp2 (mkConst ``Val.struct_) tag (← mkListLit val vs), after)
  | .struct _ true parts, .parts ks =>
    fields ``allPlacedObject parts ks fun tag vs heap => do placeObject heap tag (← mkListLit val vs)
  | .cases _ alternatives, .alternative i k =>
    let some (_, t) := alternatives[i]? | throwError "no such constructor"
    t.coverPlaced world inputs earlier k heap P prove
  | .string, .number x =>
    let some i := inputs.find? (·.param == x) | throwError "unknown string {x}"
    let motive ← withLocalDeclD `v val fun v => withLocalDeclD `after memory fun after => do
      mkLambdaFVars #[i.param, v, after] (before (← P v after))
    let h ← prove (earlier.push i) i.value heap
    return mkApp5 (mkConst ``allPlacedString) world heap motive (← mkLambdaFVars (#[i.raw] ++ i.hidden) h) x
  | .vector t, .number x | .matrix t, .number x | .memory t, .number x =>
    let some i := inputs.find? (·.param == x) | throwError "unknown array {x}"
    let motive ← withLocalDeclD `v val fun v => withLocalDeclD `after memory fun after => do
      mkLambdaFVars #[i.param, v, after] (before (← P v after))
    let memory := i.value.isAppOf ``withMemory
    let matrix := i.value.isAppOf ``withArray
    let (v, after) ← (if memory then DataTy.memory t else if matrix then DataTy.matrix t else DataTy.vector t).start world inputs k heap
    let h ← prove (earlier.push i) v after
    if i.inner.isSome then
      let proof ← mkLambdaFVars (#[i.hidden[0]!, i.raw] ++ i.hidden.extract 1 i.hidden.size) h
      let s ← innerStore world t
      let e := s.elements
      let inner ← mkAppOptM ``JuliaVector.inner #[some world, some t.E, none]
      let some_ ← whnf inner
      let addressed (k : Expr → Expr → MetaM Expr) := withLocalDeclsDND #[(`lo, mkConst ``Nat), (`home, mkConst ``Heap)] fun xs => do
        mkLambdaFVars xs (← k xs[0]! xs[1]!)
      let good ← addressed fun lo home => innerClaim world lo home t
      let hl ← addressed fun lo home => withLocalDeclD `x t.E fun x => do mkLambdaFVars #[x] (← innerEncoded world lo home t e.part x)
      let coverage ← applyTo ``allPlacedInner [(`w, world), (`α, t.E), (`E, e.type), (`C, mkApp s.family (mkApp (mkConst ``id [1]) (mkConst ``Nat))), (`l, e.layout), (`val, e.val),
        (`st, s.storage), (`z, s.zeroinit), (`rel, some_.appArg!), (`inner, ← mkEqRefl inner), (`good, good), (`S, e.stores), (`load, t.loader?.getD (mkApp (mkConst ``id [1]) t.E)),
        (`stored, storedProof s.storage s.size e.layout), (`hl, hl), (`before, heap), (`P, motive), (`h, proof)] (last := `h)
      return mkApp coverage x
    let proof ← mkLambdaFVars (#[i.raw] ++ i.hidden) h
    if memory && (t matches .unit | .string | .symbol _) then
      let (_, st, z) ← storageOf world t
      let cover := match t with | .unit => ``allPlacedUnitMemory | .symbol _ => ``allPlacedSymbolMemory | _ => ``allPlacedStringMemory
      let theorem_ ← applyTo cover
        [(`w, world), (`st, st), (`z, z), (`before, heap), (`P, motive), (`h, proof)] (last := `h)
      return mkApp theorem_ x
    let store ← elementStore world t
    if store.storage.isAppOf ``ElementStorage.union then
      let coverage ← applyTo (if memory then ``PackedElement.allMemories else ``PackedElement.allVectors)
        [(`w, world), (`α, t.E), (`before, heap), (`P, motive), (`h, proof)] (last := `h)
      return mkApp coverage x
    let e := store.elements
    let encoded ← withLocalDeclsDND #[(`heap, mkConst ``Heap), (`x, t.E)] fun xs => do mkLambdaFVars xs (← encodedProof world xs[0]! t e.part xs[1]!)
    let given := [(`plain, ← mkEqRefl (← mkAppOptM ``JuliaVector.inner #[some world, some t.E, none])), (`w, world), (`α, t.E), (`E, e.type), (`C, e.coding), (`l, e.layout), (`val, e.val), (`z, store.zeroinit), (`S, e.stores),
      (`st, store.storage), (`stored, storedProof store.storage store.size store.layout),
      (`load, t.loader?.getD (mkApp (mkConst ``id [1]) t.E)), (`hl, encoded),
      (`before, heap), (`P, motive), (`h, proof)]
    if matrix then
      let cover := if t.loader?.isSome then ``allPlacedMatrix else ``allPlacedMatrix_same
      return mkApp (← applyTo cover given (last := `h)) x
    let given ← if memory then pure ((`movable, ← movableInst world t.E) :: given) else pure given
    let theorem_ ← match t, t.loader?, t.storer? with
      | .bool, _, _ | .enumeration _, _, _ => applyTo (if memory then ``allPlacedMemory_same else ``allPlacedVector_same) given (last := `h)
      | _, some load, some store => do
        let same ← overElement t.element fun e => do castEq (mkApp store (mkApp load e)) e (← mkEqRefl e)
        applyTo (if memory then ``allPlacedMemory_stored else ``allPlacedVector_stored) (given ++ [(`store, store), (`hstore, same)]) (last := `h)
      | _, _, _ => applyTo (if memory then ``allPlacedMemory else ``allPlacedVector) given (last := `h)
    return mkApp theorem_ x
  | _, _ =>
    let known := earlier ++ inputs.filter (k.numbers.contains ·.param)
    let (v, _) ← t.start world inputs k heap
    let h ← DataTy.cover world known earlier.size t k (P · heap) (← prove known v heap)
    let r ← match t with
      | .enumerator .. => withLocalDeclD `v val fun v' => do mkLambdaFVars #[v'] (← mkEq v' v)
      | _ => pure (before (← representsE world heap t.E (t.term k)))
    return mkApp4 (mkConst ``allPlacedValue) heap r predicate h

/-- Take `x : t` apart into its numbers, with a `match` where `t` has several constructors, and go on with `next`,
which returns a value of the type `R`. -/
partial def DataTy.takeApart (R : Expr) (t : DataTy) (x : Expr) (next : Given → MetaM Expr) : MetaM Expr := do
  let rec fields : List (DataTy × Expr) → List Given → (List Given → MetaM Expr) → MetaM Expr
    | [], done, next => next done.reverse
    | (t, x) :: rest, done, next => t.takeApart R x fun k => fields rest (k :: done) next
  match t with
  | .prim _ | .vector _ | .matrix _ | .memory _ | .string | .symbol => next (.number x)
  | .bits name _ => next (.number (mkApp (mkConst (name ++ (getStructureFields (← getEnv) name)[0]!)) x))
  | .nothing | .typeValue _ | .enumerator .. => next .constant
  | .tuple parts =>
    let rec projections : List DataTy → Expr → List Expr
      | [_], x => [x]
      | a :: rest, x =>
        let b := prodTy (rest.map (·.E))
        mkApp3 (mkConst ``Prod.fst [0,0]) a.E b x :: projections rest (mkApp3 (mkConst ``Prod.snd [0,0]) a.E b x)
      | [], _ => []
    fields (parts.zip (projections parts x)) [] fun ks => next (.parts ks)
  | .struct name _ parts =>
    let names := getStructureFields (← getEnv) name
    fields (parts.zip (names.toList.map fun n => mkApp (mkConst (name ++ n)) x)) [] fun ks => next (.parts ks)
  | .cases type alternatives =>
    let branches ← alternatives.zipIdx.mapM fun ((c, t), i) => do
      if (← inferType c).isForall then
        withLocalDeclD (← freshName t) t.E fun y => do mkLambdaFVars #[y] (← t.takeApart R y fun k => next (.alternative i k))
      else next (.alternative i .constant)
    let cases := type.getAppFn.constName! ++ `cases
    let some value := (← getConstInfo cases).value? | throwError "`{cases}` has no value"
    Core.betaReduce (value.beta (type.getAppArgs ++ #[R, x] ++ branches.toArray))
where
  freshName (t : DataTy) : MetaM Name := do
    let short : Name := match t with | .prim _ => `value | .struct name .. => .mkSimple ((name.getString!.take 1).toString.toLower) | _ => `x
    let taken := (← getLCtx).foldl (init := []) fun ns d => d.userName :: ns
    return ((short :: (List.range 100).map fun i => short.appendAfter s!"{i+2}").find? (!taken.contains ·)).getD short

/-- Prove `∀ x : t, G x` from proofs of `G x` for every way to make an `x`, where its numbers are variables. -/
partial def DataTy.forAll (t : DataTy) (name : Name) (G : Expr → MetaM Expr) (prove : Given → MetaM Expr) : MetaM Expr := do
  let rec fields (whole : List Expr → MetaM Expr) :
      List (DataTy × Name) → List Given → List Expr → (List Given → MetaM Expr) → MetaM Expr
    | [], ks, _, prove => prove ks.reverse
    | (t, n) :: rest, ks, xs, prove =>
      -- For all values of the later fields.
      let rec claim : List (DataTy × Name) → List Expr → MetaM Expr
        | [], xs => whole xs.reverse
        | (t, n) :: rest, xs => withLocalDeclD n t.E fun x => do mkForallFVars #[x] (← claim rest (x :: xs))
      t.forAll n (fun x => claim rest (x :: xs)) fun k => fields whole rest (k :: ks) (t.term k :: xs) prove
  match t with
  | .prim _ | .vector _ | .matrix _ | .memory _ | .string | .symbol => withLocalDeclD name t.E fun x => do mkLambdaFVars #[x] (← prove (.number x))
  | .bits s p =>
    let h ← withLocalDeclD name p.E fun x => do mkLambdaFVars #[x] (← prove (.number x))
    withLocalDeclD name t.E fun x => do
      mkLambdaFVars #[x] (mkApp h (mkApp (mkConst (s ++ (getStructureFields (← getEnv) s)[0]!)) x))
  | .nothing | .typeValue _ | .enumerator .. =>
    withLocalDeclD name t.E fun x => do mkLambdaFVars #[x] (← prove .constant)
  | .tuple parts =>
    let h ← fields (fun xs => G (tupleE ((parts.map (·.E)).zip xs))) (parts.zipIdx.map fun (t, i) => (t, name.appendAfter s!"_{i+1}")) [] []
      fun ks => prove (.parts ks)
    withLocalDeclD name t.E fun x => do
      let mut xs := #[]
      let mut rest := x
      for i in [1:parts.length] do
        let types := parts.drop (i - 1)
        let (a, b) := (types.head!.E, prodTy (types.tail!.map (·.E)))
        xs := xs.push (mkApp3 (mkConst ``Prod.fst [0,0]) a b rest)
        rest := mkApp3 (mkConst ``Prod.snd [0,0]) a b rest
      mkLambdaFVars #[x] (mkAppN h (xs.push rest))
  | .struct s _ parts =>
    let names := (getStructureFields (← getEnv) s).toList
    let h ← fields (fun xs => G (mkAppN (mkConst (s ++ `mk)) xs.toArray)) (parts.zip names) [] [] fun ks => prove (.parts ks)
    withLocalDeclD name t.E fun x => do
      mkLambdaFVars #[x] (mkAppN h (names.toArray.map fun n => mkApp (mkConst (s ++ n)) x))
  | .cases type alternatives =>
    withLocalDeclD name type fun x => do
      let motive ← withLocalDeclD name type fun x => do mkLambdaFVars #[x] (← G x)
      let branches ← alternatives.zipIdx.mapM fun ((c, t), i) => do
        if (← inferType c).isForall then t.forAll name (fun y => G (mkApp c y)) fun k => prove (.alternative i k)
        else prove (.alternative i .constant)
      let I := type.getAppFn.constName!
      let levels := type.getAppFn.constLevels!
      mkLambdaFVars #[x] (mkAppN (mkConst (I ++ `casesOn) (.zero :: levels)) (type.getAppArgs ++ #[motive, x] ++ branches))

end J2L.Import
