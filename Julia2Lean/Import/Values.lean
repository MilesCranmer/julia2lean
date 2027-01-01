import Julia2Lean.Import.Readable
import Julia2Lean.Import.VectorData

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
  /-- One of several constructors, each with nothing or one value. `type` is the Lean type. -/
  | cases (type : Expr) (alternatives : List (Expr × DataTy))
  /-- A constructor of an `@enum` type has no value: Julia stores the number `n` for it. -/
  | enumerator (type : Expr) (width : Nat) (n : Int)
  deriving Inhabited

partial def DataTy.E : DataTy → Expr
  | .prim t => t.E
  | .nothing => mkConst ``Unit
  | .string => mkConst ``String
  | .symbol => mkConst ``JuliaSymbol
  | .tuple parts => prodTy (parts.map E)
  | .struct name _ _ | .bits name _ | .typeValue name => mkConst name
  | .cases type _ | .enumerator type _ _ => type
  | .vector t => (Ty.array t).E

/-- The type as Julia writes it. -/
partial def DataTy.julia (env : Environment) : DataTy → String
  | .prim (.int p) => p.name
  | .prim .float64 => "Float64"
  | .prim .float32 => "Float32"
  | .prim .bool => "Bool"
  | .prim .string => "String"
  | .prim (.symbol _) => "Symbol"
  | .prim .unit => "Nothing"
  | .prim (.struct (some name) _) => ((dataTypes.getState env).find? name).elim name.toString (·.julia)
  | .prim (.struct none parts) => s!"Tuple\{{", ".intercalate (parts.map fun (_, t) => julia env (.prim t))}}"
  | .prim .count | .prim (.array _) => "Int64"
  | .vector t => s!"Vector\{{(DataTy.prim t).julia env}}"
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
  | .vector _ => true
  | _ => false

/-- What is known about a value: the numbers, strings and symbols in it, and the constructor for each choice. -/
inductive Given where
  | number (x : Expr)
  /-- There is only one such value. -/
  | constant
  /-- The empty vector on the memory that all empty vectors of its type share. -/
  | shared
  | parts (ks : List Given)
  | alternative (i : Nat) (k : Given)
  deriving Inhabited

/-- Every way to choose the constructors. The numbers are still open. -/
partial def DataTy.shapes : DataTy → List Given
  | .prim _ | .bits .. | .vector _ | .string | .symbol => [.number default]
  | .nothing | .typeValue _ | .enumerator .. => [.constant]
  | .tuple parts | .struct _ _ parts => (all parts).map .parts
  | .cases _ alternatives => alternatives.zipIdx.flatMap fun ((_, t), i) => t.shapes.map (.alternative i)
where
  all : List DataTy → List (List Given)
    | [] => [[]]
    | t :: ts => let rest := all ts; t.shapes.flatMap fun k => rest.map (k :: ·)

/-- Every way to put some of the vectors in `k` on the memory that empty vectors share, first the one with none of them. -/
partial def DataTy.sharings : DataTy → Given → List Given
  | .vector _, k => [k, .shared]
  | .tuple parts, .parts ks | .struct _ _ parts, .parts ks => (all (parts.zip ks)).map .parts
  | .cases _ alternatives, .alternative i k => ((alternatives[i]?.map fun (_, t) => t.sharings k).getD []).map (.alternative i)
  | _, k => [k]
where
  all : List (DataTy × Given) → List (List Given)
    | [] => [[]]
    | (t, k) :: rest => let rest := all rest; (t.sharings k).flatMap fun k => rest.map (k :: ·)

/-- For each number, string, symbol and vector in `k`, in order: is it an empty vector on the shared memory? -/
partial def Given.shares : Given → List Bool
  | .number _ => [false]
  | .shared => [true]
  | .constant => []
  | .parts ks => ks.flatMap shares
  | .alternative _ k => k.shares

/-- The constructors that `k` chooses, in order. -/
partial def Given.path : Given → List Nat
  | .number _ | .constant | .shared => []
  | .parts ks => ks.flatMap path
  | .alternative i k => i :: k.path

partial def Given.numbers : Given → List Expr
  | .number x => [x]
  | .constant | .shared => []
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
  | t@(.prim _), _ | t@(.vector _), _ | t@(.bits ..), _ | t@.string, _ | t@.symbol, _ => return [(name, t)]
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
  | .prim _, .number x | .vector _, .number x | .string, .number x | .symbol, .number x => x
  | .vector t, .shared => mkApp2 (mkConst ``List.toArray [0]) t.E (mkApp (mkConst ``List.nil [0]) t.E)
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

/-- `JuliaVector world t`, and how a session stores the elements of a `Vector` of `t`: `memoryStorage`. -/
def storageOf (world : Expr) (t : Ty) : MetaM (Expr × Expr × Expr) := do
  let inst ← synthInstance (mkApp2 (mkConst ``JuliaVector) world t.E)
  let parameters := mkApp3 (mkConst ``JuliaVector.parameters) world t.E inst
  let type := mkApp2 (mkConst ``JType.dt) (mkApp (mkConst ``WellKnown.genericMemory) (mkApp (mkConst ``World.wk) world)) parameters
  let storageTy := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``ElementStorage) (mkConst ``Bool)
  let found ← normalForm world (mkApp (mkConst ``Result) storageTy) (mkApp2 (mkConst ``memoryStorage) world type)
  return (inst, found.appArg!.getArg! 2, found.appArg!.appArg!)

/-- The memory that empty vectors of `t` share, where `heap` is in memory: its address, and `heap` with that memory. -/
def sharedMemory (world : Expr) (t : Ty) (heap : Expr) : MetaM (Expr × Expr) := do
  let (inst, storage, zeroinit) ← storageOf world t
  let (``Result.ok, #[_, found]) := (← kw (mkApp4 (mkConst ``emptyMemoryOf) world t.E inst heap)).getAppFnArgs
    | throwError "a vector of `{t.E}` is not supported yet"
  let size (heap : Expr) : MetaM Expr := kw (mkApp2 (mkConst ``Array.size [0]) (mkConst ``HeapObject) heap)
  let value ← kw (mkApp3 (mkConst ``Prod.fst [0,0]) (mkConst ``Val) (mkConst ``Heap) found)
  let some m := (← kw value.appArg!).rawNatLit? | throwError "the address of the empty memory is not known"
  if (← size (mkApp3 (mkConst ``Prod.snd [0,0]) (mkConst ``Val) (mkConst ``Heap) found)) == (← size heap) then return (mkNatLit m, heap)
  return (mkNatLit m, mkApp3 (mkConst ``Array.push [0]) (mkConst ``HeapObject) heap
    (mkAppN (mkConst ``sharedMemoryObject) #[world, t.E, inst, storage, zeroinit, mkNatLit m]))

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
  | .vector _, .number v =>
    -- `v` is `withVector ...`, without the memory before it.
    let before ← get
    set (mkAppN v.getAppFn (v.getAppArgs.set! 7 before))
    return mkApp (mkConst ``Val.obj) (mkApp2 (mkConst ``Array.size [0]) (mkConst ``HeapObject) before)
  | .vector t, .shared =>
    let (m, between) ← sharedMemory world t (← get)
    let (inst, _) ← storageOf world t
    let address := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkApp (mkConst ``memoryAddress) m)
    set (mkApp3 (mkConst ``Array.push [0]) (mkConst ``HeapObject) between
      (mkAppN (mkConst ``vectorObject) #[world, t.E, inst, m, address, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)]))
    return mkApp (mkConst ``Val.obj) (mkApp2 (mkConst ``Array.size [0]) (mkConst ``HeapObject) between)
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
  let env ← getEnv
  for (name, _) in dataTypes.getState env do
    let some inst ← synthInstance? (mkApp2 (mkConst ``JuliaType) world (mkConst name)) | continue
    if (Kernel.isDefEq env (← getLCtx) (mkApp3 (mkConst ``JuliaType.type) world (mkConst name) inst) tag) matches .ok true then
      return some name
  return none

/-- The Lean type for the Julia type `tag`, if there is one. -/
partial def leanType? (world tag : Expr) : MetaM (Option Expr) := do
  if let some t ← tyFor? world tag then return some t.E
  if ← isJuliaType world tag ``WellKnown.nothing then return some (mkConst ``Unit)
  if ← isJuliaType world tag ``WellKnown.string then return some (mkConst ``String)
  if ← isJuliaType world tag ``WellKnown.symbol then return some (mkConst ``JuliaSymbol)
  let written : MetaM (Option Expr) := return (← writtenType? world tag).map (mkConst ·)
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
  if let some t ← tyFor? world tag then return some t
  unless tag.isAppOfArity ``JType.dt 2 do return none
  let some type ← writtenType? world tag | return none
  Ty.of? world (mkConst type)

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
    if let some (_, _, mem) := vectorAt? heap a then
      if let some type ← leanType? world mem.tag then if let some t ← Ty.of? world type then return .vector t
      throwError "it returns a vector with elements of the type `{← typeName world mem.tag}`, which has no Lean type yet"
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
  let some e ← elementsOf? world m.size m.layout m.tag (some t.E) | throwError "a vector of `{t.E}` is not supported yet"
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
  let some (size, layout) := storedAs? storage | throwError "a vector of `{t.E}` is not supported yet"
  let tag ← normalForm world (mkConst ``JType) (mkApp3 (mkConst ``JuliaVector.element) world t.E inst)
  let some elements ← elementsOf? world size layout tag (some t.E) | throwError "a vector of `{t.E}` is not supported yet"
  return { inst, storage, zeroinit, size, layout, elements }

/-- `h`, seen as a proof of `p`, which is the same once evaluated, for functions of `e : type`. -/
def overElement (type : Expr) (k : Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `e type fun e => do mkLambdaFVars #[e] (← k e)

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
    let some name := name | throwError "a vector of tuples is not supported yet"
    let hR ← overElement p.type fun e => do
      withLocalDeclD `h (R.beta #[e]) fun h => do
        let mut h' := h
        let mut same ← mkEqRefl (mkConst (name ++ `mk))
        for i in [0:parts.length] do
          if i + 1 == parts.length then same ← mkCongr same h' else
            same ← mkCongr same (← mkAppM ``And.left #[h'])
            h' ← mkAppM ``And.right #[h']
        mkLambdaFVars #[h] (mkApp2 (mkConst ``id [0]) (← mkEq (mkApp load e) x) same)
    let tag := (p.val.bindingBody!).getArg! 0
    return mkApp2 (mkConst ``id [0]) (← claimed load claim) (mkAppN (mkConst ``encodedStruct) #[t.E, p.type, tag, ← mkListLit claimTy claims, vals, R, load, x, h, hR])
  | .unit => return mkApp2 (mkConst ``id [0]) (← claimed load (← representsE world heap t.E x)) (← unitProof load)
  | t => return simple (`J2L.Import ++ Name.mkSimple s!"encoded_{t.E}")
where
  claimed (load claim : Expr) : MetaM Expr :=
    withLocalDeclD `v (mkConst ``Val) fun v => do
      let all ← overElement p.type fun e => return mkAnd (← mkEq v (p.val.beta #[e])) (← mkEq (mkApp load e) x)
      mkForallFVars #[v] (← mkArrow (mkApp claim v) (mkApp2 (mkConst ``Exists [1]) p.type all))
  unitProof (load : Expr) : MetaM Expr := do
    let claim ← representsE world heap t.E x
    let e := mkConst ``Unit.unit
    let same ← withLocalDeclD `v (mkConst ``Val) fun v => do
      let eq ← mkEq v (p.val.beta #[e])
      withLocalDeclD `h (mkApp claim v) fun h => do mkLambdaFVars #[v, h] (mkApp2 (mkConst ``id [0]) eq h)
    return mkAppN (mkConst ``encodedValue) #[t.E, p.type, p.val, load, x, claim, e, same, mkApp2 (mkConst ``id [0]) (← mkEq (mkApp load e) x) (← mkEqRefl x)]

/-- `JuliaType.represents world heap (t.load e) (p.val e)` -/
partial def loadedProof (world heap : Expr) (t : Ty) (p : Part) (e : Expr) : MetaM Expr := do
  let claim := mkApp (← representsE world heap t.E (t.load e)) (p.val.beta #[e])
  match t, p.fields with
  | .struct _ parts, some fields =>
    let all ← (parts.zip (fields.zip (projections (fields.map (·.type)) e))).mapM fun ((_, t), p, e) => do
      return (mkApp (← representsE world heap t.E (t.load e)) (p.val.beta #[e]), ← loadedProof world heap t p e)
    let (_, h) := all.foldr (init := (mkConst ``True, mkConst ``True.intro)) fun (q, h) (p, h') => (mkAnd q p, mkApp4 (mkConst ``And.intro) q p h h')
    let claims ← mkListLit (← mkArrow (mkConst ``Val) (.sort 0)) (all.map fun (q, _) => q.appFn!)
    let value := p.val.beta #[e]
    return mkApp2 (mkConst ``id [0]) claim (mkApp4 (mkConst ``structOf) (value.getArg! 0) claims (value.getArg! 1) h)
  | .struct .., none | .unit, _ => return mkApp2 (mkConst ``id [0]) claim (← mkEqRefl (p.val.beta #[e]))
  | t, _ => return mkApp3 (mkConst (`J2L.Import ++ Name.mkSimple s!"loaded_{t.E}")) world heap e

mutual

/-- `DataTy.read` for a vector of the size `n` whose memory is known. Its first element is at the address `p`. -/
partial def DataTy.readKnown (world heap : Expr) (facts : Facts) (t : Ty) (a n p : Expr) (mem : MemoryAt) : MetaM (Expr × Expr) := do
  let some ⟨_, count⟩ ← getBitVecValue? n | throwError "it returns a vector of unknown size"
  let some ⟨_, p⟩ ← getBitVecValue? p | throwError "it returns a vector at an unknown place"
  let (some start, some size, some length) := (mem.a.nat? <|> mem.a.rawNatLit?, mem.size.nat? <|> mem.size.rawNatLit?, mem.length.nat? <|> mem.length.rawNatLit?)
    | throwError "it returns a vector at an unknown place"
  let first := (p.toNat - memoryAddress start) / size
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
  | .vector t =>
    let a := v.appArg!
    let some (n, p, mem) := vectorAt? heap a | throwError "it returns something else than a vector"
    if !mem.cells.isAppOf ``Coding.fill && !mem.length.isAppOf ``count then return ← DataTy.readKnown world heap facts t a n p mem
    let (``Coding.fill, #[_, _, c, first, xs]) := mem.cells.getAppFnArgs | throwError "it returns a vector whose elements are not known"
    unless n.isAppOf ``sizeBits do
      throwError "it returns a vector with elements that it never sets, such as `Vector\{Int}(undef, n)`, so they can be anything"
    let e ← vectorElements world t mem
    let (x, hx) ← liftArray t facts xs
    let hx ← if t.loader?.isSome then pure hx else mkEqTrans (← mkAppM ``Array.map_id #[xs]) hx
    let prove (p : Expr) : MetaM Expr := do
      let some h ← arithmetic? facts p (products := false) | throwError "it returns a vector that may not lie inside its memory"
      return h
    let size (xs : Expr) := mkApp2 (mkConst ``Array.size [0]) e.type xs
    let hn ← castEq n (mkApp2 (mkConst ``sizeBits) e.type xs)
      (← mkCongrArg (mkApp (mkConst ``BitVec.ofNat) (mkNatLit 64)) (← prove (← mkEq (← mkAppM ``Array.size #[n.appArg!]) (size xs))))
    let h ← applyTo ``isVector [(`w, world), (`α, t.E), (`E, e.type), (`C, e.coding), (`l, e.layout), (`val, e.val), (`heap, heap), (`x, x), (`xs, xs),
      (`a, a), (`m, mem.a), (`first, first), (`o, mem.o), (`md, mem.md), (`c, c), (`n, n), (`S, e.stores),
      (`load, t.loader?.getD (mkApp (mkConst ``id [1]) t.E)), (`hx, hx), (`hn, hn), (`plain, ← fitCells world mem.size mem.layout c e facts), (`hs, storedProof (mem.md.getArg! 0) mem.size mem.layout),
      (`hin, ← prove (mkNatLE (mkNatAdd first (size xs)) mem.length)), (`hwin, ← prove (mkNatLE (mkNatMul mem.size mem.length) (mkNatLit memoryWindow))),
      (`hr, ← overElement e.type (loadedProof world heap t e.part))]
    return (x, h)
  | .struct name true parts =>
    let some (tag, vs) ← storedObject? heap v.appArg! | throwError "it returns an object with a field that is not set"
    let (xs, claims, h) ← readParts parts vs
    let vals ← mkListLit (mkConst ``Val) vs
    let found ← mkAppM ``GetElem?.getElem? #[heap, v.appArg!]
    return (mkAppN (mkConst (name ++ `mk)) xs.toArray,
      mkAppN (mkConst ``objectOf) #[heap, v.appArg!, tag, claims, vals, ← mkEqRefl found, h])
  | .cases _ alternatives =>
    if let (_, .enumerator _ width _) :: _ := alternatives then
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
  deriving Inhabited

def readableInputs (inputs : Array Input) (e : Expr) : Expr :=
  inputs.foldl (init := e) fun e i =>
    if i.cover.isNone then e else e.replace fun a => if a == i.decoded then some i.param else none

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
the claim for each way to put its vectors on the shared memory, where the bits of its first argument are known. `P` is a claim
about the machine's value and the memory with the objects of this argument. The result proves
`∀ v after, JuliaType.placed x heap v after → P v after`. -/
partial def DataTy.coverPlaced (world : Expr) (inputs earlier : Array Input) (t : DataTy) (k : Given) (heap : Expr)
    (P : Expr → Expr → MetaM Expr) (prove : Array Input → Given → Expr → Expr → MetaM Expr) : MetaM Expr := do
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
    let rec go (earlier : Array Input) (chosen : List Given) (given : List Expr) (heap : Expr) : List (DataTy × Given) → MetaM Expr
      | [] => do
        let (v, after) ← whole tag given heap
        prove earlier (.parts chosen) v after
      | (t, k) :: rest =>
        t.coverPlaced world inputs earlier k heap (fun v after => claim (given ++ [v]) after) fun earlier k v after =>
          go earlier (chosen ++ [k]) (given ++ [v]) after rest
    let ps ← mkListLit (mkConst ``Placing) (places.map before)
    return mkAppN (mkConst lemma_) #[tag, ps, heap, predicate, ← go earlier [] [] heap (parts.zip ks)]
  match t, k with
  | .tuple parts, .parts ks | .struct _ false parts, .parts ks =>
    fields ``allPlacedStruct parts ks fun tag vs after => return (mkApp2 (mkConst ``Val.struct_) tag (← mkListLit val vs), after)
  | .struct _ true parts, .parts ks =>
    fields ``allPlacedObject parts ks fun tag vs heap => do placeObject heap tag (← mkListLit val vs)
  | .cases _ alternatives, .alternative i k =>
    let some (_, t) := alternatives[i]? | throwError "no such constructor"
    t.coverPlaced world inputs earlier k heap P fun earlier k => prove earlier (.alternative i k)
  | .vector t, .number x =>
    let some i := inputs.find? (·.param == x) | throwError "unknown vector {x}"
    let motive ← withLocalDeclD `v val fun v => withLocalDeclD `after memory fun after => do
      mkLambdaFVars #[i.param, v, after] (before (← P v after))
    let (v, after) ← (DataTy.vector t).start world inputs k heap
    let h ← prove (earlier.push i) k v after
    let store ← elementStore world t
    let e := store.elements
    let encoded ← withLocalDeclsDND #[(`heap, mkConst ``Heap), (`x, t.E)] fun xs => do mkLambdaFVars xs (← encodedProof world xs[0]! t e.part xs[1]!)
    let given := [(`w, world), (`α, t.E), (`E, e.type), (`C, e.coding), (`l, e.layout), (`val, e.val), (`z, store.zeroinit), (`S, e.stores),
      (`st, store.storage), (`stored, storedProof store.storage store.size store.layout),
      (`load, t.loader?.getD (mkApp (mkConst ``id [1]) t.E)), (`hl, encoded),
      (`before, heap), (`P, motive), (`h, ← mkLambdaFVars (#[i.raw] ++ i.hidden) h)]
    let theorem_ ← match t, t.loader?, t.storer? with
      | .bool, _, _ => applyTo ``allPlacedVector_same given (last := `h)
      | _, some load, some store => do
        let same ← overElement t.element fun e => do castEq (mkApp store (mkApp load e)) e (← mkEqRefl e)
        applyTo ``allPlacedVector_stored (given ++ [(`store, store), (`hstore, same)]) (last := `h)
      | _, _, _ => applyTo ``allPlacedVector given (last := `h)
    -- The claims about the later arguments mention this one.
    let (v, after) ← (DataTy.vector t).start world inputs .shared heap
    let shared := (← prove earlier .shared v after).replaceFVar i.param ((DataTy.vector t).term .shared)
    let (m, between) ← sharedMemory world t heap
    let found := mkApp4 (mkConst ``emptyMemoryOf) world t.E store.inst heap
    let given := [(`w, world), (`α, t.E), (`before, heap), (`P, motive), (`own, theorem_), (`m, m), (`between, between),
      (`hm, ← mkEqRefl found), (`shared, shared)]
    return mkApp (← applyTo ``allPlacedEither given (last := `shared)) x
  | _, _ =>
    let known := earlier ++ inputs.filter (k.numbers.contains ·.param)
    let (v, _) ← t.start world inputs k heap
    let r ← match t with
      | .enumerator .. => withLocalDeclD `v val fun v' => do mkLambdaFVars #[v'] (← mkEq v' v)
      | _ => pure (before (← representsE world heap t.E (t.term k)))
    return mkApp4 (mkConst ``allPlacedValue) heap r predicate (← DataTy.cover world known earlier.size t k (P · heap) (← prove known k v heap))

/-- Take `x : t` apart into its numbers, with a `match` where `t` has several constructors, and go on with `next`,
which returns a value of the type `R`. -/
partial def DataTy.takeApart (R : Expr) (t : DataTy) (x : Expr) (next : Given → MetaM Expr) : MetaM Expr := do
  let rec fields : List (DataTy × Expr) → List Given → (List Given → MetaM Expr) → MetaM Expr
    | [], done, next => next done.reverse
    | (t, x) :: rest, done, next => t.takeApart R x fun k => fields rest (k :: done) next
  match t with
  | .prim _ | .vector _ | .string | .symbol => next (.number x)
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
  | .prim _ | .vector _ | .string | .symbol => withLocalDeclD name t.E fun x => do mkLambdaFVars #[x] (← prove (.number x))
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
