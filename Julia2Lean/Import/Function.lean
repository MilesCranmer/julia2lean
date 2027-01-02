import Julia2Lean.Import.Values
import Julia2Lean.Import.StringResult
import Julia2Lean.Import.Calls
import Julia2Lean.Import.Safe
import Julia2Lean.Import.Shapes

/-!
# From a run to a function and its theorem

A run (`Execute.lean`) is a tree of undecided comparisons, loops, calls and outcomes. This file
writes the same tree as a readable Lean function `f`, and proves `f.agrees`.
-/

/-- `throw e` and `.error e` are the same. -/
@[simp] theorem JuliaError.throw_eq_error {α : Type} (e : JuliaError) : (throw e : Except JuliaError α) = .error e := rfl

namespace J2L.Import

open Lean Meta

/-- What Julia returns from a method whose arguments have objects. -/
inductive Returned where
  | value
  /-- Always `nothing`. The function leaves it out. -/
  | nothing
  /-- Always the argument number `i` itself. -/
  | argument (i : Nat)
  deriving Inhabited

/-- What the function of such a method returns: what Julia returns, and then the new contents of the arguments `changed`. -/
structure Effect where
  returned : Returned
  changed : List Nat
  deriving Inhabited

/-- What each part of the function's result is: the contents of an argument, or Julia's value. -/
def Effect.parts (e : Effect) : List (Option Nat) := match e.returned with
  | .value => none :: e.changed.map some
  | .nothing => e.changed.map some
  | .argument i => some i :: (e.changed.filter (· != i)).map some

/-- An argument that has objects. -/
structure OwnArgument where
  index : Nat
  ty : DataTy
  /-- What it is before the call. -/
  x : Expr
  /-- Julia's value for it. -/
  v : Expr

/-- What the leaves of the tree hold. -/
structure Results where
  world : Expr
  /-- The type of what the function returns. -/
  ty : DataTy
  /-- Some path throws. -/
  throws : Bool
  /-- If arguments have objects: how to read the function's result, the types of its parts, and these arguments. -/
  effect : Option Effect := none
  parts : List DataTy := []
  arguments : List OwnArgument := []
  /-- A result made in string storage, as text when every branch preserves UTF-8. -/
  stringResult : Option Bool := none

def Results.type (r : Results) : Expr :=
  if r.throws then mkApp2 (mkConst ``Except [0,0]) (mkConst ``JuliaError) r.ty.E else r.ty.E

def Results.inst (r : Results) : MetaM Expr :=
  if r.stringResult == some true then pure (mkApp (mkConst ``returnedString) r.world) else juliaTypeInst r.world r.ty.E

def Results.readValue (r : Results) (ty : DataTy) (heap : Expr) (facts : Facts) (v : Expr) : MetaM (Expr × Expr) :=
  match r.stringResult with
  | some text => readHeapString r.world heap facts v text
  | none => ty.read r.world heap facts v

/-- What the function's result `x` says about Julia's value `returned` and the memory `after` the call: `R → Val → Heap → Prop`. -/
def Results.means (r : Results) (e : Effect) : MetaM Expr :=
  withLocalDeclD `x r.ty.E fun x => withLocalDeclD `returned (mkConst ``Val) fun v => withLocalDeclD `after (mkConst ``Heap) fun heap => do
    let parts := e.parts.zip (projections (r.parts.map (·.E)) x)
    let claim (t : DataTy) (x v : Expr) : MetaM Expr := return mkApp (← representsE r.world heap t.E x) v
    let result ← match e.returned with
      | .value =>
        if r.stringResult == some true then
          pure (mkAppN (mkConst ``JuliaType.represents) #[r.world, mkConst ``String, ← r.inst, heap, parts.head!.2, v])
        else claim r.parts.head! parts.head!.2 v
      | .nothing => mkEq v (mkApp (mkConst ``nothingVal) r.world)
      | .argument i => do
        let some a := r.arguments.find? (·.index == i) | throwError "no such argument"
        mkEq v a.v
    let contents ← r.arguments.mapM fun a => claim a.ty ((parts.lookup (some a.index)).getD a.x) a.v
    let claims := result :: contents
    mkLambdaFVars #[x, v, heap] (claims.dropLast.foldr mkAnd claims.getLast!)

/-- Object references in an argument are fixed even in the fields of an immutable struct. -/
private partial def fixedArgument (E v : Expr) : MetaM Expr :=
  withLocalDeclD `p (mkConst ``Placement) fun p =>
    withLocalDeclD `fixed (mkApp2 (mkConst ``Placement.Fixes) p E) fun hf => do
      let rec go (v : Expr) : MetaM Expr := do
        match v.getAppFnArgs with
        | (``Val.obj, #[a]) =>
          let hm ← mkDecideProof (← mkAppM ``Membership.mem #[E, a])
          mkCongrArg (mkConst ``Val.obj) (mkApp2 hf a hm)
        | (``Val.struct_, #[_, vs]) =>
          let some (_, vs) := vs.listLit? | throwError "unknown fields of an argument"
          let cons := mkApp (mkConst ``List.cons [0]) (mkConst ``Val)
          let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Val)
          let h ← vs.foldrM (init := ← mkEqRefl nil) fun v rest => do mkCongr (← mkCongrArg cons (← go v)) rest
          mkCongrArg v.appFn! h
        | _ => mkEqRefl v
      let moved := mkApp2 (mkConst ``Val.move) (mkApp (mkConst ``Placement.addr) p) v
      mkLambdaFVars #[p, hf] (← castEq moved v (← go v))

/-- Prove preservation of each conjunct of `Results.means`. -/
private partial def preserved (world E means : Expr) : MetaM Expr :=
  withLocalDeclD `x means.bindingDomain! fun x =>
    withLocalDeclD `v (mkConst ``Val) fun v =>
      withLocalDeclD `heap (mkConst ``Heap) fun heap => do
        let rec go (q : Expr) : MetaM Expr := do
          match q.getAppFnArgs with
          | (``And, #[a, b]) => mkAppM ``Preserved.both #[← go a, ← go b]
          | (``Eq, #[_, _, a]) => return mkApp4 (mkConst ``Preserved.same) world E a (← fixedArgument E a)
          | (``JuliaType.represents, #[_, ty, inst, _, x, a]) =>
            let movable ← synthInstance (mkApp3 (mkConst ``Movable) world ty inst)
            let args := #[world, E, ty, inst, movable, x]
            if a == v then return mkAppN (mkConst ``Preserved.result) args
            return mkAppN (mkConst ``Preserved.contents) (args ++ #[a, ← fixedArgument E a])
          | _ => throwError "unknown claim about the result:{indentExpr q}"
        mkLambdaFVars #[x] (← go (means.beta #[x, v, heap]))

/-- `Results.type → End → Prop` -/
def Results.ends (r : Results) : MetaM Expr := do
  if let some e := r.effect then return mkApp3 (mkConst (if r.throws then ``LeavesIn else ``ReturnsIn)) r.ty.E r.world (← r.means e)
  return mkApp3 (mkConst (if r.throws then ``Ends else ``Returns)) r.ty.E r.world (← r.inst)

/-- What a run that returned `v` and left `heap` in memory means for the function, with a proof. The first of the `facts` is
what the run says about its vectors. -/
def Results.readEffect (r : Results) (e : Effect) (facts : Facts) (heap v : Expr) : MetaM (Expr × Expr) := do
  let value ← if e.returned matches .value then some <$> r.readValue r.parts.head! heap facts v else pure none
  let contents ← r.arguments.mapM fun a => return (a.index, ← a.ty.read r.world heap (if e.parts.contains (some a.index) then facts else facts.take 1) a.v)
  let part (i? : Option Nat) : Option Expr := match i? with
    | none => value.map (·.1)
    | some i => (contents.lookup i).map (·.1)
  let some xs := e.parts.mapM part | throwError "a part of the result is missing"
  let first ← match value with | some (_, h) => pure h | none => mkEqRefl v
  let proofs := first :: contents.map (·.2.2)
  let proof ← proofs.dropLast.foldrM (init := proofs.getLast!) fun h rest => mkAppM ``And.intro #[h, rest]
  return (tupleE ((r.parts.map (·.E)).zip xs), proof)

def errorNames : List (Name × String) :=
  [(``JuliaError.ArgumentError, "Core.ArgumentError"), (``JuliaError.AssertionError, "Core.AssertionError"),
   (``JuliaError.BoundsError, "Core.BoundsError"), (``JuliaError.DimensionMismatch, "Base.DimensionMismatch"),
   (``JuliaError.DivideError, "Core.DivideError"), (``JuliaError.DomainError, "Core.DomainError"),
   (``JuliaError.ErrorException, "Core.ErrorException"), (``JuliaError.InexactError, "Core.InexactError"),
   (``JuliaError.KeyError, "Base.KeyError"), (``JuliaError.MethodError, "Core.MethodError"),
   (``JuliaError.OverflowError, "Core.OverflowError"), (``JuliaError.TypeError, "Core.TypeError"),
   (``JuliaError.UndefRefError, "Core.UndefRefError"), (``JuliaError.UndefVarError, "Core.UndefVarError")]

/-- The exception type with the Julia name `name`. -/
def errorE (name : String) : Expr := match errorNames.find? (·.2 == name) with
  | some (c, _) => mkConst c
  | none => mkApp (mkConst ``JuliaError.other) (mkStrLit name)

/-- `throw error`, in the place of a number or Boolean of type `α`. -/
def throwE (α error : Expr) : MetaM Expr :=
  mkAppOptM ``MonadExcept.throw #[some (mkConst ``JuliaError), some (mkApp (mkConst ``Except [0,0]) (mkConst ``JuliaError)), none, some α, some error]

/-- The end `e` of a run as a readable result `z`, with a proof of `ends z e`. -/
def Results.leaf (r : Results) (facts : Facts) (e : Expr) : MetaM (Expr × Expr) := do
  let (``End.mk, #[o, heap, claim]) := e.getAppFnArgs | throwError "a path has no end:{indentExpr e}"
  withLocalDeclD `known claim fun known => do
  let facts := known :: facts
  let done (z h : Expr) : MetaM (Expr × Expr) :=
    return (z, ← mkLambdaFVars #[known] (mkApp2 (mkConst ``id [0]) (mkApp2 (← r.ends) z e) h))
  match o.getAppFnArgs with
  | (``Outcome.returned, #[v]) =>
    let (x, represents) ← match r.effect with
      | none => r.readValue r.ty heap facts v
      | some effect => r.readEffect effect facts heap v
    done (if r.throws then mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``JuliaError) r.ty.E x else x) represents
  | (``Outcome.threw, #[e]) =>
    let some name ← evalString? (mkApp2 (mkConst ``typeNameOf) r.world e) | throwError "it throws a mutable object"
    let error := errorE name
    let z ← throwE r.ty.E error
    let named ← mkEqRefl (← mkAppM ``Option.some #[mkApp (mkConst ``JuliaError.typeName) error])
    let motive ← withLocalDeclD `x (mkConst ``Val) fun x => do
      mkLambdaFVars #[x] (mkAnd (← mkEq o (mkApp (mkConst ``Outcome.threw) x))
        (← mkEq (mkApp2 (mkConst ``typeNameOf) r.world x) (← mkAppM ``Option.some #[mkApp (mkConst ``JuliaError.typeName) error])))
    done z (mkApp4 (mkConst ``Exists.intro [1]) (mkConst ``Val) motive e (← mkAppM ``And.intro #[← mkEqRefl o, named]))
  | _ => throwError "a path ends outside the model:{indentExpr o}"

/-- The readable part of a tuple of machine variables. All variables, including the
unobserved ones, are still quantified over in the proof. -/
structure Visible where
  count : Nat
  live : Array Nat
  tys : Array Ty
  deriving Inhabited

def Visible.select (v : Visible) (xs : Array Expr) : Array Expr := v.live.map (xs[·]!)

def Visible.decode (v : Visible) (xs : Array Expr) : Array Expr :=
  (v.live.zip v.tys).map fun (i, ty) => ty.load xs[i]!

/-- Names and types for the machine variables of the types `types`. An array of numbers says which numbers its bits are. -/
def Visible.declare (v : Visible) (types : List Expr) : Array (Name × Expr) :=
  (v.live.zip v.tys).foldl (init := named "x" types) fun decls (i, ty) => match ty with
    | .array (.int p) => decls.modify i fun (name, type) => (name, withWords p type)
    | _ => decls

/-- The bytes around the elements, the capacity and the starting offset. -/
private def storageOnly (tag : Expr) : Bool := tag.isConstOf ``Cells || tag.isConstOf ``count

/-- What no readable function may depend on: the storage of a vector and the number of NaN choices. -/
private def hiddenTag (tag : Expr) : Bool := storageOnly tag || tag.isConstOf ``ChoiceCount.nans

def visiblePayloads (world : Expr) (tags : Array Expr) : MetaM Visible := do
  let types ← tags.mapM (payloadTy? world)
  let live := (Array.range tags.size).filter fun i => types[i]!.isSome
  return { count := tags.size, live, tys := live.map fun i => types[i]!.get! }

/-- A loop the current position is in. `X` are the machine's variables, `Y` the readable
loop's, and `π : X → Y`. -/
structure Level extends Visible where
  X : Expr
  Y : Expr
  π : Expr
  /-- For a sum of states, how to read each tuple and put it into `Y`. -/
  variants : Array (Visible × Expr) := #[]

/-- A readable value for a run: `v : Z` if every path ends, else `v : Option Z`; and `h`, a
proof that it is the `Same`. -/
structure Tree where
  ends : Bool
  v : Expr
  h : Expr
  deriving Inhabited

def nanReason := "its result may depend on the sign or payload of a NaN, which Julia does not fix; test `isnan` first"

/-- How the ends of a call read. -/
structure CallResults where
  /-- The machine's type for them. -/
  T : Expr
  /-- The readable type, the part of it for calls that return, and `T → Z`. -/
  Z : Expr
  V : Expr
  read : Expr
  /-- For each way in which the call can be over: the types of its payloads, and its exception if it throws. -/
  ways : Array (Visible × Option Expr)
  /-- The result when the caller must not resume, or `none` if this cannot happen. -/
  bad : Expr
  /-- When different physical returns resume in the same way, read only what
  the caller observes, as a function of the visible arguments of each return. -/
  observations : Array Expr := #[]

def CallResults.relation (o : CallResults) : Expr := mkApp4 (mkConst ``AtReturn) o.T o.Z o.read o.bad

def hasUndefined (e : Expr) : Bool := (e.find? (·.isConstOf ``undef)).isSome

/-- A method that calls itself, inside its own description: the machine's function `f`, the readable one, and a proof
that they agree. -/
structure Self where
  f : Expr
  readable : Expr
  h : Expr
  level : Level
  undefined : Bool

/-- A method's body and the proof for all its arguments. Small nonrecursive methods
keep their lambda too, to show the expression in the caller instead of a name. -/
structure Helper where
  body : Expr
  readable : Expr
  h : Expr
  level : Level
  ends : Bool := false
  inline? : Option Expr := none

/-- A struct with a float in one of its fields, as Julia writes its type, and its fields. -/
partial def DataTy.withFloat? (env : Environment) : DataTy → Option (String × List String)
  | t@(.struct name _ parts) =>
    if parts.any (· matches .prim .float64 | .prim .float32) then some (t.julia env, (getStructureFields env name).toList.map (·.toString (escape := false)))
    else parts.findSome? (withFloat? env)
  | .tuple parts => parts.findSome? (withFloat? env)
  | .cases _ alternatives => alternatives.findSome? (·.2.withFloat? env)
  | _ => none

/-- Does `value` compare the bits of two floats that are not known? -/
def comparesBits (value : Expr) : Bool :=
  let isPayload (e : Expr) : Bool := e.isApp && e.appArg!.isFVar && e.appFn!.constName?.any (·.getString! == "ofBitVec")
  (value.find? fun e => e.isAppOfArity ``Eq 3 && isPayload (e.getArg! 1) && isPayload (e.getArg! 2)).isSome

/-- Why `value`, a result in the interpreter's terms, is not a function of the arguments, which have the types `types`. -/
def openReason (env : Environment) (types : Array DataTy) (value : Expr) : String :=
  if (value.find? (·.isConstOf ``readLE)).isSome then
    "it reads memory as another type than the one that was written there, which has no readable form yet"
  else if (value.find? fun e => e matches .proj ``SomeSymbol .. || e.isAppOf ``SomeSymbol.id).isSome then
    "it compares two symbols that it does not know, or uses a symbol in another way. Only a comparison with a fixed symbol, such as `s === :a`, is supported"
  else if (value.find? fun e => e matches .proj ``SomeString .. || e.isAppOf ``SomeString.bytes).isSome then
    "it computes with string bytes in a way that has no readable form"
  else if comparesBits value then
    "it compares two floats bit by bit, and Julia does not fix the bits of a NaN. " ++ match types.findSome? (·.withFloat? env) with
      | some (t, fields) => s!"`==` of `{t}` does that, like `===`, as long as it has no method of its own. Define " ++
          s!"`Base.:(==)(a::{t}, b::{t}) = {" && ".intercalate (fields.map fun f => s!"a.{f} == b.{f}")}`"
      | none => "Use `==` or `isequal` in the place of `===`"
  else "its result depends on the internal representation of an argument"

/-- Why `value` must not depend on a variable with a `hiddenTag`. -/
private def hiddenReason (env : Environment) (value : Expr) (storage : String) : String :=
  if (value.find? (·.isAppOf ``Config.numbered)).isNone then storage
  else if comparesBits value then openReason env #[] value else nanReason

private def memcmpReason := "its result depends on the number that C's `memcmp` returns, of which C fixes only the sign. Compare it with 0"

/-- Only choices of floating-point bits can give a NaN diagnostic. -/
private def checkInputs (choices : Array Expr) (inputs : Array Input) (types : Array DataTy) (value : Expr) : MetaM Unit := do
  if (value.find? (·.isAppOf ``memcmpResult)).isSome then throwError memcmpReason
  let raw := inputs.filter fun i => i.cover.isSome && value.containsFVar i.raw.fvarId!
  let nan := choices.any (value.containsFVar ·.fvarId!) ||
    raw.any fun i => i.cover == some ``allFloat64 || i.cover == some ``allFloat32
  if nan && !comparesBits value then
    trace[julia.run] "unreadable float bits:{indentExpr value}"
    throwError nanReason
  if nan || !raw.isEmpty then
    trace[julia.run] "unreadable argument:{indentExpr value}"
    throwError openReason (← getEnv) types value

def checkTextResult (text value : Expr) : MetaM Unit := do
  if value.containsFVar text.fvarId! then
    textUse.set .read
    throwError "its result depends on text made at run time. Turning values into text is only supported for the message of an error"

structure Ctx where
  results : Results
  base : Name
  found : Array LoopInfo
  calls : Array CallInfo
  /-- `St.separate` -/
  separate : Bool
  inputs : Array Input
  /-- Variables of an outer loop or method that a nested helper can close over:
  their type, readable variable, and machine variable. -/
  captures : Array (Ty × Expr × Expr) := #[]
  choices : Array Expr
  text : Expr
  /-- Whether two different allocations have the same address, if the run asks that. -/
  same : Option Expr := none
  /-- Variables for how a vector lies in memory, which the function must not depend on. -/
  hidden : Array Expr := #[]
  /-- For the description of a call. -/
  over : Option CallResults := none
  selves : List Self := []
  helpers : IO.Ref (Array Helper)
  /-- The name for the function if the method only calls a recursive one with the same arguments: itself. -/
  itself : Option Name := none

/-- Close a helper over the readable values of its arguments, never their bytes. -/
def Ctx.abstractInputs (ctx : Ctx) (e : Expr) : Expr :=
  ctx.captures.foldl (init := readableInputs ctx.inputs e) fun e (ty, y, x) =>
    let decoded := ty.load x
    e.replace fun a => if a == decoded then some y else none

def Ctx.actual (ctx : Ctx) (param : Expr) : Expr := Id.run do
  if let some (ty, _, x) := ctx.captures.find? (·.2.1 == param) then return ty.load x
  return ((ctx.inputs.find? (·.param == param)).map (·.decoded)).getD param

structure Loop where
  /-- The step as a function of all variables, and as an argument for `whileLoop`. -/
  name : Name
  step : Expr
  combinator : Name
  Y : Expr
  /-- The variables one pass earlier, if known. -/
  before : Option Expr

abbrev BuildM := ReaderT Ctx (StateRefT (Array Loop) MetaM)

/-- `Z`, the type of a result in the loops `levels`, innermost first. -/
def resultType (levels : List Level) : BuildM Expr := do
  let ctx ← read
  return levels.foldr (fun l z => mkApp2 (mkConst ``Sum [0,0]) l.Y z) (ctx.over.elim ctx.results.type (·.Z))

/-- The machine's `T`. -/
def headType (levels : List Level) : BuildM Expr := do
  return levels.foldr (fun l t => mkApp2 (mkConst ``Sum [0,0]) l.X t) ((← read).over.elim (mkConst ``Empty) (·.T))

/-- The relation between `Z` and `T ⊕ End`. -/
def relation : List Level → BuildM Expr
  | [] => do
    if let some o := (← read).over then return o.relation
    let r := (← read).results
    return mkApp2 (mkConst ``AtEnd) r.type (← r.ends)
  | l :: ls => do
    return mkAppN (mkConst ``InLoop) #[l.X, l.Y, ← resultType ls, ← headType ls, l.π, ← relation ls]

def addDef (name : Name) (type value : Expr) : MetaM Unit := do
  let decl := .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  addDecl decl
  compileDecl decl

/-- The value of a tuple, component by component. -/
partial def untuple (n : Nat) (e : Expr) : List Expr :=
  if n ≤ 1 then [e] else match e.getAppFnArgs with
    | (``Prod.mk, #[_, _, a, b]) => a :: untuple (n - 1) b
    | _ => [e]

/-- Read components off tuples. -/
def reduceProjections (e : Expr) : CoreM Expr := do
  Core.transform (← Core.betaReduce e) (post := fun e => do
    match e.getAppFnArgs with
    | (``Prod.fst, #[_, _, p]) => return .done (if p.isAppOfArity ``Prod.mk 4 then p.getAppArgs[2]! else e)
    | (``Prod.snd, #[_, _, p]) => return .done (if p.isAppOfArity ``Prod.mk 4 then p.getAppArgs[3]! else e)
    | _ => return .done e)

/-- What follows a call, for each way in which it can be over. The payloads are loose variables. -/
def nexts (next : Expr) : List Expr := (sumBranches next).map (·.getLambdaBody)

partial def componentTypes (n : Nat) (X : Expr) : List Expr :=
  if n == 0 then [] else if n == 1 then [X] else match X.getAppFnArgs with
    | (``Prod, #[a, b]) => a :: componentTypes (n - 1) b
    | _ => [X]

def LoopInfo.shapes (info : LoopInfo) : Array LoopShape :=
  if info.variants.isEmpty then #[info.toLoopShape] else info.variants

/-- Each shape's machine variables and the function for one pass from there. -/
def loopArms (info : LoopInfo) (body : Expr) : Array (List Expr × Expr) :=
  (info.shapes.zip (sumBranches body).toArray).map fun (shape, f) => (componentTypes shape.types.size f.bindingDomain!, f)

/-- What a loop's body looks at, and where the values of loop variables come from: the variables, and an expression for
each on one way to the next pass of their loop. -/
structure Uses where
  looked : Array Expr := #[]
  flows : Array (Array Expr × Array Expr) := #[]

/-- Which of a loop's variables `xs` decide something: a comparison, a result, an outer loop's variables, or another
variable that does, of this loop or of one inside it. Each edge transfers liveness to the variables of its target shape.
An inner loop absent from `found` counts as looking at all that it reads. -/
partial def liveVariables (found : Array LoopInfo) (arms : Array (List Expr × Expr)) : MetaM (Array (Array Nat)) := do
  let (rows, { looked, flows }) ← (visit [] arms none).run {}
  let mut live : FVarIdSet := {}
  for e in looked do live := (collectFVars {} e).fvarSet.foldl (·.insert ·) live
  repeat
    let before := live.size
    for (vars, values) in flows do
      for x in vars, v in values do
        if live.contains x.fvarId! then live := (collectFVars {} v).fvarSet.foldl (·.insert ·) live
    if live.size == before then break
  return rows.map fun xs => (Array.range xs.size).filter fun i => live.contains xs[i]!.fvarId!
where
  look (e : Expr) : StateT Uses MetaM Unit := modify fun u => { u with looked := u.looked.push (e.replace readable?) }
  /-- The result of a run says nothing about where a vector lies in its memory, how long that is and what is around the elements. -/
  readable? (e : Expr) : Option Expr := match e.getAppFnArgs with
    | (``End.mk, #[o, heap, _]) => some (mkApp2 (mkConst ``End.mk) o (heap.replace inHeap?))
    | _ => none
  inHeap? (e : Expr) : Option Expr := match e.getAppFnArgs with
    | (``Coding.fill, #[_, _, _, _, xs]) | (``Packing.fill, #[_, _, _, _, _, xs]) => some xs
    | (``Offset.mk, _) | (``count, _) => some (mkConst ``Nat)
    | _ => none
  visit (loops : List (Array (Array Expr))) (arms : Array (List Expr × Expr)) (start : Option Expr) :
      StateT Uses MetaM (Array (Array Expr)) := do
    let rows ← arms.mapM fun (types, _) => types.toArray.mapM fun _ => mkFVar <$> mkFreshFVarId
    if let some x := start then flow rows x
    for (types, f) in arms, xs in rows do
      go (rows :: loops) (← reduceProjections (f.beta #[tupleE (types.zip xs.toList)]))
    return rows
  /-- `loops` has the variables of the loops around `e`, innermost first. -/
  go (loops : List (Array (Array Expr))) (e : Expr) : StateT Uses MetaM Unit := do
    match e.getAppFnArgs with
    | (``ite, #[_, q, _, a, b]) => look q; go loops a; go loops b
    | (``Option.some, #[_, r]) => match r.getAppFnArgs with
      | (``Sum.inl, #[_, _, v]) => arrive loops v
      | _ => look r
    | (``after, #[_, _, r, next]) => look r; for k in nexts next do go loops k
    | (``loop, #[_, _, inner, x₀]) =>
      let some info := (loopTag? inner).bind (found[·]?) | look e
      discard <| visit loops (loopArms info inner) (some x₀)
    | _ => look e
  flow (rows : Array (Array Expr)) (x : Expr) : StateT Uses MetaM Unit := do
    let (i, x) ← loopPayload rows.size x
    let vars := rows[i]!
    modify fun u => { u with flows := u.flows.push (vars, (untuple vars.size x).toArray) }
  /-- A way to the next pass of one of the loops, or out of all of them. -/
  arrive (loops : List (Array (Array Expr))) (v : Expr) : StateT Uses MetaM Unit := match loops, v.getAppFnArgs with
    | vars :: _, (``Sum.inl, #[_, _, x]) => flow vars x
    | _ :: loops, (``Sum.inr, #[_, _, v]) => arrive loops v
    | _, _ => look v

/-- The variables the readable loop needs, from the machine's `x`. -/
def readTuple (facts : Facts) (l : Visible) (x : Expr) : MetaM (Expr × Expr) := do
  let comps := (untuple l.count x).toArray
  let rec go : List (Expr × Expr × Expr) → MetaM (Expr × Expr)
    | [] => return (mkConst ``Unit.unit, ← mkEqRefl (mkConst ``Unit.unit))
    | [(_, y, h)] => return (y, h)
    | (ty, y, h) :: rest => do
      let (ys, hs) ← go rest
      let pair := mkApp2 (mkConst ``Prod.mk [0,0]) ty (prodTy (rest.map (·.1)))
      return (mkApp2 pair y ys, ← mkCongr (← mkCongrArg pair h) hs)
  go (← (l.live.zip l.tys).toList.mapM fun (i, ty) => return (ty.E, ← readVariable ty facts comps[i]!))

/-- The readable state for the machine's `x`, with a proof of `π x = y`. -/
def Level.readState (l : Level) (facts : Facts) (x : Expr) : MetaM (Expr × Expr) := do
  let (y, h) ← if l.variants.isEmpty then readTuple facts l.toVisible x else do
    let (i, tuple) ← loopPayload l.variants.size x
    let (vars, pack) := l.variants[i]!
    let (y, h) ← readTuple facts vars tuple
    pure (← reduceProjections (pack.beta #[y]), ← mkCongrArg pack h)
  return (y, ← castEq (l.π.beta #[x]) y h)

/-- The readable result of a call that returns in way `i` with the numbers `y`. -/
def CallResults.value (o : CallResults) (i : Nat) (y : Expr) : Expr := Id.run do
  if let some observe := o.observations[i]? then
    return observe.beta (partsOf (o.ways[i]!.1.tys.map Ty.E).toList y).toArray
  let v := injectShape o.V (o.ways.filter (·.2.isNone)).size i y
  return if o.Z != o.V then mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``JuliaError) o.V v else v

/-- An undefined result exits every loop and every caller, including a `catch` block. -/
def undefinedResult (levels : List Level) (e : Expr) : BuildM (Expr × Expr) := do
  let ctx ← read
  let z ← match ctx.over with
    | some o => pure o.bad.appArg!
    | none => throwE ctx.results.ty.E (mkConst ``JuliaError.undefined)
  let h ← match ctx.over with
    | some o => mkEqRefl o.bad
    | none => pure (.lam `known (mkApp (mkConst ``End.claim) e) (mkConst ``True.intro) .default)
  let (z, _) := levels.foldr (init := (z, ctx.over.elim ctx.results.type (·.Z))) fun l (z, ty) =>
    (mkApp3 (mkConst ``Sum.inr [0,0]) l.Y ty z, sumE l.Y ty)
  return (z, h)

/-- A result in the loops `levels`: `z`, with a proof of `relation levels z t`. -/
partial def leaf (facts : Facts) (levels : List Level) (t : Expr) : BuildM (Expr × Expr) := do
  if t.isAppOfArity ``Sum.inr 3 && (t.appArg!.getArg! 0) == mkApp (mkConst ``Outcome.gap) (mkConst ``undef) then
    return ← undefinedResult levels t.appArg!
  match levels with
  | [] =>
    if let some o := (← read).over then return ← returned o t
    let (``Sum.inr, #[_, _, o]) := t.getAppFnArgs | throwError "unexpected result"
    (← read).results.leaf facts o
  | l :: ls =>
    let Z ← resultType ls
    let inner (t' : Expr) : BuildM (Expr × Expr) := do
      let (z, h) ← leaf facts ls t'
      return (mkApp3 (mkConst ``Sum.inr [0,0]) l.Y Z z, h)
    match t.getAppFnArgs with
    | (``Sum.inl, #[_, O, a]) => match a.getAppFnArgs with
      | (``Sum.inl, #[_, _, x]) =>
        let (y, h) ← l.readState facts x
        return (mkApp3 (mkConst ``Sum.inl [0,0]) l.Y Z y, h)
      | (``Sum.inr, #[_, T, t']) => inner (mkApp3 (mkConst ``Sum.inl [0,0]) T O t')
      | _ => throwError "unexpected arrival"
    | (``Sum.inr, #[_, O, o]) => inner (mkApp3 (mkConst ``Sum.inr [0,0]) (← headType ls) O o)
    | _ => throwError "unexpected loop body"
where
  /-- The end `t` of a call: `z`, with a proof of `AtReturn read z t`. -/
  returned (o : CallResults) (t : Expr) : BuildM (Expr × Expr) := do
    let (``Sum.inl, #[_, _, t]) := t.getAppFnArgs | throwError "a call ends the run"
    let some (i, x) := onlyEnd? (mkApp2 (mkConst ``Option.some [0]) o.T (mkApp3 (mkConst ``Sum.inl [0,0]) o.T endTy t))
      | throwError "unexpected end of a call"
    let (vars, error?) := o.ways[i]!
    if let some error := error? then
      let z ← match o.observations[i]? with
        | some z => pure z
        | none => throwE o.V error
      return (z, mkApp2 (mkConst ``id [0]) (← mkEq (o.read.beta #[t]) z) (← mkEqRefl z))
    let (y, h) ← readTuple facts vars x
    let wrap ← withLocalDeclD `y (prodTy (vars.tys.map Ty.E).toList) fun y => do mkLambdaFVars #[y] (o.value i y)
    let z ← reduceProjections (wrap.beta #[y])
    return (z, mkApp2 (mkConst ``id [0]) (← mkEq (o.read.beta #[t]) z) (← mkCongrArg wrap h))

theorem first_ite {X R : Type} {step : X → X ⊕ R} {q : Prop} [Decidable q] {a b : X ⊕ R} {c d : Option R}
    (h₁ : (match a with | .inl x => whileLoop step x | .inr r => some r) = c)
    (h₂ : (match b with | .inl x => whileLoop step x | .inr r => some r) = d) :
    (match (if q then a else b) with | .inl x => whileLoop step x | .inr r => some r) = if q then c else d := by
  by_cases h : q
  · rw [ite_eq_left h, ite_eq_left h, h₁]
  · rw [ite_eq_right h, ite_eq_right h, h₂]

theorem ite_flip {α : Type} {q : Prop} [Decidable ¬q] [Decidable q] (a b : α) :
    (if ¬q then a else b) = if q then b else a := by
  by_cases h : q <;> simp [h]

/-- What follows one pass of `loop body`. -/
def afterPass {X T : Type} (body : X → Option ((X ⊕ T) ⊕ End)) : Option ((X ⊕ T) ⊕ End) → Option (T ⊕ End)
  | none => none
  | some (.inl (.inl x)) => loop body x
  | some (.inl (.inr t)) => some (.inl t)
  | some (.inr o) => some (.inr o)

theorem loop_eq_afterPass {X T : Type} (body : X → Option ((X ⊕ T) ⊕ End)) (x : X) :
    loop body x = afterPass body (body x) := by
  rw [loop]; cases body x with
  | none => rfl
  | some r => rcases r with (_ | _) | _ <;> rfl

theorem afterPass_ite {X T : Type} (body : X → Option ((X ⊕ T) ⊕ End)) (q : Prop) [Decidable q] {a b : Option ((X ⊕ T) ⊕ End)}
    {a' b' : Option (T ⊕ End)} (ha : afterPass body a = a') (hb : afterPass body b = b') :
    afterPass body (if q then a else b) = if q then a' else b' := by subst ha hb; split <;> rfl

theorem afterPass_true {X T : Type} (body : X → Option ((X ⊕ T) ⊕ End)) (q : Prop) [Decidable q] {a b : Option ((X ⊕ T) ⊕ End)}
    {a' : Option (T ⊕ End)} (hq : decide q = true) (ha : afterPass body a = a') : afterPass body (if q then a else b) = a' := by
  rw [ite_eq_left (of_decide_eq_true hq)]; exact ha

theorem afterPass_false {X T : Type} (body : X → Option ((X ⊕ T) ⊕ End)) (q : Prop) [Decidable q] {a b : Option ((X ⊕ T) ⊕ End)}
    {b' : Option (T ⊕ End)} (hq : decide q = false) (hb : afterPass body b = b') : afterPass body (if q then a else b) = b' := by
  rw [ite_eq_right (of_decide_eq_false hq)]; exact hb

/-- The most passes of a loop that the reader sees one by one. -/
def visiblePasses : Nat := 64

mutual

/-- What the loop does from `x` on, if it leaves within `left` passes, with a proof. -/
partial def unrollPass (X T body : Expr) (left : IO.Ref Nat) (x : Expr) : MetaM (Option (Expr × Expr)) := do
  if (← left.get) == 0 then return none
  left.modify (· - 1)
  let some (e, h) ← unrollRest X T body left (← reduceProjections (← applyLoopBody body x)) | return none
  let h₀ := mkApp4 (mkConst ``loop_eq_afterPass) X T body x
  return some (e, ← mkEqTrans h₀ (← castEq (mkApp4 (mkConst ``afterPass) X T body (body.beta #[x])) e h))

/-- `afterPass body e` without the loop, with a proof. -/
partial def unrollRest (X T body : Expr) (left : IO.Ref Nat) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let go := unrollRest X T body left
  let after := mkApp4 (mkConst ``afterPass) X T body e
  match e.getAppFnArgs with
  | (``loop, #[Y, U, inner, y]) =>
    let some (r, hr) ← unrollPass Y U inner.consumeMData left y | return none
    let some (z, hz) ← go r | return none
    return some (z, ← mkEqTrans (← mkCongrArg after.appFn! hr) hz)
  | (``ite, #[_, q, inst, a, b]) =>
    if closed inst then
      let known := (← kw inst).getAppFn
      let value (b : Name) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst b)
      if known.isConstOf ``Decidable.isTrue then
        return (← go a).map fun (a', h) => (a', mkAppN (mkConst ``afterPass_true) #[X, T, body, q, inst, a, b, a', value ``true, h])
      if known.isConstOf ``Decidable.isFalse then
        return (← go b).map fun (b', h) => (b', mkAppN (mkConst ``afterPass_false) #[X, T, body, q, inst, a, b, b', value ``false, h])
    let some (a', ha) ← go a | return none
    let some (b', hb) ← go b | return none
    let ty := mkApp (mkConst ``Option [0]) (sumE T endTy)
    return some (mkAppN (mkConst ``ite [1]) #[ty, q, inst, a', b'], mkAppN (mkConst ``afterPass_ite) #[X, T, body, q, inst, a, b, a', b', ha, hb])
  | (``Option.some, #[_, r]) =>
    let done (r : Expr) : MetaM (Option (Expr × Expr)) := do
      let e' := mkApp2 (mkConst ``Option.some [0]) (sumE T endTy) r
      return some (e', ← castEq after e' (← mkEqRefl e'))
    match r.getAppFnArgs with
    | (``Sum.inr, #[_, _, o]) => done (mkApp3 (mkConst ``Sum.inr [0,0]) T endTy o)
    | (``Sum.inl, #[_, _, v]) => match v.getAppFnArgs with
      | (``Sum.inr, #[_, _, t]) => done (mkApp3 (mkConst ``Sum.inl [0,0]) T endTy t)
      | (``Sum.inl, #[_, _, x]) =>
        let some (e', h) ← unrollPass X T body left x | return none
        return some (e', ← castEq after e' h)
      | _ => return none
    | _ => return none
  | _ => return none

end

/-- If every way through the loop leaves it after a few passes: what they do, with a proof. A counter that starts and ends
at known numbers has no place in the readable function. -/
def unrolled? (X T body x₀ : Expr) : MetaM (Option (Expr × Expr)) := do
  unrollPass X T body.consumeMData (← IO.mkRef visiblePasses) x₀

/-- Is `v` one pass of the loop `l` from the variables `y₀`, and then the rest of the loop?
If so, `v = whileLoop step y₀`, with a proof. -/
partial def isWholeLoop? (l : Loop) (R y₀ v : Expr) : MetaM (Option (Expr × Expr)) := do
  let some s ← unfoldDefinition? (← Core.betaReduce (l.step.beta #[y₀])) | return none
  let some h ← go (← reduceProjections s) v | return none
  return some (mkApp4 (mkConst ``whileLoop) l.Y R l.step y₀, mkAppN (mkConst ``whileLoop_first) #[l.Y, R, l.step, y₀, v, h])
where
  go (s v : Expr) : MetaM (Option Expr) := do
    match s.getAppFnArgs, v.getAppFnArgs with
    | (``ite, #[_, q, inst, a, b]), (``ite, #[_, q', _, c, d]) =>
      unless ← isDefEq q q' do return none
      let some h₁ ← go a c | return none
      let some h₂ ← go b d | return none
      return some (mkAppN (mkConst ``first_ite) #[l.Y, R, l.step, q, inst, a, b, c, d, h₁, h₂])
    | (``ite, _), _ | _, (``ite, _) => return none
    | _, _ =>
      let next ← match s.getAppFnArgs with
        | (``Sum.inl, #[_, _, y]) => pure (mkApp4 (mkConst ``whileLoop) l.Y R l.step y)
        | (``Sum.inr, #[_, _, r]) => pure (mkApp2 (mkConst ``Option.some [0]) R r)
        | _ => return none
      if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) next v then return some (← mkEqRefl v)
      -- A first pass can cancel an addition and subtraction at its initial index.
      unless (next.find? (·.isAppOf ``HSub.hSub)).isSome do return none
      let thms ← ({} : SimpTheorems).addConst ``Int64.add_sub_cancel
      let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
      let (a, _) ← simp next ctx
      let (b, _) ← simp v ctx
      let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) a.expr b.expr | return none
      return some (← mkEqTrans (← a.getProof' next) (← mkEqSymm (← b.getProof' v)))

/-- A helper's loop may acquire a fixed initial state only at its call site.
Try its readable step there, sharing one pass budget between the two arms. -/
private partial def visibleLoop? (X R step x : Expr) (left : IO.Ref Nat) : MetaM (Option (Expr × Expr)) := do
  unless closed x && (← left.get) > 0 do return none
  left.modify (· - 1)
  let some s ← unfoldDefinition? (← Core.betaReduce (step.beta #[x])) | return none
  let some (v, h) ← go (← reduceProjections s) | return none
  let pf := mkAppN (mkConst ``whileLoop_first) #[X, R, step, x, v, h]
  return some (v, ← mkEqSymm pf)
where
  go (e : Expr) : MetaM (Option (Expr × Expr)) := do
    match e.getAppFnArgs with
    | (``Sum.inl, #[_, _, y]) => visibleLoop? X R step y left
    | (``Sum.inr, #[_, _, r]) =>
      let v := mkApp2 (mkConst ``Option.some [0]) R r
      return some (v, ← mkEqRefl v)
    | (``ite, #[_, q, d, a, b]) =>
      if closed d then
        let known := (← kw d).getAppFn
        if known.isConstOf ``Decidable.isTrue then return ← go a
        if known.isConstOf ``Decidable.isFalse then return ← go b
      let some (c, ha) ← go a | return none
      let some (f, hb) ← go b | return none
      let q' ← Core.transform q fun t => do
        let (``Array.getAt, #[_, _, xs, k]) := t.getAppFnArgs | return .continue
        unless closed k do return .continue
        let .lit (.natVal n) ← kw (mkApp (mkConst ``Int64.toNatClampNeg) k) | return .continue
        return (literalElement? xs (← mkNumeral (mkConst ``Int64) n)).elim .continue .done
      let d' ← synthInstance (mkApp (mkConst ``Decidable) q')
      let v := mkApp5 (mkConst ``ite [1]) (mkApp (mkConst ``Option [0]) R) q' d' c f
      return some (v, mkAppN (mkConst ``first_ite) #[X, R, step, q, d, a, b, c, f, ha, hb])
    | _ => return none

/-- A separately executed first pass can match the step only after `Safe` has removed its guards. -/
private partial def foldFirstPass (loops : Array Loop) (args : Array Expr) (value eq : Expr) :
    MetaM (Expr × Expr) := do
  let (_, result) ← go (value.beta args)
  let some h := result.proof? | return (value, eq)
  lambdaTelescope (eq.beta args) fun hs proof => do
    let some (_, _, rhs) := (← inferType proof).eq? | throwError "expected a safety equation"
    let h ← if rhs.isAppOfArity ``Option.map 4 then mkCongrArg rhs.appFn! h else pure h
    return (← mkLambdaFVars args result.expr, ← mkLambdaFVars (args ++ hs) (← mkEqTrans proof h))
where
  go (v : Expr) : MetaM (Option Expr × Simp.Result) := do
    if let (``whileLoop, #[X, R, step, x]) := v.getAppFnArgs then
      if let some (e, h) ← visibleLoop? X R step x (← IO.mkRef visiblePasses) then
        return (none, { expr := e, proof? := some h })
      return (some v, { expr := v })
    let (``ite, #[_, _, _, a, b]) := v.getAppFnArgs | return (none, { expr := v })
    let (left, x) ← go a
    let (right, y) ← go b
    if x.proof?.isSome || y.proof?.isSome then
      let f := v.appFn!.appFn!
      let h ← mkCongr (← mkCongrArg f (← x.getProof' a)) (← y.getProof' b)
      return (none, { expr := mkApp2 f x.expr y.expr, proof? := some h })
    let some w := left <|> right | return (none, { expr := v })
    for l in loops do
      let some init := l.before | continue
      if l.Y != w.getArg! 0 || init.hasAnyFVar (fun f => !args.contains (mkFVar f)) then continue
      let actual := { l with step := w.getArg! 2 }
      if let some (loop, h) ← isWholeLoop? actual (w.getArg! 1) init v then
        return (none, { expr := loop, proof? := some h })
    return (some w, { expr := v })

/-- Names for a loop's variables, different from `taken`: Julia's where they have one. -/
def variableNames (slots : Array (Option Name)) (live : Array Nat) (taken : List Name) : Array Name := Id.run do
  let mut names := #[]
  for i in live do
    let mut n := (slots[i]!).getD (Name.mkSimple s!"x{i+1}")
    while taken.contains n || names.contains n do n := n.appendAfter "'"
    names := names.push n
  return names

def renameBinders (e : Expr) : List Name → Expr
  | [] => e
  | n :: ns => match e with
    | .lam _ d b i => .lam n d (renameBinders b ns) i
    | _ => e

theorem canonical64 (b : BitVec 64) (h : ¬(read64 b).isNaN = true) :
    b = (read64 b).toBits.toBitVec :=
  (read64_bits b (by rw [float_nan_bits]; exact h)).symm

theorem canonical32 (b : BitVec 32) (h : ¬(read32 b).isNaN = true) :
    b = (read32 b).toBits.toBitVec :=
  (read32_bits b (by rw [float_nan_bits32]; exact h)).symm

/-- If substituting NaN makes the branch impossible, its float has a unique
encoding. Leave already decoded occurrences alone so the rewrite cannot repeat. -/
partial def guardedBits? (h e : Expr) : MetaM (Option (Expr × Expr)) := do
  let p ← inferType h
  let (``Eq, #[.const ``Bool _, test, _]) := (p.not?.getD p).getAppFnArgs | return none
  let isRead (x : Expr) := (x.isAppOfArity ``read64 1 || x.isAppOfArity ``read32 1) && !x.hasLooseBVars && x.hasFVar
  let some decoded := test.find? isRead | return none
  if let some r ← under p h decoded then return some r
  -- A finite test can be lowered to `!isnan(x - x)`. Unpack the arithmetic
  -- when the bits inspected in the branch are those of an operand.
  let op := decoded.appArg!
  unless op.isAppOf ``binary64 || op.isAppOf ``binary32 do return none
  let readOp := mkAppN (mkConst (if op.isAppOf ``binary64 then ``read64_binary else ``read32_binary)) op.getAppArgs
  let context ← withLocalDeclD `x (← inferType decoded) fun x =>
    mkLambdaFVars #[x] (p.replace fun a => if a == decoded then some x else none)
  let expanded := context.beta #[(← inferType readOp).appArg!]
  let some operand := expanded.find? isRead | return none
  under expanded (← mkEqMP (← mkCongrArg context readOp) h) operand
where
  under (p h decoded : Expr) : MetaM (Option (Expr × Expr)) := do
    let wide := decoded.isAppOf ``read64
    let b := decoded.appArg!
    let replace (x : Expr) := e.replace fun a =>
      if a == decoded then some a else if a == b then some x else none
    let motive ← withLocalDeclD `b (← inferType b) fun x => mkLambdaFVars #[x] (replace x)
    unless motive.bindingBody!.hasLooseBVars do
      -- Each run of an operation chooses its own NaN, but all of them read as the same float.
      unless b.isAppOf ``binary64 || b.isAppOf ``binary32 do return none
      let encoded := e.replace fun a => if a.isAppOfArity ``read64 1 || a.isAppOfArity ``read32 1 then some (mkConst ``True) else none
      let some b' := encoded.find? fun a => a != b && !a.hasLooseBVars && a.getAppFn == b.getAppFn && a.getAppArgs.size == b.getAppArgs.size &&
        a.getAppArgs.extract 1 == b.getAppArgs.extract 1 | return none
      let read (b : Expr) := mkAppN (mkConst (if wide then ``read64_binary else ``read32_binary)) b.getAppArgs
      let context ← withLocalDeclD `x (← inferType decoded) fun x =>
        mkLambdaFVars #[x] (p.replace fun a => if a == decoded then some x else none)
      let decoded' := mkApp decoded.appFn! b'
      let same ← mkEqTrans (← castEq decoded ((← inferType (read b)).appArg!) (read b)) (← mkEqSymm (read b'))
      return ← under (context.beta #[decoded']) (← mkEqMP (← mkCongrArg context same) h) decoded'
    let nan := mkConst (if wide then ``Float.nan else ``Float32.nan)
    let guard ← withLocalDeclD `x (← inferType decoded) fun x =>
      mkLambdaFVars #[x] (p.replace fun a => if a == decoded then some x else none)
    let testNan ← mkDecide (guard.beta #[nan])
    let no := mkConst ``Bool.false
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) testNan no | return none
    let impossible ← mkAppM ``of_decide_eq_false #[← castEq testNan no (← mkEqRefl no)]
    let nanEq := mkApp (mkConst (if wide then ``float_nan_eq else ``float_nan_eq32)) decoded
    let hn ← withLocalDeclD `hn (← inferType nanEq).appFn!.appArg! fun hn => do
      let eq ← mkAppM ``Iff.mp #[nanEq, hn]
      mkLambdaFVars #[hn] (mkApp impossible (← mkEqMP (← mkCongrArg guard eq) h))
    let hb := mkApp2 (mkConst (if wide then ``canonical64 else ``canonical32)) b hn
    let some (_, _, b') := (← inferType hb).eq? | return none
    return some (motive.beta #[b'], ← mkCongrArg motive hb)

/-- Read each possible return from the machine's sum of payload tuples. -/
partial def CallResults.withReader (o : CallResults) : MetaM CallResults := do
  let rec reads (i : Nat) (T : Expr) : MetaM Expr := do
    let some (vars, error?) := o.ways[i]? | return mkApp (mkConst ``Empty.elim [1]) o.Z
    let (X, T') := (T.getArg! 0, T.getArg! 1)
    let here ← withLocalDeclD `x X fun x => do
      if let some error := error? then
        let z := o.observations[i]?.getD (mkApp3 (mkConst ``Except.error [0,0]) (mkConst ``JuliaError) o.V error)
        return ← mkLambdaFVars #[x] z
      let xs := (projections (componentTypes vars.count X) x).toArray
      mkLambdaFVars #[x] (o.value i (tupleE ((vars.tys.map Ty.E).toList.zip (vars.decode xs).toList)))
    return mkAppN (mkConst ``Sum.elim [0,0,1]) #[X, T', o.Z, here, ← reads (i + 1) T']
  return { o with read := ← reads 0 o.T }

/-- How the ends of the call `info` read, where the machine has the type `T` for them. -/
partial def returnsOf (info : CallInfo) (T r : Expr) : BuildM CallResults := do
  let ctx ← read
  let world := ctx.results.world
  let unknown := hasUndefined r || ctx.selves.any fun s => s.undefined && r.containsFVar s.f.fvarId!
  let ways ← info.rets.mapM fun (types, thrown?) => do
    let error? ← thrown?.mapM fun e => do
      let some name ← evalString? (mkApp2 (mkConst ``typeNameOf) world e) | throwError "it throws a mutable object"
      pure (errorE name)
    let vars ← if error?.isSome then pure { count := types.size, live := #[], tys := #[] } else visiblePayloads world types
    return (vars, error?)
  let returning := (ways.filter (·.2.isNone)).toList.map fun (vars, _) => prodTy (vars.tys.map Ty.E).toList
  let V := match returning.reverse with
    | [] => mkConst ``Empty
    | V :: Vs => Vs.foldl (fun V W => mkApp2 (mkConst ``Sum [0,0]) W V) V
  let Z := if unknown || ways.any (·.2.isSome) then mkApp2 (mkConst ``Except [0,0]) (mkConst ``JuliaError) V else V
  let bad ← if unknown then mkSome Z (← throwE V (mkConst ``JuliaError.undefined)) else mkNone Z
  return ← CallResults.withReader { T, Z, V, ways, bad, read := default }

/-- The definitions `names` in place of their names. -/
def unfolded (names : Array Name) (e : Expr) : MetaM Expr := Core.transform e (pre := fun e => do
  let .const n _ := e.getAppFn | return .continue
  unless names.contains n do return .continue
  return .visit ((← getConstInfo n).value!.beta e.getAppArgs))

/-- The readable variable `y` for the machine's `x`: its bytes, or the machine's own bits for floats. -/
def machineVariable (ty : Ty) (y x : Expr) : Expr := match ty with
  | .bool => y
  | _ => if ty.encoded then x else ty.stored y

/-- The readable variables `ys` for the machine's `xs`. -/
def Visible.store (v : Visible) (ys xs : Array Expr) : Array Expr :=
  (v.live.zip (v.tys.zip ys)).foldl (init := xs) fun vars (i, ty, y) =>
    vars.set! i (machineVariable ty y xs[i]!)

/-- `v` with `ys` in the place of the decoded floats among `xs`. -/
def readFloats (tys : Array Ty) (ys xs : Array Expr) (v : Expr) : Expr :=
  (tys.zip (ys.zip xs)).foldl (init := v) fun v (ty, y, x) =>
    if ty.encoded then v.replace fun a =>
      if a == ty.load x || (a.isAppOfArity ``objectValue 2 && a.appArg! == ty.load x) then some y else none
    else v

/-- A name for the result of a call that is not taken. -/
def resultName : MetaM Name := do
  let taken := (← getLCtx).foldl (init := []) fun ns d => d.userName :: ns
  return ([`v, `w] ++ (List.range 100).map fun i => Name.mkSimple s!"v{i+3}").find? (!taken.contains ·) |>.getD `v

/-- How often the variable that `f` binds occurs in it. -/
def uses (f : Expr) : Nat :=
  let rec go (e : Expr) (i : Nat) : Nat := if !e.hasLooseBVar i then 0 else match e with
    | .bvar _ => 1
    | .app f a => go f i + go a i
    | .lam _ d b _ | .forallE _ d b _ => go d i + go b (i + 1)
    | .letE _ t v b _ => go t i + go v i + go b (i + 1)
    | .mdata _ e | .proj _ _ e => go e i
    | _ => 0
  if f.isLambda then go f.bindingBody! 0 else 0

/-- `throw e`, or `some (throw e)`, where `e` is the variable that `f` binds. -/
def rethrows (f : Expr) : Bool :=
  let b := f.getLambdaBody
  let b := if b.isAppOfArity ``Option.some 2 then b.appArg! else b
  b.isAppOfArity ``MonadExcept.throw 5 && b.appArg! == .bvar 0

/-- Apply just the continuation selected by a known return tag. The last
alternative has no tag of its own. -/
partial def resumeAt (k z : Expr) : Expr :=
  match k.getAppFnArgs, z.getAppFnArgs with
  | (``Sum.elim, #[_, _, _, left, _]), (``Sum.inl, #[_, _, x]) => left.beta #[x]
  | (``Sum.elim, #[_, _, _, _, right]), (``Sum.inr, #[_, _, x]) => resumeAt right x
  | _, _ => k.beta #[z]

/-- A proof that the readable values `x` and `y` are equal in every case that they tell apart. In a case where a vector is
empty, it can be `#[]` in one and have its name in the other. -/
partial def sameValue? (x y : Expr) : MetaM (Option Expr) := do
  if x == y then return some (← mkEqRefl x)
  let mut whole : SimpTheorems := {}
  for n in [``Array.map_empty, ``Array.push_empty, ``Array.empty_append, ``Array.append_empty, ``Array.extract_empty, ``Array.extract_size,
      ``Array.size_push, ``Array.size_map, ``List.size_toArray, ``List.length_cons, ``List.length_nil] do
    whole ← whole.addConst n
  go whole [] x y
where
  go (whole : SimpTheorems) (facts : List (Expr × Expr)) (x y : Expr) : MetaM (Option Expr) := do
    if x == y then return some (← mkEqRefl x)
    if let (``ite, #[α, q, inst, a, b]) := x.getAppFnArgs then
      if let some h ← decided? facts q then
        let some pf ← go whole facts a y | return none
        return some (← mkEqTrans (← mkAppOptM ``if_pos #[some q, some inst, some h, some α, some a, some b]) pf)
      if let some h ← decided? facts (mkNot q) then
        let some pf ← go whole facts b y | return none
        return some (← mkEqTrans (← mkAppOptM ``if_neg #[some q, some inst, some h, some α, some a, some b]) pf)
      if facts.length == 4 then return none
      let side (q a : Expr) : MetaM (Option Expr) := withLocalDeclD `h q fun h => do
        let some pf ← go whole ((q, h) :: facts) a y | return none
        return some (← mkLambdaFVars #[h] pf)
      let some h ← side q a | return none
      let some h' ← side (mkApp (mkConst ``Not) q) b | return none
      return some (mkAppN (mkConst ``ite_eq_either) #[α, q, inst, a, b, y, h, h'])
    if y.isAppOf ``ite then return ← (← go whole facts y x).mapM mkEqSymm
    let mut thms : SimpTheoremsArray := #[whole]
    for (q, h) in facts do if let some isEmpty ← isEmpty? q h then thms ← thms.addTheorem (.fvar h.fvarId!) isEmpty
    let ctx ← Simp.mkContext (simpTheorems := thms) (congrTheorems := ← getSimpCongrTheorems)
    let (a, _) ← simp x ctx
    let (b, _) ← simp y ctx
    if a.expr == b.expr then some <$> do mkEqTrans (← a.getProof' x) (← mkEqSymm (← b.getProof' y)) else return none
  /-- A proof of `q` from `facts`. One of the values can have a bounds check that the other did not need. -/
  decided? (facts : List (Expr × Expr)) (q : Expr) : MetaM (Option Expr) := do
    if let some (_, h) := facts.find? (·.1 == q) then return some h
    if facts.isEmpty then return none
    (← Safe.Rules.get).prove? (facts.map (·.2)).toArray q
  /-- `xs = #[]` if `q` says that the vector `xs` has no elements. -/
  isEmpty? (q h : Expr) : MetaM (Option Expr) := do
    let some (_, lhs, rhs) := q.eq? | return none
    let signed := lhs.isAppOf ``Nat.toInt64
    let size := if signed then lhs.appArg! else lhs
    unless size.isAppOf ``Array.size && (rhs.nat? <|> rhs.rawNatLit?) == some 0 do return none
    unless signed do return ← mkAppM ``Array.eq_empty_of_size_eq_zero #[h]
    let some small ← arithmetic? (← standing) (mkNatLT size (mkNatLit (2 ^ 63))) | return none
    mkAppM ``empty_of_size #[h, small]

/-- Push the continuation of a small call through its tests. At a known return or
exception the corresponding branch alone remains. -/
partial def inlineCases (Z R f ok : Expr) (error : Option Expr) (z : Expr) : MetaM (Expr × Expr) := do
  let z := z.consumeMData
  if let .letE _ _ value body _ := z then return ← inlineCases Z R f ok error (body.instantiate1 value)
  if let (``ite, #[_, q, d, a, b]) := z.getAppFnArgs then
    let (x, hx) ← inlineCases Z R f ok error a
    let (y, hy) ← inlineCases Z R f ok error b
    let split := mkAppN (mkConst ``apply_ite [1,1]) #[Z, R, f, q, d, a, b]
    let h := mkAppN (mkConst ``ite_congr') #[R, q, q, d, d, f.beta #[a], f.beta #[b], x, y, iffRefl q, hx, hy]
    let h ← mkEqTrans split h
    if let some hxy ← sameValue? x y then
      return (y, ← mkEqTrans h (mkAppN (mkConst ``ite_eq_either) #[R, q, d, x, y, y, ← withLocalDeclD `h q fun h => mkLambdaFVars #[h] hxy,
        ← withLocalDeclD `h (mkApp (mkConst ``Not) q) fun h => do mkLambdaFVars #[h] (← mkEqRefl y)]))
    return (mkApp5 z.getAppFn R q d x y, h)
  let value := match error, z.getAppFn.constName? with
    | none, _ => resumeAt ok z
    | some _, some ``Except.ok => resumeAt ok z.appArg!
    | some k, some ``Except.error | some k, some ``MonadExcept.throw => k.beta #[z.appArg!]
    | _, _ => f.beta #[z]
  return (value, ← castEq (f.beta #[z]) value (← mkEqRefl value))

/-- Helpers can keep fixed arguments outside the recursion. A public recursive function
must use the same state as its `mono` theorem so laws can apply `recursion_forever`. -/
def restrictRecursion (args : Array (Name × Expr)) (value body mono Y R : Expr) (keepArgs : Bool) :
    MetaM (Expr × Expr × Option Expr) := do
  let types := args.toList.map (·.2)
  let result := mkApp (mkConst ``Option [0]) R
  withLocalDeclsDND args fun ys => do
    let varying ← if keepArgs then pure (Array.range args.size) else withLocalDeclD `self value.bindingDomain! fun self => do
      let v := value.beta (#[self] ++ ys)
      return (Array.range ys.size).filter fun i =>
        (v.find? fun e => e.getAppFn == self && e.getAppNumArgs == ys.size && e.getArg! i != ys[i]!).isSome
    let initial := tupleE (types.zip ys.toList)
    if varying.size == ys.size then
      let defn := mkApp5 (mkConst ``recursion) Y R body mono initial
      let eq := mkApp5 (mkConst ``recursion_unfold) Y R body mono initial
      return (← mkLambdaFVars ys defn, ← mkLambdaFVars ys eq, none)
    let moving := (varying.map (args[·]!.2)).toList
    let X := prodTy moving
    let enter ← withLocalDeclD `x X fun x => do
      let full := (varying.zip (projections moving x).toArray).foldl (init := ys) fun a (i, x) => a.set! i x
      mkLambdaFVars #[x] (tupleE (types.zip full.toList))
    let project ← withLocalDeclD `y Y fun y => do
      let all := (projections types y).toArray
      mkLambdaFVars #[y] (tupleE (moving.zip (varying.map (all[·]!)).toList))
    let small ← withLocalDeclD body.bindingName! (← mkArrow X result) fun g => withLocalDeclD `x X fun x => do
      let recur ← withLocalDeclD `y Y fun y => mkLambdaFVars #[y] (mkApp g (project.beta #[y]))
      mkLambdaFVars #[g, x] (← reduceProjections (body.beta #[recur, enter.beta #[x]]))
    let hsmall := mkAppN (mkConst ``restricted_mono) #[Y, X, R, body, mono, enter, project]
    let start := tupleE (moving.zip (varying.map (ys[·]!)).toList)
    let defn := mkApp5 (mkConst ``recursion) X R small hsmall start
    let eq := mkApp5 (mkConst ``recursion_unfold) X R small hsmall start
    let step ← withLocalDeclD `f (← mkArrow Y result) fun f => withLocalDeclD `x X fun x => do
      mkLambdaFVars #[f, x] (← mkEqRefl (body.beta #[f, enter.beta #[x]]))
    let same := mkAppN (mkConst ``recursion_restrict) #[Y, X, R, body, mono, small, hsmall, enter, step, start]
    return (← mkLambdaFVars ys defn, ← mkLambdaFVars ys eq, some (← mkLambdaFVars ys same))

mutual

/-- A readable value for the machine's result `e` inside the loops `levels`. -/
partial def tree (facts : Facts) (levels : List Level) (e : Expr) : BuildM Tree := do
  if let h :: _ := facts then
    if let some (e', he) ← guardedBits? h e then return ← transport e' he
  match e.getAppFnArgs with
  | (``ite, #[_, .app (.const ``Not _) q, inst, a, b]) =>
    let h ← mkAppOptM ``ite_flip #[none, some q, some inst, none, some a, some b]
    let some (_, _, e') := (← inferType h).eq? | throwError "not an equation"
    transport e' h
  | (``ite, #[_, q, inst, a, b]) =>
    let Z ← resultType levels
    let rel ← relation levels
    let aboutPlace := (← read).same.any (q.containsFVar ·.fvarId!)
    let hidden := (← read).hidden
    let hides (q : Expr) := hidden.any (q.containsFVar ·.fvarId!)
    -- A comparison of floats names the number of NaN choices before it, but its answer does not depend on that number.
    let hides ← if hides q && (q.find? (·.isAppOf ``Config.numbered)).isSome then pure (hides (← liftCond facts q).1) else pure (hides q)
    if aboutPlace || hides then
      let x ← tree facts levels a
      let y ← tree facts levels b
      let wrapped (t : Tree) (v : Expr) := if t.ends then mkApp2 (mkConst ``Option.some [0]) Z v else v
      -- `t`, a tree for `e`, with the value `v`, by `h : t.v = v`.
      let withValue (e : Expr) (t : Tree) (v h : Expr) : BuildM Tree := do
        let claim ← withLocalDeclD `v (← inferType v) fun z => do
          mkLambdaFVars #[z] (mkAppN (mkConst ``Same) #[Z, ← machineType levels, rel, e, wrapped t z])
        return { t with v, h := ← mkEqMP (← mkCongrArg claim h) t.h }
      let different : BuildM (Tree × Tree) := do
        trace[julia.run] "hidden test {q} gives two results:{indentExpr x.v}{indentExpr y.v}"
        let env ← getEnv
        throwError if aboutPlace then addressChoiceGap else hiddenReason env q
          "its result depends on how much memory Julia keeps for a vector, which differs from vector to vector"
      let (x, y) ← if x.ends != y.ends then different else if x.v == y.v then pure (x, y) else
        if let some h ← sameValue? x.v y.v then pure (← withValue a x y.v h, y) else
        if let some h ← sameValue? y.v x.v then pure (x, ← withValue b y x.v h) else different
      let v := wrapped x x.v
      return { x with h := ← mkAppOptM ``Same.either #[none, none, some rel, some q, some inst, some a, some b, some v, some x.h, some y.h] }
    let (q', hq) ← liftCond facts q
    let side (q e : Expr) : BuildM Tree := withLocalDeclD `h q fun h => do
      let t ← tree (h :: facts) levels e
      return { t with h := ← mkLambdaFVars #[h] t.h }
    let x ← side q a
    let y ← side (mkApp (mkConst ``Not) q) b
    let inst' ← synthInstance (mkApp (mkConst ``Decidable) q')
    let ends := x.ends && y.ends
    let some_ (t : Tree) := if t.ends && !ends then mkApp2 (mkConst ``Option.some [0]) Z t.v else t.v
    let ty := if ends then Z else mkApp (mkConst ``Option [0]) Z
    let v := mkAppN (mkConst ``ite [1]) #[ty, q', inst', some_ x, some_ y]
    let h ← mkAppOptM (if ends then ``Same.ite_some else ``Same.ite)
      #[none, none, some rel, some q, some q', some inst, some inst', some a, some b, some (some_ x), some (some_ y), some hq, some x.h, some y.h]
    if ends then return { ends, v, h }
    for l in ← get do
      if let some y₀ := l.before then
        let lctx ← getLCtx
        if (mkApp l.step y₀).hasAnyFVar fun f => !lctx.contains f then continue
        if let some (w, hw) ← isWholeLoop? l Z y₀ v then
          let motive := mkAppN (mkConst ``Same) #[Z, ← machineType levels, rel, e]
          return { ends, v := w, h := ← mkEqMP (← mkCongrArg motive hw) h }
    return { ends, v, h }
  | (``Option.some, #[_, r]) =>
    let (z, h) ← leaf facts levels r
    return { ends := true, v := z, h := mkAppN (mkConst ``Same.of) #[← resultType levels, ← machineType levels, ← relation levels, z, r, h] }
  | (``after, #[T, U, r, next]) => afterTree facts levels T U r next
  | (``loop, #[X, T, body, x₀]) =>
    let some (e', h) ← unrolled? X T body x₀ | loopTree facts levels X T body x₀
    transport e' h
  | _ => throwError "unexpected result{indentExpr e}"
where
  machineType (levels : List Level) : BuildM Expr := return sumE (← headType levels) endTy
  transport (e' h : Expr) : BuildM Tree := do
    let t ← tree facts levels e'
    let Z ← resultType levels
    let v := if t.ends then mkApp2 (mkConst ``Option.some [0]) Z t.v else t.v
    let claim ← withLocalDeclD `e (← inferType e) fun x => do
      mkLambdaFVars #[x] (mkAppN (mkConst ``Same) #[Z, ← machineType levels, ← relation levels, x, v])
    return { t with h := ← mkEqMPR (← mkCongrArg claim h) t.h }

partial def loopTree (facts : Facts) (levels : List Level) (X T body x₀ : Expr) : BuildM Tree := do
  let some info := (loopTag? body).bind ((← read).found[·]?) | throwError "unknown loop"
  let body := body.consumeMData
  let ctx ← read
  let Z ← resultType levels
  let rel ← relation levels
  let arms := loopArms info body
  let live ← liveVariables (if ctx.separate then ctx.found else #[]) arms
  let shapes := info.shapes
  let views ← (shapes.zip live).mapM fun (shape, live) => do
    let live := live.filter fun i => !hiddenTag shape.types[i]!
    -- Give a value selected by the first pass's comparison its own place before
    -- the counters. The other arm can still have the original accumulator.
    let live ← if info.variants.isEmpty && live.size > 1 then do
      let xs := (untuple shape.types.size x₀).toArray
      let selected ← live.filterM fun i => do
        let some old := shape.init[i]! | return false
        let x := xs[i]!
        if old == x || !x.hasFVar then return false
        facts.anyM fun h => do
          let p ← inferType h
          return (p.find? (· == old)).isSome && (p.find? (· == x)).isSome
      pure (selected ++ live.filter (!selected.contains ·))
    else pure live
    let tys ← live.mapM fun i => do
      let some ty ← payloadTy? ctx.results.world shape.types[i]! | throwError "a loop variable is not a number:{indentExpr shape.types[i]!}"
      return ty
    return { count := shape.types.size, live, tys : Visible }
  let (layout, views) := if info.variants.isEmpty then
      ({ types := (views[0]!.tys.map Ty.E).toList, names := info.names : LoopLayout }, views)
    else
      let (layout, order) := alignShapes ((shapes.zip views).map fun (shape, v) =>
        (v.live.zip v.tys).map fun (i, ty) => (shape.names[i]!, ty.E))
      (layout, (views.zip order).map fun (v, ids) => { v with live := ids.map (v.live[·]!), tys := ids.map (v.tys[·]!) })
  let leanTys := layout.types
  let names := variableNames layout.names (if info.variants.isEmpty then views[0]!.live else Array.range layout.names.size)
  let Y := prodTy leanTys
  let variants ← if info.variants.isEmpty then pure #[] else views.mapIdxM fun i v => return (v, ← layout.pack i)
  let projections' ← arms.mapIdxM fun i (types, f) => withLocalDeclD `x f.bindingDomain! fun x => do
    let v := views[i]!
    let comps := (projections types x).toArray
    let y := tupleE ((v.tys.map Ty.E).toList.zip (v.decode comps).toList)
    let y ← if variants.isEmpty then pure y else reduceProjections (variants[i]!.2.beta #[y])
    mkLambdaFVars #[x] y
  let π := onShapes X Y projections'
  let level : Level := { X, Y, π, toVisible := views[0]!, variants }
  let number := (← get).size
  let name := (← read).base ++ (if number == 0 then `step else Name.mkSimple s!"step{number+1}")
  -- Reserve the number: the body may have loops of its own.
  modify (·.push { name, step := default, combinator := .anonymous, Y, before := none })
  let passes ← (arms.zip shapes).mapIdxM fun i ((types, f), shape) => do
    let v := views[i]!
    let decls := (variableNames shape.names v.live []).zip (v.tys.map Ty.E)
    withLocalDeclsDND decls fun ys => withLocalDeclsDND (v.declare types) fun xs => do
      let vars := v.store ys xs
      let storage := (live[i]!.filter fun j => hiddenTag shape.types[j]!).map (xs[·]!)
      let t ← withReader (fun ctx => { ctx with hidden := ctx.hidden ++ storage }) do
        nested v.tys ys (v.select xs) do
          tree facts (level :: levels) (← reduceProjections (f.beta #[tupleE (types.zip vars.toList)]))
      if storage.any (t.v.containsFVar ·.fvarId!) then
        throwError hiddenReason (← getEnv) t.v "a loop depends on the capacity or the starting position of a vector"
      if xs.any (t.v.containsFVar ·.fvarId!) then
        trace[julia.run] "unreadable loop step:{indentExpr t.v}"
        throwError openReason (← getEnv) #[] t.v
      return { t with v := ← mkLambdaFVars ys t.v, h := ← mkLambdaFVars (ys ++ xs) t.h }
  let ends := passes.all (·.ends)
  let stepTy := sumE Y Z
  let value ← if variants.isEmpty then pure passes[0]!.v else do
    withLocalDeclsDND ((names []).zip leanTys.toArray) fun ys => do
      let R := if ends then stepTy else mkApp (mkConst ``Option [0]) stepTy
      let value ← layout.cases R ys fun i args =>
        let t := passes[i]!
        let v := t.v.beta args
        if t.ends && !ends then mkApp2 (mkConst ``Option.some [0]) stepTy v else v
      mkLambdaFVars ys value
  -- The step takes the values it uses from outside the loop as parameters.
  let value := ctx.abstractInputs value
  checkTextResult ctx.text value
  checkInputs ctx.choices ctx.inputs #[] value
  let lctx ← getLCtx
  let params := ((collectFVars {} value).fvarIds.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index).map mkFVar
  let value := renameBinders value (names (params.toList.map fun p => (lctx.get! p.fvarId!).userName)).toList
  let definition ← mkLambdaFVars params value
  -- Two ways into the same loop give the same step.
  let mut name := name
  let env ← getEnv
  if let some l := (← get).find? fun l => (env.find? l.name).any (·.value! == definition) then
    name := l.name
  else addDef name (← inferType definition) definition
  let actual := params.map ctx.actual
  let step ← withLocalDeclD `x Y fun y => mkLambdaFVars #[y] (mkAppN (mkConst name) (actual ++ (projections leanTys y).toArray))
  let inside ← relation (level :: levels)
  let claim (x : Expr) :=
    let v := step.beta #[π.beta #[x]]
    mkAppN (mkConst ``Same) #[stepTy, sumE (sumE X T) endTy, inside, body.beta #[x],
      if ends then mkApp2 (mkConst ``Option.some [0]) stepTy v else v]
  let proofs ← arms.mapIdxM fun i (types, f) => withLocalDeclD `x f.bindingDomain! fun x => do
    let comps := (projections types x).toArray
    let h := passes[i]!.h.beta (views[i]!.decode comps ++ comps)
    mkLambdaFVars #[x] (mkApp2 (mkConst ``id [0]) (claim (injectShape X views.size i x)) h)
  let hstep ← byShape (← withLocalDeclD `x X fun x => mkLambdaFVars #[x] (claim x)) proofs
  let (y₀, hy) ← level.readState facts x₀
  let combinator := if ends then ``whileLoop else ``whileLoop?
  let before ← do
    let tys := level.tys
    let some init := level.live.mapM fun i => info.init[i]! | pure none
    if init.any fun e => e.hasAnyFVar fun f => !lctx.contains f then pure none else
    let values ← (init.zip tys).mapM fun (e, ty) => match ty with
      | .bool => pure (loadedBool? e)
      | .string => textOf? e
      | .symbol world => symbolOf? world e
      | _ => pure (some e)
    let some init := values.mapM id | pure none
    let ys ← (init.zip tys).mapM fun (e, ty) => return (← readVariable ty facts e).1
    let y := tupleE ((tys.map Ty.E).toList.zip ys.toList)
    if variants.isEmpty then pure (some y) else pure (some (← reduceProjections (variants[0]!.2.beta #[y])))
  modify (·.set! number { name, step, combinator, Y, before := if ends then before else none })
  return { ends := false, v := mkApp4 (mkConst combinator) Y Z step y₀
           h := mkAppN (mkConst (if ends then ``Same.loop else ``Same.loop?)) #[X, Y, Z, T, rel, π, body, step, hstep, x₀, y₀, hy] }
/-- An inner helper can use a vector of the outer function, including its size.
Keep the proof quantified over the raw variables and replace only their decodings. -/
partial def nested (tys : Array Ty) (ys xs : Array Expr) (action : BuildM Tree) : BuildM Tree := do
  let captures := (← read).captures ++ ((tys.zip (ys.zip xs)).filter (·.1.encoded))
  let t ← withReader (fun ctx => { ctx with captures }) action
  let t ← decodedSizes (captures.map (·.1)) (captures.map (·.2.2)) t
  return { t with v := readFloats tys ys xs t.v }

/-- Sizes of vectors and strings in terms of their readable values. -/
partial def decodedSizes (tys : Array Ty) (xs : Array Expr) (t : Tree) : MetaM Tree := do
  let replace (t : Tree) (raw same : Expr) : MetaM Tree := do
    unless (t.v.find? (· == raw)).isSome do return t
    let type ← inferType t.h
    let decoded := (← inferType same).appArg!
    let (F, F') ← withLocalDeclD `n (← inferType raw) fun n => do
      let v := t.v.replace fun a => if a == raw then some n else none
      let claimed := type.appArg!.replace fun a => if a == raw then some n else none
      return (← mkLambdaFVars #[n] v, ← mkLambdaFVars #[n] (mkApp type.appFn! claimed))
    return { t with v := F.beta #[decoded], h := ← mkEqMP (← mkCongrArg F' same) t.h }
  let mut t := t
  for (ty, x) in tys.zip xs do
    match ty with
    | .array e =>
      let some f := e.loader? | continue
      let raw := mkApp2 (mkConst ``Array.size [0]) e.element x
      unless (t.v.find? (· == raw)).isSome do continue
      t ← replace t raw (← mkEqSymm (← mkAppOptM ``Array.size_map #[some e.element, some e.E, some f, some x]))
    | .string =>
      let bs := Expr.proj ``SomeString 0 x
      t ← replace t (mkApp2 (mkConst ``List.length [0]) (mkConst ``UInt8) bs) (mkApp (mkConst ``SomeString.size) x)
      t ← replace t bs (mkApp (mkConst ``SomeString.same) x)
    | _ => pure ()
  -- The sign test may be in a different method from the foreign call.
  unless (t.v.find? (·.isAppOf ``withMagnitude)).isSome do return t
  let mut lemmas : SimpTheorems := {}
  for n in [``magnitude_lt, ``lt_magnitude, ``magnitude_le, ``le_magnitude, ``magnitude_eq,
      ``wideMagnitude_lt, ``lt_wideMagnitude, ``wideMagnitude_le, ``le_wideMagnitude, ``wideMagnitude_eq,
      ``choice_lt, ``lt_choice, ``choice_le, ``le_choice, ``choice_eq] do
    lemmas ← lemmas.addConst n
  let ctx ← Simp.mkContext (simpTheorems := #[lemmas]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp t.v ctx
  let some h := r.proof? | return t
  let type ← inferType t.h
  let h ← if t.ends then mkCongrArg (mkApp (mkConst ``Option.some [0]) (← inferType t.v)) h else pure h
  return { t with v := r.expr, h := ← mkEqMP (← mkCongrArg type.appFn! h) t.h }

/-- A readable version of what a call does, `r`. -/
partial def callTree (facts : Facts) (info : CallInfo) (o : CallResults) (r : Expr) : BuildM Tree := do
  let ctx ← read
  let call (readable h : Expr) (level : Level) (x : Expr) (ends := false) (inline? : Option Expr := none) : BuildM Tree := do
    let (y, hy) ← readTuple facts level.toVisible x
    let types := (level.tys.map Ty.E).toList
    let f' ← withLocalDeclD `y level.Y fun y => do
      let v := mkAppN readable (projections types y).toArray
      mkLambdaFVars #[y] (if ends then mkApp2 (mkConst ``Option.some [0]) o.Z v else v)
    let h := mkAppN (mkConst ``Same.at_) #[level.X, level.Y, o.Z, sumE o.T endTy, o.relation, level.π, r.appFn!, f', h, x, y, ← castEq (level.π.beta #[x]) y hy]
    let args := (partsOf types y).toArray
    let v := match inline? with | some f => f.beta args | none => mkAppN readable args
    return { ends, v, h }
  if let some s := ctx.selves.find? (·.f == r.getAppFn) then return ← call s.readable s.h s.level r.appArg!
  let (X, body, mono, x) ← match r.getAppFnArgs with
    | (``recursion, #[X, _, body, mono, x]) => pure (X, body, some mono, x)
    | (``applied, #[X, _, body, x]) => pure (X, body, none, x)
    | _ => return ← withReader (fun ctx => { ctx with over := some o }) (tree facts [] r)
  let lctx ← getLCtx
  let known := (← ctx.helpers.get).find? fun f => f.body == body && !f.h.hasAnyFVar (!lctx.contains ·)
  let f ← match known with
    | some f => pure f
    | none => methodTree info o X body mono
  call f.readable f.h f.level x f.ends f.inline?

/-- Define a method on its readable arguments. A recursive call uses the same
projection of its arguments as the initial call. -/
partial def methodTree (info : CallInfo) (o : CallResults) (X body : Expr) (mono? : Option Expr) : BuildM Helper := do
  let ctx ← read
  let n := info.types.size
  let types := componentTypes n X
  -- The machine passes the backing memory too. Project it out in the induction hypothesis
  -- and check the step for all its possible values.
  let vars ← visiblePayloads ctx.results.world info.types
  let live := vars.live
  let tys := vars.tys
  let leanTys := (tys.map Ty.E).toList
  let Y := prodTy leanTys
  let π ← withLocalDeclD `x X fun x => do
    let comps := (projections types x).toArray
    mkLambdaFVars #[x] (tupleE (leanTys.zip (vars.decode comps).toList))
  let level : Level := { X, Y, π, toVisible := vars }
  let raw := vars.declare types
  let result := mkApp (mkConst ``Option [0]) o.Z
  let relC := o.relation
  let machine := sumE o.T endTy
  let same (e v : Expr) := mkAppN (mkConst ``Same) #[o.Z, machine, relC, e, v]
  let fresh : BuildM Name := do
    let base := ctx.base ++ Name.mkSimple info.name
    let mut name := base
    let mut i := 1
    let lctx ← getLCtx
    let active := ctx.selves.map fun s => (lctx.get! s.readable.fvarId!).userName
    while (← getEnv).contains name || active.contains (name.componentsRev.headD `f) do
      i := i + 1
      name := base.appendAfter s!"_{i}"
    return name
  let argumentNames := variableNames info.names live []
  let defineBody (selves : List Self) (self : Array Expr) (ys xs : Array Expr) : BuildM Tree := do
    let start := tupleE (types.zip (vars.store ys xs).toList)
    let raw := vars.select xs
    let hidden := ctx.hidden ++ (Array.range n).filterMap fun i => if live.contains i then none else some xs[i]!
    let t ← withReader (fun ctx => { ctx with over := some o, itself := none, hidden, selves }) do
      nested tys ys raw do tree [] [] (← reduceProjections (body.beta (self.push start)))
    let value := t.v
    if xs.any (value.containsFVar ·.fvarId!) then
      throwError "`{info.name}` depends on the representation of an argument:{indentExpr value}"
    return { t with v := value }
  let some mono := mono? | do
    let t ← withLocalDeclsDND (argumentNames.zip leanTys.toArray) fun ys => withLocalDeclsDND raw fun xs => do
      let t ← defineBody ctx.selves #[] ys xs
      return { t with v := ← mkLambdaFVars ys t.v, h := ← mkLambdaFVars (ys ++ xs) t.h }
    let value := ctx.abstractInputs t.v
    let lctx ← getLCtx
    let params := ((collectFVars {} value).fvarIds.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index).map mkFVar
    let actual := params.map ctx.actual
    let definition ← mkLambdaFVars params value
    let name ← fresh
    addDef name (← inferType definition) definition
    let readable := mkAppN (mkConst name) actual
    withLocalDeclsDND (argumentNames.zip leanTys.toArray) fun ys => do
      let rhs := value.beta ys
      let claim ← mkEq (mkAppN (mkConst name) (params ++ ys)) rhs
      addDecl (.thmDecl { name := name ++ `eq, levelParams := [], type := ← mkForallFVars (params ++ ys) claim,
                          value := ← mkLambdaFVars (params ++ ys) (← mkEqRefl rhs) })
    let h ← withLocalDeclD `x X fun x => do
      let comps := (projections types x).toArray
      let args := vars.decode comps
      let v := mkAppN readable args
      let hr := t.h.beta (args ++ comps)
      let rel := same (body.beta #[x]) (if t.ends then mkApp2 (mkConst ``Option.some [0]) o.Z v else v)
      mkLambdaFVars #[x] (mkApp2 (mkConst ``id [0]) rel hr)
    let loop := (value.find? fun e => e.isAppOf ``whileLoop || e.isAppOf ``whileLoop?).isSome
    let inline? := if loop then none else some t.v
    let f : Helper := { body, readable, h, level, ends := t.ends, inline? }
    ctx.helpers.modify (·.push f)
    return f
  let name ← id do
    if let some name := ctx.itself then if !(← getEnv).contains name then return name
    fresh
  let shortName := name.componentsRev.headD `f
  let functionTy ← (leanTys.foldrM mkArrow result : CoreM Expr)
  let (value, proof) ← withLocalDeclD `self (← mkArrow X (mkApp (mkConst ``Option [0]) machine)) fun self =>
    withLocalDeclD shortName functionTy fun self' => do
      let agrees ← withLocalDeclD `x X fun x => do
        mkForallFVars #[x] (same (mkApp self x) (mkAppN self' (projections leanTys (π.beta #[x])).toArray))
      withLocalDeclD `agrees agrees fun h => withLocalDeclsDND (argumentNames.zip leanTys.toArray) fun ys => withLocalDeclsDND raw fun xs => do
        let selfInfo : Self := { f := self, readable := self', h, level, undefined := o.bad.isAppOf ``Option.some }
        let t ← defineBody (selfInfo :: ctx.selves) #[self] ys xs
        let value := if t.ends then mkApp2 (mkConst ``Option.some [0]) o.Z t.v else t.v
        return (← mkLambdaFVars (#[self'] ++ ys) value, ← mkLambdaFVars (#[self, self', h] ++ ys ++ xs) t.h)
  checkInputs ctx.choices ctx.inputs #[] value
  let lctx ← getLCtx
  let params := ((collectFVars {} value).fvarIds.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index).map mkFVar
  let curry (f : Expr) : MetaM Expr := withLocalDeclsDND (argumentNames.zip leanTys.toArray) fun ys => do
    mkLambdaFVars ys (mkApp f (tupleE (leanTys.zip ys.toList)))
  let body' ← withLocalDeclD shortName (← mkArrow Y result) fun f => withLocalDeclD (if live.size == 1 then argumentNames[0]! else `x) Y fun y => do
    mkLambdaFVars #[f, y] (← reduceProjections (value.beta (#[← curry f] ++ (projections leanTys y).toArray)))
  let steps := (← get).map (·.name) ++ (← ctx.helpers.get).filterMap (·.readable.getAppFn.constName?)
  let monoType := (← whnfCore (← inferType (mkApp3 (mkConst ``recursion) Y o.Z body'))).bindingDomain!
  let mono' ← mkFreshExprSyntheticOpaqueMVar (← unfolded steps monoType)
  Monotonicity.solveMono (goal := mono'.mvarId!)
  addDecl (.thmDecl { name := name ++ `mono, levelParams := [], type := ← mkForallFVars params monoType, value := ← mkLambdaFVars params (← instantiateMVars mono') })
  let mono' := mkAppN (mkConst (name ++ `mono)) params
  let (definition, unfoldAt, restricted) ← restrictRecursion (argumentNames.zip leanTys.toArray) value body' mono' Y o.Z (ctx.itself == some name)
  addDef name (← mkForallFVars params functionTy) (← mkLambdaFVars params definition)
  let readable := mkAppN (mkConst name) params
  withLocalDeclsDND (argumentNames.zip leanTys.toArray) fun ys => do
    let claim ← mkEq (mkAppN readable ys) (value.beta (#[readable] ++ ys))
    let proof := unfoldAt.beta ys
    addDecl (.thmDecl { name := name ++ `eq, levelParams := [], type := ← mkForallFVars (params ++ ys) claim, value := ← mkLambdaFVars (params ++ ys) (mkApp2 (mkConst ``id [0]) claim proof) })
  let step ← withLocalDeclD `f (← mkArrow X (mkApp (mkConst ``Option [0]) machine)) fun f => do withLocalDeclD `f' (← mkArrow Y result) fun f' => do
    let agrees ← withLocalDeclD `x X fun x => do mkForallFVars #[x] (same (mkApp f x) (mkApp f' (π.beta #[x])))
    withLocalDeclD `agrees agrees fun h => withLocalDeclD `x X fun x => do
      let comps := (projections types x).toArray
      let pf := proof.beta (#[f, ← curry f', h] ++ vars.decode comps ++ comps)
      mkLambdaFVars #[f, f', h, x] (mkApp2 (mkConst ``id [0]) (same (body.beta #[f, x]) (body'.beta #[f', π.beta #[x]])) pf)
  let h := mkAppN (mkConst ``Same.recursion) #[X, Y, o.T, o.Z, o.read, o.bad, π, body, mono, body', mono', step]
  let h ← if let some eq := restricted then withLocalDeclD `x X fun x => do
      let args := (projections leanTys (π.beta #[x])).toArray
      let run := mkApp5 (mkConst ``recursion) X machine body mono x
      let motive := mkApp4 (mkConst ``Same) o.Z machine relC run
      mkLambdaFVars #[x] (← mkEqMP (← mkCongrArg motive (eq.beta args)) (mkApp h x))
    else pure h
  let f : Helper := { body, readable, h, level }
  ctx.helpers.modify (·.push f)
  return f

/-- The result `after r next`: a call and what follows. -/
partial def afterTree (facts : Facts) (levels : List Level) (T U r next : Expr) : BuildM Tree := do
  let ctx ← read
  let some info := (callTag? next).bind (ctx.calls[·]?) | throwError "unknown call"
  let o ← returnsOf info T r
  let W ← resultType levels
  let rel ← relation levels
  let machine := sumE (← headType levels) endTy
  let same (e v : Expr) := mkAppN (mkConst ``Same) #[W, machine, rel, e, v]
  let resultName ← resultName
  -- What follows each way to be over, as a function of its readable payloads, and a proof for all payloads.
  let rec follow (i : Nat) (T next : Expr) : BuildM (List (Tree × Expr)) := do
    let some (vars, error?) := o.ways[i]? | return []
    let X := T.getArg! 0
    let types := componentTypes vars.count X
    let tys := vars.tys
    let leanTys := tys.map Ty.E
    let names := if tys.size == 1 then #[resultName] else leanTys.mapIdx fun j _ => resultName.appendAfter s!"_{j+1}"
    let here ← withLocalDeclsDND (names.zip leanTys) fun ys => withLocalDeclsDND (named "x" types) fun xs => do
      let start := tupleE (types.zip (vars.store ys xs).toList)
      let raw := vars.select xs
      let hidden := ctx.hidden ++ (Array.range xs.size).filterMap fun i => if vars.live.contains i then none else some xs[i]!
      let t ← withReader (fun ctx => { ctx with hidden }) do
        nested tys ys raw do tree facts levels (← reduceProjections ((next.getArg! 3).beta #[start]))
      let v := t.v
      if xs.any fun x => v.containsFVar x.fvarId! then
        if error?.isSome then throwError "it looks into an exception"
        if hidden.any (v.containsFVar ·.fvarId!) then
          throwError hiddenReason (← getEnv) v s!"`{info.name}` leaves a result that depends on the capacity or the starting position of a vector"
        throwError openReason (← getEnv) #[] v
      return ({ t with v := ← mkLambdaFVars ys v }, ← mkLambdaFVars (ys ++ xs) t.h)
    return here :: (← follow (i + 1) (T.getArg! 1) (next.getArg! 4))
  let ways ← follow 0 T next.consumeMData
  let ends := ways.all (·.1.ends)
  let value (t : Tree) (v : Expr) : Expr := if t.ends && !ends then mkApp2 (mkConst ``Option.some [0]) W v else v
  let wrapped := mkApp (mkConst ``Option [0]) W
  let R := if ends then W else wrapped
  -- After a return.
  let returning := (ways.toArray.zip o.ways).filter (·.2.2.isNone)
  let rec onReturn (i : Nat) (V : Expr) : BuildM Expr := do
    let some ((t, _), (vars, _)) := returning[i]? | return mkApp (mkConst ``Empty.elim [1]) R
    let leanTys := (vars.tys.map Ty.E).toList
    let here (Y : Expr) : BuildM Expr := withLocalDeclD resultName Y fun y => do
      mkLambdaFVars #[y] (value t (t.v.beta (projections leanTys y).toArray))
    if i + 1 == returning.size then return ← here V
    let (A, B) := (V.getArg! 0, V.getArg! 1)
    return mkAppN (mkConst ``Sum.elim [0,0,1]) #[A, B, R, ← here A, ← onReturn (i + 1) B]
  let ok ← onReturn 0 o.V
  -- After an exception: one function of the exception for all of them.
  let throwing := (ways.toArray.zip o.ways).filterMap fun ((t, _), (_, error?)) => error?.map (value t t.v, ·)
  let (throwing, hu) ← if o.bad.isAppOf ``Option.some then withLocalDeclD `e endTy fun e => do
      let (z, h) ← undefinedResult levels e
      let t := mkApp3 (mkConst ``Sum.inr [0,0]) U endTy e
      let hu ← mkLambdaFVars #[e] (mkAppN (mkConst ``Same.of) #[W, machine, rel, z, t, h])
      return (throwing.push (if ends then z else mkApp2 (mkConst ``Option.some [0]) W z, mkConst ``JuliaError.undefined), hu)
    else pure (throwing, mkConst ``True.intro)
  -- The two ways through a capacity check may leave different heaps. Eliminate
  -- the return tag at the call, before comparing the readable branches.
  let combine := returning.size > 1 && r.isAppOf ``applied && info.types.any storageOnly
  let (o, call) ← if combine then do
      let bad ← if o.bad.isAppOf ``Option.some then mkSome R throwing.back!.1 else mkNone R
      let observations ← ways.toArray.mapM fun (t, _) => do
        if ends || !t.ends then return t.v
        lambdaTelescope t.v fun xs v => mkLambdaFVars xs (value t v)
      let observed ← CallResults.withReader { o with Z := R, bad, observations }
      let body ← reduceProjections ((r.getArg! 2).beta #[r.appArg!])
      let call ← withReader (fun ctx => { ctx with over := some observed }) (tree facts [] body)
      pure (observed, call)
    else pure (o, ← callTree facts info o r)
  let error? ← if throwing.isEmpty then pure none else some <$> do
    let general ← throwing.mapM fun (v, error) => withLocalDeclD `e (mkConst ``JuliaError) fun e =>
      mkLambdaFVars #[e] (v.replace fun a => if a == error then some e else none)
    if throwing.all (·.1 == throwing[0]!.1) && throwing.size > 1 then
      pure (.lam `e (mkConst ``JuliaError) throwing[0]!.1 .default)
    else if general.all (· == general[0]!) then pure general[0]! else
      withLocalDeclD `e (mkConst ``JuliaError) fun e => do
        let mut out := throwing.back!.1
        for (v, error) in throwing.pop.reverse do
          if throwing.any fun (v', error') => error' == error && v' != v then throwError "it looks into an exception"
          out := ← iteE R (← mkEq e error) v out
        mkLambdaFVars #[e] out
  -- `z` is the readable result of the call.
  let general (z : Expr) : Expr := match error? with
    | none => ok.beta #[z]
    | some error => mkAppN (mkConst ``callCases) #[mkConst ``JuliaError, o.V, R, ok, error, z]
  let some_ (Z v : Expr) := mkApp2 (mkConst ``Option.some [0]) Z v
  -- A proof about `after r next`, where `next' : Z → Option W` is the readable version of `next`.
  let related (lemma_ : Name) (next' result : Expr) : BuildM Expr := do
    let claimAt (t : Expr) := same (mkApp next t) (next'.beta #[mkApp o.read t])
    let rec go (i : Nat) (T : Expr) (inject : Expr → Expr) : List (Tree × Expr) → BuildM Expr
      | [] => return mkApp (mkConst ``empty_forall) (← withLocalDeclD `t T fun t => mkLambdaFVars #[t] (claimAt (inject t)))
      | (_, h) :: rest => do
        let (X, T') := (T.getArg! 0, T.getArg! 1)
        let (vars, _) := o.ways[i]!
        let here ← withLocalDeclD `x X fun x => do
          let comps := (projections (componentTypes vars.count X) x).toArray
          let pf := h.beta (vars.decode comps ++ comps)
          mkLambdaFVars #[x] (mkApp2 (mkConst ``id [0]) (claimAt (inject (mkApp3 (mkConst ``Sum.inl [0,0]) X T' x))) pf)
        let motive ← withLocalDeclD `t T fun t => mkLambdaFVars #[t] (claimAt (inject t))
        let others ← go (i + 1) T' (fun t => inject (mkApp3 (mkConst ``Sum.inr [0,0]) X T' t)) rest
        return mkAppN (mkConst ``elim_forall) #[X, T', motive, here, others]
    let hk ← go 0 T id ways
    let common := #[T, U] ++ (if lemma_ == ``Same.after_id then #[W] else #[o.Z, W]) ++ #[o.read, o.bad, rel, r, next]
    let z := if lemma_ == ``Same.after && call.ends then some_ o.Z call.v else call.v
    let r' := if lemma_ == ``Same.after_id && call.ends then some_ W call.v else z
    let args := if lemma_ == ``Same.after_id then #[r', call.h, hk] else #[r', next', call.h, hk]
    return mkApp2 (mkConst ``id [0]) (same (mkAppN (mkConst ``after) #[T, U, r, next]) result) (mkAppN (mkConst lemma_) (common ++ args |>.push hu))
  let rethrow := error?.all rethrows
  -- The result of the call can be the result.
  let same_ := levels.isEmpty && W == o.Z && rethrow && returning.toList.zipIdx.all fun (((t, _), _), i) =>
    let n := (o.ways[i]!).1.tys.size
    t.ends && n == 1 && t.v.isLambda && t.v.bindingBody! == o.value i (.bvar 0)
  if combine && !ends then
    -- Each observation already includes the continuation's possible divergence.
    let next' := mkApp (mkConst ``id [1]) wrapped
    if call.ends then return { ends := false, v := call.v, h := ← related ``Same.after_some next' call.v }
    let v ← mkAppM ``Option.bind #[call.v, next']
    return { ends := false, v, h := ← related ``Same.after next' v }
  if combine || same_ then
    let next' := .lam `z o.Z (some_ W (.bvar 0)) .default
    return { ends := call.ends, v := call.v, h := ← related ``Same.after_id next' (if call.ends then some_ W call.v else call.v) }
  let monad := if ends && call.ends then mkApp (mkConst ``Except [0,0]) (mkConst ``JuliaError)
    else mkApp2 (mkConst ``ExceptT [0,0]) (mkConst ``JuliaError) (mkConst ``Option [0])
  let bind (m α β x f : Expr) : MetaM Expr := mkAppOptM ``Bind.bind #[some m, none, some α, some β, some x, some f]
  let optional (ends : Bool) (Z : Expr) (v : Expr) := if ends then some_ Z v else v
  let monadic := error?.isSome && rethrow && levels.isEmpty && W.isAppOf ``Except
  let okOptional ← withLocalDeclD resultName o.V fun v => mkLambdaFVars #[v] (optional ends W (ok.beta #[v]))
  -- `next' z`, for a result `z` of the call.
  let next' ← withLocalDeclD resultName o.Z fun z => do
    let v ← if !monadic then pure (optional ends W (general z)) else
      if ends && call.ends then some_ W <$> bind monad o.V W.appArg! z ok
      else bind monad o.V W.appArg! (some_ o.Z z) okOptional
    mkLambdaFVars #[z] v
  if call.ends then
    let z := call.v
    let apply (z : Expr) : MetaM Expr := do
      if monadic then
        if ends then bind monad o.V W.appArg! z ok else bind monad o.V W.appArg! (some_ o.Z z) okOptional
      else if error?.isNone && uses ok > 1 && z.approxDepth > 2 then pure (.letE resultName o.Z z ok.bindingBody! false)
      else pure (general z)
    let v ← apply z
    let h ← related ``Same.after_some next' (optional ends W v)
    if error?.isSome || returning.size > 1 then
      let f ← withLocalDeclD `z o.Z fun z => do mkLambdaFVars #[z] (← apply z)
      let (v', hv) ← inlineCases o.Z R f ok error? z
      let hv ← if ends then mkCongrArg (mkApp (mkConst ``Option.some [0]) W) hv else pure hv
      let motive := mkAppN (mkConst ``Same) #[W, machine, rel, mkApp4 (mkConst ``after) T U r next]
      return { ends, v := v', h := ← mkEqMP (← mkCongrArg motive hv) h }
    return { ends, v, h }
  let v ← if monadic then bind monad o.V W.appArg! call.v okOptional else
    bind (mkConst ``Option [0]) o.Z W call.v next'
  return { ends := false, v, h := ← related ``Same.after next' v }

end


/-! ## The function -/

theorem PlacedArray.small {w : World} {α : Type} [JuliaType w α] [JuliaVector w α] {x : Array α} {shape : ArrayShape}
    {before after : Heap} {v : Val} (h : PlacedArray w x shape before v after) : x.size < 2 ^ 63 - 1 := by
  have cells {whole : Cells → Prop} {rel : α → Val → Prop} {home : Heap} (h : PlacedCells w whole rel x shape home v after) : x.size < 2 ^ 63 - 1 := by
    obtain ⟨_, size, _, _, first, length, _, _, _, hs, hfit, hbytes, _⟩ := h
    have le := Nat.mul_le_mul_right length (show 1 ≤ size from hs)
    rw [Nat.one_mul] at le
    omega
  unfold PlacedArray at h
  split at h
  · exact cells h
  · obtain ⟨_, _, h⟩ := h
    exact cells h

theorem placed_small {w : World} {α : Type} [JuliaType w α] [JuliaVector w α] {x : Array α} {before after : Heap} {v : Val}
    (h : JuliaType.placed w x before v after) : x.size < 2 ^ 63 - 1 := by
  exact PlacedArray.small h

theorem placed_matrix_small {w : World} {α : Type} [JuliaType w α] [JuliaVector w α] {x : JuliaMatrix α}
    {before after : Heap} {v : Val} (h : JuliaType.placed w x before v after) : x.Fits := by
  exact ⟨h.1, h.2.1, PlacedArray.small h.2.2⟩

/-- The value that a run returns, if its end `e` is a return. -/
def returned? (e : Expr) : Option Expr := match (e.getArg! 0).getAppFnArgs with
  | (``Outcome.returned, #[v]) => some v
  | _ => none

/-- The ends at the leaves of a run's result. -/
partial def outcomes (e : Expr) (found : Array Expr := #[]) : Array Expr :=
  match e.getAppFnArgs with
  | (``ite, #[_, _, _, a, b]) => outcomes b (outcomes a found)
  | (``Option.some, #[_, r]) => match r.getAppFnArgs with
    | (``Sum.inr, #[_, _, o]) => found.push o
    | _ => found
  | (``loop, #[_, _, body, _]) => (nexts body).foldl (init := found) fun found k => outcomes k found
  | (``after, #[_, _, _, next]) => (nexts next).foldl (init := found) fun found k => outcomes k found
  | _ => found

/-- Go on with the ends of the runs' results `es`, where the payloads of loops and calls are local variables. -/
partial def withOutcomes {α : Type} (es : List Expr) (next : Array Expr → MetaM α) (found : Array Expr := #[]) : MetaM α := do
  let e :: rest := es | next found
  if e.isLambda then return ← lambdaTelescope e fun _ e => withOutcomes (e :: rest) next found
  match e.getAppFnArgs with
  | (``ite, #[_, _, _, a, b]) => withOutcomes (a :: b :: rest) next found
  | (``loop, #[_, _, k, _]) | (``after, #[_, _, _, k]) => withOutcomes (sumBranches k ++ rest) next found
  | _ => withOutcomes rest next (outcomes e found)

/-- `x` for a structure that is made of all the fields of `x`. -/
def wholeStructs (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let whole? (e : Expr) : Option Expr := do
    let .const c _ := e.getAppFn | none
    guard ((dataTypes.getState env).contains c.getPrefix && c == c.getPrefix ++ `mk)
    let fields := getStructureFields env c.getPrefix
    guard (fields.size == e.getAppNumArgs)
    let .app _ x ← e.getAppArgs[0]? | none
    guard ((fields.zip e.getAppArgs).all fun (n, a) => a == mkApp (mkConst (c.getPrefix ++ n)) x)
    return x
  Core.transform e (post := fun e => return .done ((whole? e).getD e))

/-- Constants that only make sense inside the interpreter. -/
def isEncoding (n : Name) : Bool :=
  n.getPrefix == ``BitVec || n.getPrefix == ``Val || n.getPrefix == ``JType || n.getString! ∈ ["toBitVec", "ofBitVec"]

/-- `name` and the helpers that its definition uses, also through each other. -/
partial def shownNames (name : Name) : MetaM (Array Name) := go #[] name
where
  go (found : Array Name) (n : Name) : MetaM (Array Name) := do
    if found.contains n then return found
    let some value := ((← getEnv).find? n).bind (·.value?) | return found
    value.getUsedConstants.foldlM (init := found.push n) fun found c => if name.isPrefixOf c then go found c else return found

/-- One way to choose the constructors in the arguments, and what the method does then. -/
structure Case where
  known : List Given
  inputs : Array Input
  /-- The theorem about the run is `base._run`. -/
  base : Name
  /-- The machine's values for the arguments, and the same as a list in Lean. -/
  starts : List Expr
  args : Expr
  /-- The memory before each argument has its objects there, and with all of them. -/
  heaps : List Expr
  out : Expr
  config : Expr
  state : St

instance : Inhabited Case := ⟨{ known := [], inputs := #[], base := .anonymous, starts := [], args := default, heaps := [], out := default, config := default, state := {} }⟩

/-- `e` with the bits of the inputs in the place of their decoded values. -/
def Case.decoded (c : Case) (e : Expr) : Expr := whileBits c.inputs c.inputs.size e

/-- The arguments that have objects, with the values that the run starts with. -/
def Case.arguments (c : Case) (types : Array DataTy) : List OwnArgument :=
  -- Such a run forgets the objects that the result does not have.
  if c.inputs.any (·.inner.isSome) then [] else
  let values := match (c.state.start.getArg! 6).getAppFnArgs with
    | (``Control.call, #[_, args]) => (args.listLit?.map (·.2)).getD []
    | _ => []
  (types.toList.zip (c.known.zip values)).zipIdx.filterMap fun ((ty, k, v), index) =>
    if ty.hasObjects then some { index, ty, x := c.decoded (ty.term k), v } else none

/-- Is the object at the address `a` the same in both heaps? A vector or a memory is the same if it has the same elements,
wherever they are and however its length is written. The memory of a vector is a part of it. -/
def sameObject (old new : Expr) (a : Nat) : Bool :=
  let elements (m : MemoryAt) := match m.cells.getAppFnArgs with
    | (``Coding.fill, #[_, _, _, _, xs]) | (``Packing.fill, #[_, _, _, _, _, xs]) | (``refCells, #[_, _, xs]) => some xs
    | _ => none
  let at_ := mkNatLit a
  match vectorAt? old at_, vectorAt? new at_ with
  | some (n, _, m), some (n', _, m') => match elements m, elements m' with
    | some xs, some xs' => xs == xs'
    | _, _ => n == n' && m.md == m'.md
  | _, _ =>
    if objectAt? old a == objectAt? new a then true else
      (memoryAt? old at_).any fun m =>
        ((elements m).any fun xs => ((memoryAt? new at_).bind elements).any (· == xs)) ||
        -- Only a vector's private allocation is already accounted for by the vector.
        (old.appArg!.listLit?).any fun (_, objects) =>
          (List.range objects.length).any fun i => (vectorAt? old (mkNatLit i)).any fun (_, _, m) => m.a == at_

/-- Which of the arguments the method changes, on some path that returns. The objects of an argument are at the addresses
between the sizes of the memory before and after it. -/
def Case.changed (c : Case) (types : Array DataTy) : MetaM (List Nat) := do
  -- Such a run refuses a change of its argument.
  if c.inputs.any (·.inner.isSome) then return []
  let ends := (outcomes c.out).filter (returned? · |>.isSome)
  let sizes ← c.heaps.toArray.mapM fun h => do
    let some n := (← kw (mkApp2 (mkConst ``Array.size [0]) (mkConst ``HeapObject) h)).rawNatLit? | throwError "the size of the memory is not known"
    return n
  let old := c.state.start.getArg! 2
  return (List.range types.size).filter fun i =>
    (List.range' sizes[i]! (sizes[i+1]! - sizes[i]!)).any fun a => ends.any fun e => !sameObject old (e.getArg! 1) a

/-- What the paths of all `cases` return. -/
def resultsOf (world : Expr) (types : Array DataTy) (cases : Array Case) : MetaM Results := withOutcomes (cases.toList.map (·.out)) fun opened => do
  let ends := cases.map fun c => outcomes c.out
  let returns := opened.filterMap fun e => (returned? e).map fun v => (e, v)
  if returns.isEmpty then
    if let some site := cases.findSome? (·.state.undefined.back?) then
      throwError "no path through it returns a value: {site.reason}{if site.method.isEmpty then "" else s!" in {site.method}"}"
    throwError "every path through it throws an exception"
  let isHeapString (e v : Expr) : MetaM Bool := do
    unless v.isAppOf ``Val.obj do return false
    let some mem := memoryAt? (e.getArg! 1) v.appArg! | return false
    isJuliaType world (mem.o.getArg! 0) ``WellKnown.string
  let heapText ← returns.anyM fun (e, v) => isHeapString e v
  let (value, stringResult) ← if heapText then do
      let text ← returns.allM fun (e, v) => withLocalDeclD `known (e.getArg! 2) fun h =>
        heapStringIsText (e.getArg! 1) v [h]
      let ty : DataTy := if text then .string else .struct ``JuliaString false [.vector (.int (prim 8 false).get!)]
      pure (ty, some text)
    else do
      let ty ← joinTypes world (← returns.mapM fun (e, v) => valueTy world (e.getArg! 1) v)
      pure (ty, none)
  let throws := ends.flatten.any (·.getArg! 0 |>.isAppOf ``Outcome.threw) || cases.any (hasUndefined ·.out)
  unless types.any (·.hasObjects) do return { world, ty := value, throws, stringResult }
  let someCase ← cases.mapM (·.changed types)
  let changed := (List.range types.size).filter fun i => someCase.any (·.contains i)
  let itself (i : Nat) : Bool := (cases.zip ends).all fun (c, ends) =>
    let v? := ((c.arguments types).find? (·.index == i)).map (·.v)
    v?.isSome && ends.all fun e => (returned? e).all fun v => v? == some v
  let returned := match (List.range types.size).find? itself with
    | some i => .argument i
    | none => if !changed.isEmpty && value matches .nothing then .nothing else .value
  let effect : Effect := { returned, changed }
  let parts := effect.parts.map (·.elim value (types[·]!))
  return { world, throws, effect, parts, stringResult, ty := match parts with | [t] => t | _ => .tuple parts }

/-- `withVectorInput` for elements that have objects. These are in `home`, and each element says where. -/
def withInnerInput {α : Type} [Inhabited α] (world : Expr) (name : Name) (t : Ty) (param : Expr) (next : Input → MetaM α) : MetaM α := do
  let s ← innerStore world t
  let e := s.elements
  let nat := mkConst ``Nat
  let coding := mkApp s.family (mkApp (mkConst ``id [1]) nat)
  let sizeOf (type xs : Expr) := mkApp2 (mkConst ``Array.size [0]) type xs
  let heap := mkConst ``Heap
  let before := mkApp (mkConst ``sessionHeap) world
  withLocalDeclsDND #[(`home, heap), (name, (Ty.array t).machine), (`others, mkConst ``Cells), (`first, nat), (`length, nat)] fun vars => do
    let #[home, raw, c, first, length] := vars | throwError "unexpected variables"
    let decoded := (Ty.array t).load raw
    let cells := mkAppN (mkConst ``Coding.fill) #[e.type, coding, c, first, raw]
    let good ← withLocalDeclD `lo nat fun lo => do mkLambdaFVars #[lo] (← innerClaim world lo home t)
    let each ← withLocalDeclD `i nat fun i => withLocalDeclD `h (mkNatLT i (sizeOf e.type raw)) fun h => do
      mkForallFVars #[i, h] ((good.beta #[sizeOf (mkConst ``HeapObject) before]).beta #[mkApp4 (mkConst ``Array.getInternal [0]) e.type raw i h])
    let claims := #[(`beyond, mkApp2 (mkConst ``Beyond) before home),
      (holdsFor, mkNatLE (mkNatAdd first (sizeOf t.E decoded)) length), (holdsFor, mkNatLE (mkNatMul s.size length) (mkNatLit (2 ^ 41))),
      (holdsFor, mkApp3 (mkConst ``Cells.Fit) s.size e.layout c), (`inside, mkApp2 (mkConst ``Cells.Inside) home cells), (`good, each)]
    withLocalDeclsDND claims fun hs => do
      let size := mkApp2 (mkConst ``sizeBits) t.E decoded
      let value := mkAppN (mkConst ``withVector) #[e.type, world, t.E, s.inst, coding, s.storage, s.zeroinit, home, size, raw, c, first, length]
      let inner : InnerStart := { home, beyond := hs[0]!, α := t.E, inst := s.inst, E := e.type, family := s.family, good, storage := s.storage, zeroinit := s.zeroinit,
                                  xs := raw, around := c, first, length, size, inside := hs[4]!, claim := hs[5]! }
      next { param, raw, value, decoded, cover := some ``allPlacedInner, hidden := #[home, c, first, length] ++ hs, inner := some inner }

/-- The elements of the vector `param`, the first of which is number `first` of a memory with `length` elements. `c` has the other
bytes there. The machine gets these as variables, with hypotheses that every vector satisfies. -/
def withVectorInput {α : Type} [Inhabited α] (world : Expr) (name : Name) (t : Ty) (param : Expr) (next : Input → MetaM α) : MetaM α := do
  if t.hasObjects then return ← withInnerInput world name t param next
  let store ← elementStore world t
  let e := store.elements
  let nat := mkConst ``Nat
  let withRaw (k : Expr → Expr → Expr → MetaM α) : MetaM α :=
    if !t.encoded then k param param ((Ty.array t).stored param) else
      withLocalDeclD name (Ty.array t).machine fun raw => k raw ((Ty.array t).load raw) raw
  withRaw fun raw decoded xs => withLocalDeclsDND #[(`others, mkConst ``Cells), (`first, nat), (`length, nat)] fun vars => do
    let #[c, first, length] := vars | throwError "unexpected variables"
    let elements := mkApp2 (mkConst ``Array.size [0]) t.E decoded
    let bytes := mkNatMul store.size length
    let packed := store.storage.isAppOf ``ElementStorage.union
    let claims := #[mkNatLE (mkNatAdd first elements) length, mkNatLE bytes (mkNatLit (2 ^ 41)), mkApp3 (mkConst ``Cells.Fit) store.size store.layout c]
    let claims := if packed then claims else claims.push (mkApp (mkConst ``Cells.Fixed) c)
    withLocalDeclsDND (claims.map (holdsFor, ·)) fun hs => do
      let make := if packed then ``PackedElement.withVector else ``withVector
      let value := mkAppN (mkConst make) #[e.type, world, t.E, store.inst, e.coding, store.storage, store.zeroinit, default,
        mkApp2 (mkConst ``sizeBits) t.E decoded, xs, c, first, length]
      next { param, raw, value, decoded, cover := if t.encoded then some ``allPlacedVector else none, hidden := vars ++ hs }

def withMatrixInput {α : Type} [Inhabited α] (world : Expr) (name : Name) (t : Ty) (param : Expr) (next : Input → MetaM α) : MetaM α := do
  let store ← elementStore world t
  let e := store.elements
  let nat := mkConst ``Nat
  let withRaw (k : Expr → MetaM α) : MetaM α :=
    if t.loader?.isSome then withLocalDeclD name (mkApp (mkConst ``JuliaMatrix) e.type) k else k param
  withRaw fun raw =>
    withLocalDeclsDND #[(`others, mkConst ``Cells), (`first, nat), (`length, nat)] fun vars => do
      let #[c, first, length] := vars | throwError "unexpected variables"
      let rows := mkApp2 (mkConst ``JuliaMatrix.rows) e.type raw
      let cols := mkApp2 (mkConst ``JuliaMatrix.cols) e.type raw
      let xs := mkApp2 (mkConst ``JuliaMatrix.data) e.type raw
      let elements := mkApp2 (mkConst ``Array.size [0]) e.type xs
      let bytes := mkNatMul (mkApp2 (mkConst ``Coding.size) e.type e.coding) length
      let claims := #[mkNatLE (mkNatAdd first elements) length, mkNatLE bytes (mkNatLit (2 ^ 41)), mkApp3 (mkConst ``Cells.Fit) store.size store.layout c,
        mkApp (mkConst ``Cells.Fixed) c, mkNatLT rows (mkNatLit (2 ^ 63)), mkNatLT cols (mkNatLit (2 ^ 63)), ← mkEq elements (mkNatMul rows cols)]
      withLocalDeclsDND (claims.map (holdsFor, ·)) fun hs => do
        let value := mkAppN (mkConst ``withArray) #[e.type, world, t.E, store.inst, e.coding, store.storage, store.zeroinit, default,
          mkApp2 (mkConst ``ArrayShape.matrix) rows cols, xs, c, first, length]
        let decoded := t.loader?.elim raw fun load => mkApp4 (mkConst ``JuliaMatrix.map) e.type t.E load raw
        next { param, raw, value, decoded, cover := t.loader?.map fun _ => ``allPlacedMatrix, hidden := vars ++ hs }

/-- Name the numbers in the arguments `todo`: a Lean type, a choice of constructors, a variable for the whole
argument and its name. -/
partial def withInputs {α : Type} [Inhabited α] (world : Expr) (next : Array Input → List Given → MetaM α) :
    List (DataTy × Given × Expr × Name) → Array Input → List Given → MetaM α
  | [], inputs, known => next inputs known.reverse
  | (t, k, x, name) :: rest, inputs, known => do
    let rec go (numbers : List (Name × DataTy)) (inputs : Array Input) (xs : List Expr) : MetaM α := do
      let (n, leaf) :: more := numbers | withInputs world next rest inputs (k.fill xs.reverse :: known)
      let go (i : Input) : MetaM α := go more (inputs.push i) (i.param :: xs)
      let named (go : Expr → MetaM α) : MetaM α := if t matches .prim _ | .vector _ | .matrix _ | .memory _ then go x else
        withLocalDeclD n (match leaf with | .bits _ p => p.E | _ => leaf.E) go
      named fun param => do
        match leaf with
        | .vector element => withVectorInput world n element param go
        | .matrix element => withMatrixInput world n element param go
        | .memory element => withMemoryInput world n element param go
        | .bits wrapper p =>
          let value := mkApp3 (mkConst ``Val.bits) (← tagE world (mkConst wrapper)) (mkNatLit p.width) (p.toBV param)
          go { param, raw := param, value, decoded := param, cover := none }
        | .string =>
          withLocalDeclD n (mkConst ``SomeString) fun raw => do
            let bytes := Expr.proj ``SomeString 0 raw
            let size := mkApp2 (mkConst ``List.length [0]) (mkConst ``UInt8) bytes
            withLocalDeclD holdsFor (mkNatLT size (mkNatLit (2 ^ 41))) fun h => go {
              param, raw, value := mkApp (mkConst ``Val.str) bytes, hidden := #[h]
              decoded := mkApp (mkConst ``SomeString.text) raw, cover := some ``allStrings }
        | .symbol =>
          withLocalDeclD n (mkApp (mkConst ``SomeSymbol) world) fun raw => go {
            param, raw, value := mkApp (mkConst ``Val.sym) (.proj ``SomeSymbol 0 raw)
            decoded := mkApp (mkConst ``JuliaSymbol.mk) (mkApp2 (mkConst ``SomeSymbol.name) world raw), cover := some ``allSymbols }
        | .prim ty =>
          let value := mkApp4 (mkConst ``JuliaPrim.val) ty.E (← synthInstance (mkApp (mkConst ``JuliaPrim) ty.E)) world param
          unless ty matches .float64 | .float32 do
            return ← go { param, raw := param, value, decoded := param, cover := none }
          let wide := ty matches .float64
          withLocalDeclD n (mkApp (mkConst ``BitVec) (mkNatLit (if wide then 64 else 32))) fun raw => do
            go { param, raw, value := mkApp (← kw value).appFn! raw
                 decoded := mkApp (mkConst (if wide then ``read64 else ``read32)) raw
                 cover := some (if wide then ``allFloat64 else ``allFloat32) }
        | _ => throwError "an argument of the type {leaf.E}"
    go (← t.numberTypes name k) inputs []

/-- The most ways to choose the constructors in the arguments of a method. -/
def mostCases : Nat := 100

private inductive HelperNames where
  | guarded (unchanged : Array String → MetaM (Option Effect × Array String))
  | plain (guards : Array String)

/-- `address = start`, where `start` is the address after the objects of the session. The kernel would count those anew in every
comparison, so use the theorem that lists them. -/
def addressOf (world address start : Expr) : MetaM Expr := do
  let name := world.constName.getPrefix ++ `startHeap
  let some (_, _, r) := ((← getEnv).find? name).bind (·.type.eq?) | return asProof (← mkEq address start) (rflE (mkConst ``Val) address)
  let session := r.appArg!
  let before := mkApp (mkConst ``sessionHeap) world
  let F ← withLocalDeclD `heap (mkConst ``Heap) fun x => mkLambdaFVars #[x] (start.replace fun e => if e == before then some x else none)
  let counted := asProof (← mkEq address (F.beta #[session])) (rflE (mkConst ``Val) address)
  mkEqTrans counted (← mkEqSymm (← mkCongrArg F (mkApp3 (mkConst ``Inner.session_eq) world session (mkConst name))))

/-- Define `name` and prove its agreement for all choices of NaNs and all choices for each `muladd`. Then specialize
that proof to the interpreter's own choices. A function that calls `muladd` keeps the choice as its argument `fused`.
If arguments have objects, the result says how to read what the function returns. -/
def defineWith (name : Name) (params : Array Expr) (world f : Expr) : MetaM (Option Effect × Array String) := do
  let names ← params.mapM fun x => return ((← getLCtx).get! x.fvarId!).userName
  let types ← params.mapM fun x => do
    let type ← inferType x
    let some t ← DataTy.of? type world | throwError "`{type}` does not stand for a Julia type"
    return t
  let free (n other : Name) := if names.contains n then other else n
  let sameTy ← mkArrow (mkConst ``Location) (← mkArrow (mkConst ``Location) (mkConst ``Bool))
  let choices := #[(`choice, mkConst ``NaNChoice), (`negative, mkConst ``Bool),
    (free `fused `muladdFused, ← mkArrow (mkConst ``Nat) (mkConst ``Bool)),
    -- Whether pointers into two allocations are equal: open until the run asks.
    (`same?, mkApp (mkConst ``Option [0]) sameTy), (free `same `sameAddress, sameTy)]
  let textTy ← mkArrow (mkConst ``Nat) (← mkArrow (mkApp (mkConst ``List [0]) (mkConst ``Val)) (mkApp (mkConst ``List [0]) (mkConst ``UInt8)))
  let choices := (choices.push (free `text `messageText, textTy)).push (`sizes, mkConst ``MemcmpSizes)
  let shapes := DataTy.shapes.all types.toList
  if shapes.length > mostCases then
    throwError "its arguments can be of too many kinds: there are {shapes.length} ways to choose a type or a name for each"
  let attempt (withText : Bool) : MetaM (Option Effect × Array String) := withLocalDeclsDND choices fun choices => do
    let text ← if withText then mkSome textTy choices[5]! else mkNone textTy
    let config := mkAppN (mkConst ``withChoices) (#[world] ++ choices.extract 0 4 ++ #[text, choices[6]!])
    let later := (choices[3]!, ← mkSome sameTy choices[4]!)
    let start (base : Name) (inputs : Array Input) (known : List Given) (before : Option Case) : MetaM Case := do
      let (starts, heaps) ← (types.toList.zip known).foldlM (init := ([], [mkApp (mkConst ``sessionHeap) world])) fun (starts, heaps) (t, k) => do
        let (v, heap) ← t.start world inputs k heaps.head!
        return (v :: starts, heap :: heaps)
      let args ← mkListLit (mkConst ``Val) starts.reverse
      let heap := if types.any (·.hasObjects) then some heaps.head! else none
      let inner := inputs.findSome? (·.inner)
      if inner.isSome && (types.filter (·.hasObjects)).size > 1 then
        throwError "an argument whose elements have objects next to another argument with objects is not supported yet"
      let (r, state, config) ← timed "run" <| execute (base ++ `_run) (choices ++ inputs.flatMap fun i => #[i.raw] ++ i.hidden) world config f args (some later) heap (leanType? world)
        (before.elim {} (·.state)) (rawType? world) inner
      return { known, inputs, base, starts := starts.reverse, args, heaps := heaps.reverse, out := r.out, config, state }
    let rec run (shapes : List (List Given)) (cases : Array Case) : MetaM (Option Effect × Array String) := do
      let shape :: rest := shapes | do
        let emit := assemble types names choices sameTy withText cases
        emit (.guarded fun guards => emit (.plain guards))
      let todo := (types.toList.zip shape).zip (params.toList.zip names.toList) |>.map fun ((t, k), x, n) => (t, k, x, n)
      withInputs world (next := fun inputs known => do
        let base := if cases.isEmpty && rest.isEmpty then name else name ++ Name.mkSimple s!"case{cases.size + 1}"
        let c ← start base inputs known cases.back?
        run rest (cases.push c)) todo #[] []
    run shapes #[]
  Safe.Rules.prepare
  let env ← getEnv
  textUse.set .none
  try attempt false catch e =>
    -- Code that turns unknown values into text is long. Mostly the text is the message of an exception, and does not matter.
    unless (← textUse.get) matches .asked do throw e
    setEnv env
    try attempt true catch e =>
      unless (← textUse.get) matches .read do throw e
      setEnv env
      textUse.set .run
      try attempt false catch retry =>
        trace[julia.run] "running Julia's printing code also failed: {retry.toMessageData}"
        throw e
where
 assemble (types : Array DataTy) (names : Array Name) (choices : Array Expr) (sameTy : Expr) (withText : Bool) (cases : Array Case)
    (naming : HelperNames) : MetaM (Option Effect × Array String) := do
  let #[choice, negative, fused, same?, same, text, sizes] := choices | throwError "unexpected choices"
  let undefined := cases.any (hasUndefined ·.out)
  let sites := if !undefined then #[] else
    (cases.flatMap (·.state.undefined)).foldl (init := #[]) fun sites site =>
      let place := if site.method.isEmpty then "" else s!" in {site.method}"
      let message := s!"{site.reason}{place}"
      if sites.contains message then sites else sites.push message
  if undefined && cases.all (fun c => (outcomes c.out).all fun e => e.getArg! 0 |>.isAppOf ``Outcome.gap) then
    throwError "it returns `undefined` on every path, so there is nothing to compare with Julia. {String.intercalate "; " sites.toList}"
  let results ← resultsOf world types cases
  let helpers ← IO.mkRef #[]
  let guarded := name ++ `guarded
  let root := if results.throws && (naming matches .guarded _) then guarded else name
  let nans := #[choice, negative]
  let shares := if cases.any (·.state.needsLater) then #[same] else #[]
  let texts := if withText then #[text] else #[]
  -- What the run did not ask gets the interpreter's answer.
  let given ← if shares.isEmpty then mkNone sameTy else mkSome sameTy same
  let settle (e : Expr) : Expr := (e.replaceFVar same? given).replaceFVar same (shares[0]?.getD (mkConst ``neverSame))
    |>.replaceFVar text (texts[0]?.getD (mkConst ``emptyText))
  let treeOf (c : Case) (itself : Option Name) : MetaM (Tree × Array Loop) := do
    let captures ← c.inputs.filterMapM fun i => do
      if i.cover == some ``allStrings then return some (Ty.string, i.param, i.raw)
      let (``Array.map, #[_, α, _, _]) := i.decoded.getAppFnArgs | return none
      let some ty ← Ty.of? world α | return none
      return some (Ty.array ty, i.param, i.raw)
    let ctx : Ctx := { results := { results with arguments := c.arguments types }, base := c.base.replacePrefix name root, found := c.state.found, calls := c.state.called, separate := c.state.separate, inputs := c.inputs, choices := nans,
                       text, same := shares[0]?, hidden := c.inputs.flatMap (·.hidden), helpers, itself, captures }
    let (t, loops) ← ((tree [] [] c.out).run ctx).run #[]
    let memories ← c.inputs.filterMapM fun i => do
      if let (``JuliaMatrix.map, #[E, α, _, m]) := i.decoded.getAppFnArgs then
        let some ty ← Ty.of? world α | return none
        return some (Ty.array ty, mkApp2 (mkConst ``JuliaMatrix.data) E m)
      let (``JuliaMemory.mk, #[α, xs]) := i.decoded.getAppFnArgs | return none
      unless xs.isAppOf ``Array.map do return none
      let some ty ← Ty.of? world α | return none
      return some (Ty.array ty, i.raw)
    let sized := captures.map (fun (ty, _, x) => (ty, x)) ++ memories
    let loops := loops.map fun l => { l with before := l.before.map ctx.abstractInputs }
    return (← decodedSizes (sized.map (·.1)) (sized.map (·.2)) t, loops)
  let readable (itself : Option Name) : MetaM (Array Tree × Array Loop) := do
    let mut trees := #[]
    let mut loops := #[]
    for c in cases do
      let (t, ls) ← treeOf c itself
      trees := trees.push t
      loops := loops ++ ls
    return (trees, loops)
  -- A method that calls itself is the recursive function, if it hands its arguments on as they are.
  let env ← getEnv
  let plain := types.all (· matches .prim _)
  let isItself (trees : Array Tree) : Bool := plain && trees.all fun t => t.v == mkAppN (mkConst name) ((cases[0]!).inputs.map (·.decoded))
  let (trees, loops) ← timed "readable function" <| readable (if plain && !undefined then some name else none)
  let (trees, loops) ← if !(← getEnv).contains name || isItself trees then pure (trees, loops) else
    setEnv env
    helpers.set #[]
    readable none
  let R := results.type
  let some_ (ty x : Expr) := mkApp2 (mkConst ``Option.some [0]) ty x
  let ends := trees.all (·.ends)
  let type := if ends then R else mkApp (mkConst ``Option [0]) R
  let bodies ← (trees.zip cases).mapM fun (t, c) => do
    let body := readableInputs c.inputs t.v
    checkTextResult text body
    checkInputs nans c.inputs types body
    if body.containsFVar sizes.fvarId! then
      trace[julia.run] "a result that uses a comparison's magnitude:{indentExpr body}"
      throwError memcmpReason
    if body.containsFVar same.fvarId! then throwError addressChoiceGap
    if c.inputs.any fun i => i.hidden.any fun x => body.containsFVar x.fvarId! then
      throwError "its result depends on where Julia keeps a vector in memory, or on how much memory it keeps, which differs from vector to vector"
    return if t.ends && !ends then some_ R body else body
  let fuses := if bodies.any (·.containsFVar fused.fvarId!) then #[fused] else #[]
  -- The case for given constructors, with other numbers in the place of its own.
  let inCase (ks : List Given) (part : Nat → Expr) : MetaM Expr := do
    let path := ks.flatMap (·.path)
    let some i := cases.findIdx? fun c => c.known.flatMap (·.path) == path | throwError "a choice of constructors without a run"
    return (part i).replaceFVars ((cases[i]!).inputs.map (·.param)) (ks.flatMap (·.numbers)).toArray
  let define : MetaM (Name × Option Expr × Bool × Array String) := do
    if isItself trees then return (name, none, false, #[])
    let rec split : List (DataTy × Expr) → List Given → MetaM Expr
      | [], ks => inCase ks.reverse (bodies[·]!)
      | (t, x) :: rest, ks => t.takeApart type x fun k => split rest (k :: ks)
    let body ← wholeStructs (← split (types.zip params).toList [])
    let value ← mkLambdaFVars (fuses ++ params) body
    let ty ← mkForallFVars (fuses ++ params) type
    if root == guarded then
      let (simpler, eq, guards) ← timed "safety" <| Safe.simplifyUnder name value
      if simpler != value then
        let (simpler, eq) ← foldFirstPass loops (fuses ++ params) simpler eq
        addDef guarded ty value
        let newType ← inferType simpler
        addDef name newType simpler
        return (guarded, some eq, !(← isDefEq ty newType), guards)
      addDef name ty value
      return (name, none, false, guards)
    let guards := match naming with | .plain guards => guards | .guarded _ => #[]
    let (simpler, eq, _) ← Safe.simplifyUnder name value (loops := false)
    if simpler == value then
      addDef name ty value
      return (name, none, false, guards)
    addDef guarded ty value
    addDef name ty simpler
    return (guarded, some eq, false, guards)
  let (original, rewrite?, erased, guards) ← timed "definitions" define
  let undefined := undefined && !guards.isEmpty
  let helpers := loops.map (·.name) ++ (← helpers.get).filterMap (·.readable.getAppFn.constName?)
  -- When no guard was removed, keep only the plain names. Reuse the run and the safety verdict.
  if let .guarded unchanged := naming then
    if rewrite?.isNone && helpers.any guarded.isPrefixOf then
      setEnv env
      return ← unchanged guards
  -- The version with guards can compute with raw bits, as long as the function that a reader sees does not.
  for n in ← shownNames name do
    let value := (← getConstInfo n).value!
    if (value.find? fun e => e.isConst && isEncoding e.constName!).isSome then
      trace[julia.run] "a result without a readable form:{indentExpr value}"
      throwError "it works on the single bits of a number in a way that has no readable form yet, such as a shift by an amount that depends on an argument. \
        Write that part with arithmetic or comparisons"
  let E := mkApp2 (mkConst ``Except [0,0]) (mkConst ``JuliaError) results.ty.E
  let ok := mkApp2 (mkConst ``Except.ok [0,0]) (mkConst ``JuliaError) results.ty.E
  let value (xs : List Expr) : Expr := mkAppN (mkConst original) (fuses ++ xs)
  let claimed (v : Expr) : Expr := if results.throws then if ends then some_ R v else v
    else if ends then some_ E (mkApp ok v) else mkAppN (mkConst ``Option.map [0,0]) #[R, E, ok, v]
  let claim (xs : List Expr) : Expr := claimed (value xs)
  let config := mkApp (mkConst ``Config.ordinary) (settle (cases[0]!).config)
  let forgets := cases.any fun c => c.inputs.any (·.inner.isSome)
  let session := mkApp (mkConst ``sessionHeap) world
  -- Integers and Booleans have one encoding. The theorem speaks about every Julia value that stands for another argument.
  let quantified (t : DataTy) : Bool := !(t matches .prim (.int _) | .prim .bool)
  let represents (t : DataTy) (x v : Expr) : MetaM Expr := do
    let .prim p := t | return mkApp (← representsE world emptyHeap t.E x) v
    return mkApp5 (mkConst ``JuliaPrim.represents) p.E (← synthInstance (mkApp (mkConst ``JuliaPrim) p.E)) world x v
  let single (t : DataTy) (x : Expr) : MetaM Expr :=
    return mkApp4 (mkConst ``JuliaPrim.val) t.E (← synthInstance (mkApp (mkConst ``JuliaPrim) t.E)) world x
  -- The claim about the arguments `xs` with the values `vs`, where `heap` is in memory if they have objects.
  -- The meaning of the result can name these values as `held`.
  let conclusion (config : Expr) (xs vs : List Expr) (heap : Expr) (held : List Expr := vs) : MetaM Expr := do
    let args ← mkListLit (mkConst ``Val) vs
    let some effect := results.effect | return mkAppN (mkConst ``AgreesFor) #[results.ty.E, world, ← results.inst, config, f, args, claim xs]
    let arguments := (types.toList.zip (xs.zip held)).zipIdx.filterMap fun ((ty, x, v), index) =>
      if ty.hasObjects && !forgets then some { index, ty, x, v } else none
    return mkAppN (mkConst ``AgreesInFor) #[results.ty.E, world, config, heap, f, args, claim xs, ← { results with arguments }.means effect]
  -- What the theorem supposes about the value `v` of the argument `x`, with `heap` in memory: more variables and a
  -- hypothesis. `next` gets them and the memory with the objects of `x`.
  let supposing {α : Type} (t : DataTy) (x v heap : Expr) (next : Array Expr → Expr → MetaM α) : MetaM α := do
    unless t.needsPlacement do return ← withLocalDeclD `h (← represents t x v) fun h => next #[h] heap
    withLocalDeclD `after (mkConst ``Heap) fun after => do
      withLocalDeclD `h (mkApp3 (← placedE world t.E x) heap v after) fun h => next #[after, h] after
  -- What remains to be shown about the arguments `xs` when the first ones have the values `given`.
  let rec statement (xs : List Expr) : List (DataTy × Expr) → List Expr → Expr → MetaM Expr
    | [], given, heap => conclusion config xs given.reverse heap
    | (t, x) :: rest, given, heap => do
      unless quantified t do return ← statement xs rest ((← single t x) :: given) heap
      withLocalDeclD `v (mkConst ``Val) fun v => supposing t x v heap fun more heap => do
        mkForallFVars (#[v] ++ more) (← statement xs rest (v :: given) heap)
  let resultAt (c : Case) : Expr := let xs := (types.toList.zip c.known).map fun (t, k) => t.term k; if ends then some_ R (value xs) else value xs
  -- The claim about the values that the run `c` starts with. `same` relates the run to the readable result.
  let conclude (c : Case) (same : Expr) : MetaM Expr := do
    let xs := (types.toList.zip c.known).map fun (t, k) => t.term k
    let result := c.decoded (resultAt c)
    let run := mkAppN (mkConst (c.base ++ `_run)) (choices ++ c.inputs.flatMap fun i => #[i.raw] ++ i.hidden)
    let heap := c.heaps.getLast!
    let fixed := toExpr c.state.fixed
    let cfg := mkApp (mkConst ``Config.ordinary) c.config
    let h ← if let some effect := results.effect then do
        let means ← { results with arguments := c.arguments types }.means effect
        let stable ← preserved world fixed means
        let args := #[results.ty.E, world, f, c.args, c.out, cfg, means, heap, fixed, result, stable, run, same]
        pure (mkAppN (mkConst (if results.throws then ``agreesIn else ``agreesIn_ok)) args)
      else do
        let inst ← results.inst
        let movable ← synthInstance (mkApp3 (mkConst ``Movable) world results.ty.E inst)
        let args := #[results.ty.E, world, inst, movable, f, c.args, c.out, fixed, cfg, result, run, same]
        pure (mkAppN (mkConst (if results.throws then ``agrees else ``agrees_ok)) args)
    -- The run has the addresses of the arguments as numbers.
    let arguments := c.arguments types
    let claimed (held : List Expr) : MetaM Expr := return c.decoded (← conclusion config xs c.starts heap held)
    let mut held := arguments.foldl (fun vs a => vs.set a.index a.v) c.starts
    let mut h := mkApp2 (mkConst ``id [0]) (← claimed held) (settle h)
    for a in arguments do
      let start := c.decoded c.starts[a.index]!
      let motive ← withLocalDeclD `v (mkConst ``Val) fun v => do mkLambdaFVars #[v] (← claimed (held.set a.index v))
      held := held.set a.index start
      h := mkApp2 (mkConst ``id [0]) (← claimed held) (← mkEqMP (← mkCongrArg motive (← addressOf world a.v start)) h)
    return h
  let proofs ← (trees.zip cases).mapM fun (t, c) => do
    let proved ← conclude c t.h
    let xs := (types.toList.zip c.known).map fun (t, k) => t.term k
    -- From the values that the arguments before number `i` start with to all values of the others.
    let rec go (earlier : Array Input) (given : List Expr) (heap : Expr) : List (DataTy × Given) → MetaM Expr
      | [] => return proved
      | (t, k) :: todo => do
        let next (earlier : Array Input) (v heap : Expr) := go earlier (v :: given) heap todo
        let rest (v heap : Expr) := statement xs ((types.toList.zip xs).drop (given.length + 1)) (v :: given) heap
        if t.needsPlacement then return ← t.coverPlaced world c.inputs earlier k heap rest next
        let known := earlier ++ c.inputs.filter (k.numbers.contains ·.param)
        let h ← next known (← t.start world c.inputs k heap).1 heap
        if quantified t then t.cover world known earlier.size k (rest · heap) h else return h
    go #[] [] session (types.toList.zip c.known)
  -- For all arguments, then for all their values.
  let rec forAll (done : List Given) (xs : List Expr) : List (DataTy × Name) → MetaM Expr
    | [] => inCase done.reverse (proofs[·]!)
    | (t, n) :: rest => do
      let rec goal : List (DataTy × Name) → List Expr → MetaM Expr
        | [], xs => let xs := xs.reverse; statement xs (types.toList.zip xs) [] session
        | (t, n) :: rest, xs => withLocalDeclD n t.E fun x => do mkForallFVars #[x] (← goal rest (x :: xs))
      t.forAll n (fun x => goal rest (x :: xs)) fun k => forAll (k :: done) (t.term k :: xs) rest
  let all ← timed "all arguments" <| forAll [] [] (types.toList.zip names.toList)
  let general := name ++ `agreesWithNaNs
  -- Each argument is followed by its value.
  let rec order (todo : List (DataTy × Name)) (binders xs values bounds : Array Expr) (given : List Expr) (heap : Expr) : MetaM (Expr × Expr) := do
    let (t, n) :: rest := todo
      | do
        let result ← conclusion config xs.toList given.reverse heap
        let h := mkAppN (mkAppN all xs) values
        let resultOf := mkAppN (mkConst name) (fuses ++ xs)
        let (result, h) ← if let some eq := rewrite? then do
            let eq := mkAppN eq (fuses ++ xs ++ bounds)
            let claimOf ← withLocalDeclD `z (← inferType (value xs.toList)) fun z => mkLambdaFVars #[z] (claimed z)
            let eq ← mkCongrArg claimOf eq
            let new := if !erased then claimed resultOf else if ends then some_ E (mkApp ok resultOf) else
              mkAppN (mkConst ``Option.map [0,0]) #[results.ty.E, E, ok, resultOf]
            let withResult (r : Expr) := mkAppN result.getAppFn (result.getAppArgs.set! 6 r)
            let motive ← withLocalDeclD `r (mkApp (mkConst ``Option [0]) E) fun r => mkLambdaFVars #[r] (withResult r)
            pure (withResult new, ← mkEqMP (← mkCongrArg motive eq) h)
          else pure (result, h)
        -- `AgreesWith` and `AgreesIn` quantify the sizes inside the conclusion.
        let finish (bs : Array Expr) : MetaM (Expr × Expr) := do
          let agree := if results.effect.isSome then ``AgreesIn else ``AgreesWith
          let ordinary := result.replaceFVar sizes (← mkNone (← whnf (mkConst ``MemcmpSizes)).appArg!)
          return (← mkForallFVars bs (mkAppN (mkConst agree) ordinary.getAppArgs), ← mkLambdaFVars (bs.push sizes) h)
        unless undefined do return ← finish binders
        let bad ← throwE results.ty.E (mkConst ``JuliaError.undefined)
        withLocalDeclD `defined (← mkAppM ``Ne #[resultOf, if ends then bad else some_ R bad]) fun d => finish (binders.push d)
    withLocalDeclD n t.E fun x => do
      unless quantified t do return ← order rest (binders.push x) (xs.push x) values bounds ((← single t x) :: given) heap
      withLocalDeclD `v (mkConst ``Val) fun v => supposing t x v heap fun more heap => do
        let bounds ← if rewrite?.isSome && t.E.isAppOf ``Array then do
            let inst := (← inferType more[1]!).getArg! 2
            let small := if inst.isAppOf ``PackedElement.packedArray then ``PackedElement.placed_small else ``placed_small
            pure (bounds.push (← mkAppM small #[more[1]!]))
          else if rewrite?.isSome && t.E.isAppOf ``JuliaMatrix then do
            pure (bounds.push (← mkAppM ``placed_matrix_small #[more[1]!]))
          else if rewrite?.isSome && t.E.isConstOf ``String then do
            pure (bounds.push (← mkAppM ``placed_string_small #[more[1]!]))
          else pure bounds
        order rest (binders ++ #[x, v] ++ more) (xs.push x) (values.push v ++ more) bounds (v :: given) heap
  let (statement, h) ← timed "statement" <| order (types.toList.zip names.toList) #[] #[] #[] #[] [] session
  let choices := #[choice, negative, fused] ++ shares ++ texts
  timed "agreesWithNaNs" <| addDecl (.thmDecl { name := general, levelParams := [], type := ← mkForallFVars choices statement,
                                                value := ← mkLambdaFVars choices h })
  let cfg := mkApp (mkConst ``Config.forWorld) world
  let chosen := shares.foldl (mkApp2 (mkConst ``Config.sharing)) (if fuses.isEmpty then cfg else mkApp2 (mkConst ``Config.fusing) world fused)
  let chosen := texts.foldl (mkApp2 (mkConst ``Config.printing)) chosen
  let ordinary := statement.replace fun e => match e.getAppFnArgs with
    | (``AgreesWith, #[ty, w, inst, _, f, args, result]) => some <| if fuses.isEmpty && shares.isEmpty && texts.isEmpty
      then mkAppN (mkConst ``Agrees) #[ty, w, inst, f, args, result]
      else mkAppN (mkConst ``AgreesWith) #[ty, w, inst, chosen, f, args, result]
    | (``AgreesIn, args) => some (mkAppN (mkConst ``AgreesIn) (args.set! 2 chosen))
    | _ => none
  let specialized := mkAppN (mkConst general) (#[mkApp (mkConst ``Config.nanChoice) cfg,
    mkApp (mkConst ``Config.negativeDefaultNaN) cfg, fuses[0]?.getD (mkApp (mkConst ``defaultFused) world)] ++ shares ++ texts)
  timed "agrees" <| addDecl (.thmDecl { name := name ++ `agrees, levelParams := [], type := ← mkForallFVars (fuses ++ shares ++ texts) ordinary,
                                        value := ← mkLambdaFVars (fuses ++ shares ++ texts) specialized })
  return (results.effect, if undefined then sites else #[])

/-- `defineWith` for arguments of the given types. The declared ones can have universe levels that are not known yet. -/
def defineFunction (name : Name) (params : Array Expr) (world f : Expr) : MetaM (Option Effect × Array String) := do
  let declared ← params.mapM fun x => do
    let type ← inferType x
    let some t ← DataTy.of? type world | throwError "`{type}` does not stand for a Julia type"
    return (((← getLCtx).get! x.fvarId!).userName, t.E)
  withLocalDeclsDND declared fun params => defineWith name params world f

end J2L.Import
