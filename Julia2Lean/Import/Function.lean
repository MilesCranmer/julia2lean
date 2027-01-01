import Julia2Lean.Import.Values
import Julia2Lean.Import.Calls
import Julia2Lean.Import.EmptyVector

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

def Results.type (r : Results) : Expr :=
  if r.throws then mkApp2 (mkConst ``Except [0,0]) (mkConst ``JuliaError) r.ty.E else r.ty.E

def Results.inst (r : Results) : MetaM Expr := synthInstance (mkApp2 (mkConst ``JuliaType) r.world r.ty.E)

/-- What the function's result `x` says about Julia's value `returned` and the memory `after` the call: `R → Val → Heap → Prop`. -/
def Results.means (r : Results) (e : Effect) : MetaM Expr :=
  withLocalDeclD `x r.ty.E fun x => withLocalDeclD `returned (mkConst ``Val) fun v => withLocalDeclD `after (mkConst ``Heap) fun heap => do
    let parts := e.parts.zip (projections (r.parts.map (·.E)) x)
    let claim (t : DataTy) (x v : Expr) : MetaM Expr := return mkApp (← representsE r.world heap t.E x) v
    let result ← match e.returned with
      | .value => claim r.parts.head! parts.head!.2 v
      | .nothing => mkEq v (mkApp (mkConst ``nothingVal) r.world)
      | .argument i => do
        let some a := r.arguments.find? (·.index == i) | throwError "no such argument"
        mkEq v a.v
    let contents ← r.arguments.mapM fun a => claim a.ty ((parts.lookup (some a.index)).getD a.x) a.v
    let claims := result :: contents
    mkLambdaFVars #[x, v, heap] (claims.dropLast.foldr mkAnd claims.getLast!)

/-- `Results.type → End → Prop` -/
def Results.ends (r : Results) : MetaM Expr := do
  if let some e := r.effect then return mkApp3 (mkConst (if r.throws then ``LeavesIn else ``ReturnsIn)) r.ty.E r.world (← r.means e)
  return mkApp3 (mkConst (if r.throws then ``Ends else ``Returns)) r.ty.E r.world (← r.inst)

/-- What a run that returned `v` and left `heap` in memory means for the function, with a proof. The first of the `facts` is
what the run says about its vectors. -/
def Results.readEffect (r : Results) (e : Effect) (facts : Facts) (heap v : Expr) : MetaM (Expr × Expr) := do
  let value ← if e.returned matches .value then some <$> r.parts.head!.read r.world heap facts v else pure none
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
      | none => r.ty.read r.world heap facts v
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

/-- A loop the current position is in. `X` are the machine's variables, `Y` the readable
loop's, and `π : X → Y`. -/
structure Level where
  X : Expr
  Y : Expr
  π : Expr
  /-- The number of the machine's variables. -/
  count : Nat
  /-- The variables the readable loop needs, and their types. -/
  live : Array Nat
  tys : Array Ty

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
  ways : Array (Array Ty × Option Expr)

/-- A method that calls itself, inside its own description: the machine's function `f`, the readable one, and a proof
that they agree. -/
structure Self where
  f : Expr
  readable : Expr
  h : Expr
  level : Level

/-- A readable recursive function: the machine's body, the function, and a proof that they agree. -/
structure Recursive where
  body : Expr
  readable : Expr
  h : Expr
  level : Level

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
    "it looks into a string. Only comparisons of whole strings, `isempty` and `ncodeunits` are supported"
  else if comparesBits value then
    "it compares two floats bit by bit, and Julia does not fix the bits of a NaN. " ++ match types.findSome? (·.withFloat? env) with
      | some (t, fields) => s!"`==` of `{t}` does that, like `===`, as long as it has no method of its own. Define " ++
          s!"`Base.:(==)(a::{t}, b::{t}) = {" && ".intercalate (fields.map fun f => s!"a.{f} == b.{f}")}`"
      | none => "Use `==` or `isequal` in the place of `===`"
  else nanReason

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
  choices : Array Expr
  text : Expr
  /-- Whether two different allocations have the same address, if the run asks that. -/
  same : Option Expr := none
  /-- Variables for how a vector lies in memory, which the function must not depend on. -/
  hidden : Array Expr := #[]
  /-- For the description of a call. -/
  over : Option CallResults := none
  selves : List Self := []
  recursive : IO.Ref (Array Recursive)
  /-- The name for the function if the method only calls a recursive one with the same arguments: itself. -/
  itself : Option Name := none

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
    if let some o := (← read).over then return mkApp3 (mkConst ``AtReturn) o.T o.Z o.read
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
partial def nexts (next : Expr) : List Expr := match next.consumeMData.getAppFnArgs with
  | (``Sum.elim, #[_, _, _, k, next]) => k.getLambdaBody :: nexts next
  | _ => []

partial def componentTypes (n : Nat) (X : Expr) : List Expr :=
  if n == 0 then [] else if n == 1 then [X] else match X.getAppFnArgs with
    | (``Prod, #[a, b]) => a :: componentTypes (n - 1) b
    | _ => [X]

/-- What a loop's body looks at, and where the values of loop variables come from: the variables, and an expression for
each on one way to the next pass of their loop. -/
structure Uses where
  looked : Array Expr := #[]
  flows : Array (Array Expr × Array Expr) := #[]

/-- Which of a loop's variables `xs` decide something: a comparison, a result, an outer loop's variables, or another
variable that does, of this loop or of one inside it. `sizes` has the number of variables of each loop. An inner loop that is
not there counts as looking at all that it reads. -/
partial def liveVariables (sizes : Array Nat) (xs : Array Expr) (body : Expr) : MetaM (Array Nat) := do
  let ((), { looked, flows }) ← (go [xs] body).run {}
  let mut live : FVarIdSet := {}
  for e in looked do live := (collectFVars {} e).fvarSet.foldl (·.insert ·) live
  repeat
    let before := live.size
    for (vars, values) in flows do
      for x in vars, v in values do
        if live.contains x.fvarId! then live := (collectFVars {} v).fvarSet.foldl (·.insert ·) live
    if live.size == before then break
  return (Array.range xs.size).filter fun i => live.contains xs[i]!.fvarId!
where
  look (e : Expr) : StateT Uses MetaM Unit := modify fun u => { u with looked := u.looked.push (e.replace readable?) }
  /-- The result of a run says nothing about where a vector lies in its memory, how long that is and what is around the elements. -/
  readable? (e : Expr) : Option Expr := match e.getAppFnArgs with
    | (``End.mk, #[o, heap, _]) => some (mkApp2 (mkConst ``End.mk) o (heap.replace inHeap?))
    | _ => none
  inHeap? (e : Expr) : Option Expr := match e.getAppFnArgs with
    | (``Coding.fill, #[_, _, _, _, xs]) => some xs
    | (``elementAt, _) | (``count, _) => some (mkConst ``Nat)
    | _ => none
  /-- `loops` has the variables of the loops around `e`, innermost first. -/
  go (loops : List (Array Expr)) (e : Expr) : StateT Uses MetaM Unit := do
    match e.getAppFnArgs with
    | (``ite, #[_, q, _, a, b]) => look q; go loops a; go loops b
    | (``Option.some, #[_, r]) => match r.getAppFnArgs with
      | (``Sum.inl, #[_, _, v]) => arrive loops v
      | _ => look r
    | (``after, #[_, _, r, next]) => look r; for k in nexts next do go loops k
    | (``loop, #[X, _, inner, x₀]) =>
      let some n := (loopTag? inner).bind (sizes[·]?) | look e
      let types := componentTypes n X
      withLocalDeclsDND ((Array.range n).zip types.toArray |>.map fun (i, ty) => (Name.mkSimple s!"y{i+1}", ty)) fun ys => do
        flow ys x₀
        go (ys :: loops) (← reduceProjections (inner.consumeMData.beta #[tupleE (types.zip ys.toList)]))
    | _ => look e
  flow (vars : Array Expr) (x : Expr) : StateT Uses MetaM Unit :=
    modify fun u => { u with flows := u.flows.push (vars, (untuple vars.size x).toArray) }
  /-- A way to the next pass of one of the loops, or out of all of them. -/
  arrive (loops : List (Array Expr)) (v : Expr) : StateT Uses MetaM Unit := match loops, v.getAppFnArgs with
    | vars :: _, (``Sum.inl, #[_, _, x]) => flow vars x
    | _ :: loops, (``Sum.inr, #[_, _, v]) => arrive loops v
    | _, _ => look v

/-- The variables the readable loop needs, from the machine's `x`. -/
def readTuple (facts : Facts) (l : Level) (x : Expr) : MetaM (Expr × Expr) := do
  let comps := (untuple l.count x).toArray
  let rec go : List (Expr × Expr × Expr) → MetaM (Expr × Expr)
    | [] => return (mkConst ``Unit.unit, ← mkEqRefl (mkConst ``Unit.unit))
    | [(_, y, h)] => return (y, h)
    | (ty, y, h) :: rest => do
      let (ys, hs) ← go rest
      let pair := mkApp2 (mkConst ``Prod.mk [0,0]) ty (prodTy (rest.map (·.1)))
      return (mkApp2 pair y ys, ← mkCongr (← mkCongrArg pair h) hs)
  go (← (l.live.zip l.tys).toList.mapM fun (i, ty) => return (ty.E, ← readVariable ty facts comps[i]!))

/-- The readable result of a call that returns in way `i` with the numbers `y`. -/
def CallResults.value (o : CallResults) (i : Nat) (y : Expr) : Expr :=
  let v := inject i (o.ways.filter (·.2.isNone)).size o.V
  if o.ways.any (·.2.isSome) then mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``JuliaError) o.V v else v
where inject (i n : Nat) (V : Expr) : Expr :=
  if n ≤ 1 then y else
    let (A, B) := (V.getArg! 0, V.getArg! 1)
    match i with
    | 0 => mkApp3 (mkConst ``Sum.inl [0,0]) A B y
    | i+1 => mkApp3 (mkConst ``Sum.inr [0,0]) A B (inject i (n - 1) B)

/-- A result in the loops `levels`: `z`, with a proof of `relation levels z t`. -/
partial def leaf (facts : Facts) (levels : List Level) (t : Expr) : BuildM (Expr × Expr) := do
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
        let (y, h) ← tuple facts l x
        return (mkApp3 (mkConst ``Sum.inl [0,0]) l.Y Z y, h)
      | (``Sum.inr, #[_, T, t']) => inner (mkApp3 (mkConst ``Sum.inl [0,0]) T O t')
      | _ => throwError "unexpected arrival"
    | (``Sum.inr, #[_, O, o]) => inner (mkApp3 (mkConst ``Sum.inr [0,0]) (← headType ls) O o)
    | _ => throwError "unexpected loop body"
where
  /-- The readable variables for the machine's `x`: `y`, with a proof of `π x = y`. -/
  tuple (facts : Facts) (l : Level) (x : Expr) : MetaM (Expr × Expr) := do
    let (y, h) ← readTuple facts l x
    return (y, ← castEq (l.π.beta #[x]) y h)
  /-- The end `t` of a call: `z`, with a proof of `AtReturn read z t`. -/
  returned (o : CallResults) (t : Expr) : BuildM (Expr × Expr) := do
    let (``Sum.inl, #[_, _, t]) := t.getAppFnArgs | throwError "a call ends the run"
    let some (i, x) := onlyEnd? (mkApp2 (mkConst ``Option.some [0]) o.T (mkApp3 (mkConst ``Sum.inl [0,0]) o.T endTy t))
      | throwError "unexpected end of a call"
    let (tys, error?) := o.ways[i]!
    if let some error := error? then
      let z ← throwE o.V error
      return (z, mkApp2 (mkConst ``id [0]) (← mkEq (o.read.beta #[t]) z) (← mkEqRefl z))
    let live := Array.range tys.size
    let (y, h) ← readTuple facts { X := default, Y := default, π := default, count := tys.size, live, tys } x
    let wrap ← withLocalDeclD `y (prodTy (tys.map Ty.E).toList) fun y => do mkLambdaFVars #[y] (o.value i y)
    let z := wrap.beta #[y]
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
  let some (e, h) ← unrollRest X T body left (← reduceProjections (body.beta #[x])) | return none
  let h₀ := mkApp4 (mkConst ``loop_eq_afterPass) X T body x
  return some (e, ← mkEqTrans h₀ (← castEq (mkApp4 (mkConst ``afterPass) X T body (body.beta #[x])) e h))

/-- `afterPass body e` without the loop, with a proof. -/
partial def unrollRest (X T body : Expr) (left : IO.Ref Nat) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let go := unrollRest X T body left
  let after := mkApp4 (mkConst ``afterPass) X T body e
  match e.getAppFnArgs with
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
      let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) next v | return none
      return some (← mkEqRefl v)

/-- Names for a loop's variables, different from `taken`: Julia's where they have one. -/
def variableNames (info : LoopInfo) (live : Array Nat) (taken : List Name) : Array Name := Id.run do
  let mut names := #[]
  for i in live do
    let mut n := (info.names[i]!).getD (Name.mkSimple s!"x{i+1}")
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

theorem not_true_of_false {b : Bool} (h : b = false) : ¬ b = true := by simp [h]

/-- On the non-NaN branch, a bit inspection can use the decoded float's bits.
Leave already decoded occurrences alone, so the rewrite cannot repeat itself. -/
def guardedBits? (h e : Expr) : MetaM (Option (Expr × Expr)) := do
  let p ← inferType h
  let (``Eq, #[_, test, v]) := (p.not?.getD p).getAppFnArgs | return none
  let (f, #[decoded]) := test.getAppFnArgs | return none
  unless f == ``Float.isNaN || f == ``Float32.isNaN do return none
  let (g, #[b]) := decoded.getAppFnArgs | return none
  unless g == ``read64 || g == ``read32 do return none
  let hn ← if p.not?.isSome && v.isConstOf ``Bool.true then pure h else
    if p.not?.isNone && v.isConstOf ``Bool.false then mkAppM ``not_true_of_false #[h] else return none
  let hb := mkApp2 (mkConst (if f == ``Float.isNaN then ``canonical64 else ``canonical32)) b hn
  let some (_, _, b') := (← inferType hb).eq? | return none
  let replace (x : Expr) := e.replace fun a =>
    if a == decoded then some a else if a == b then some x else none
  let e' := replace b'
  if e' == e then return none
  let motive ← withLocalDeclD `b (← inferType b) fun x => mkLambdaFVars #[x] (replace x)
  return some (e', ← mkCongrArg motive hb)

/-- How the ends of the call `info` read, where the machine has the type `T` for them. -/
partial def returnsOf (info : CallInfo) (T : Expr) : BuildM CallResults := do
  let world := (← read).results.world
  let ways ← info.rets.mapM fun (types, thrown?) => do
    let error? ← thrown?.mapM fun e => do
      let some name ← evalString? (mkApp2 (mkConst ``typeNameOf) world e) | throwError "it throws a mutable object"
      pure (errorE name)
    let tys ← if error?.isSome then pure #[] else types.mapM fun type => do
      let some ty ← payloadTy? world type | throwError "`{info.name}`, which it calls, returns a value of type {← typeName world type}"
      return ty
    return (tys, error?)
  let returning := (ways.filter (·.2.isNone)).toList.map fun (tys, _) => prodTy (tys.map Ty.E).toList
  let V := match returning.reverse with
    | [] => mkConst ``Empty
    | V :: Vs => Vs.foldl (fun V W => mkApp2 (mkConst ``Sum [0,0]) W V) V
  let Z := if ways.any (·.2.isSome) then mkApp2 (mkConst ``Except [0,0]) (mkConst ``JuliaError) V else V
  let o : CallResults := { T, Z, V, ways, read := default }
  let rec reads (i : Nat) (T : Expr) : BuildM Expr := do
    let some (tys, error?) := ways[i]? | return mkApp (mkConst ``Empty.elim [1]) Z
    let (X, T') := (T.getArg! 0, T.getArg! 1)
    let here ← withLocalDeclD `x X fun x => do
      if let some error := error? then return ← mkLambdaFVars #[x] (mkApp3 (mkConst ``Except.error [0,0]) (mkConst ``JuliaError) V error)
      let xs := (untuple tys.size x)
      let xs := if tys.size > 1 then projections (componentTypes tys.size X) x else xs
      mkLambdaFVars #[x] (o.value i (tupleE ((tys.toList.zip xs).map fun (ty, x) => (ty.E, ty.load x))))
    return mkAppN (mkConst ``Sum.elim [0,0,1]) #[X, T', Z, here, ← reads (i + 1) T']
  return { o with read := ← reads 0 T }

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
def machineVariables (tys : Array Ty) (ys xs : Array Expr) : Array Expr :=
  tys.mapIdx fun i ty => machineVariable ty ys[i]! xs[i]!

/-- `v` with `ys` in the place of the decoded floats among `xs`. -/
def readFloats (tys : Array Ty) (ys xs : Array Expr) (v : Expr) : Expr :=
  (tys.zip (ys.zip xs)).foldl (init := v) fun v (ty, y, x) =>
    if ty.encoded then v.replace fun a => if a == ty.load x then some y else none else v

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

/-- A proof that the readable values `x` and `y` are equal: every case of `x` is `y`. In a case where a vector is empty, it can be
`#[]` in one and have its name in the other. -/
partial def sameValue? (x y : Expr) : MetaM (Option Expr) := go [] x
where
  go (empty : List (Expr × Expr)) (x : Expr) : MetaM (Option Expr) := do
    if x == y then return some (← mkEqRefl x)
    if let (``ite, #[α, q, inst, a, b]) := x.getAppFnArgs then
      let side (q a : Expr) : MetaM (Option Expr) := withLocalDeclD `h q fun h => do
        let some pf ← go ((q, h) :: empty) a | return none
        return some (← mkLambdaFVars #[h] pf)
      let some h ← side q a | return none
      let some h' ← side (mkApp (mkConst ``Not) q) b | return none
      return some (mkAppN (mkConst ``ite_eq_either) #[α, q, inst, a, b, y, h, h'])
    for (q, h) in empty do
      let some (_, size, zero) := q.eq? | continue
      let (``Nat.toInt64, #[size]) := size.getAppFnArgs | continue
      let (``Array.size, #[α, v]) := size.getAppFnArgs | continue
      unless (← getBitVecValue? zero).isNone && zero.nat? == some 0 do continue
      let some small ← arithmetic? (← standing) (mkNatLT size (mkNatLit (2 ^ 63))) | continue
      let none_ := noElements α
      let isEmpty ← castEq v none_ (← mkAppM ``empty_of_size #[h, small])
      let put (e : Expr) := e.replace fun t => if t == v then some none_ else none
      unless put x == put y do continue
      let F (e : Expr) : MetaM Expr := do
        let f ← withLocalDeclD `v (← inferType v) fun z => mkLambdaFVars #[z] (e.replace fun t => if t == v then some z else none)
        castEq e (put e) (← mkCongrArg f isEmpty)
      return some (← mkEqTrans (← F x) (← mkEqSymm (← F y)))
    return none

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
    if aboutPlace || (← read).hidden.any (q.containsFVar ·.fvarId!) then
      let x ← tree facts levels a
      let y ← tree facts levels b
      let wrapped (t : Tree) (v : Expr) := if t.ends then mkApp2 (mkConst ``Option.some [0]) Z v else v
      -- `t`, a tree for `e`, with the value `v`, by `h : t.v = v`.
      let withValue (e : Expr) (t : Tree) (v h : Expr) : BuildM Tree := do
        let claim ← withLocalDeclD `v (← inferType v) fun z => do
          mkLambdaFVars #[z] (mkAppN (mkConst ``Same) #[Z, ← machineType levels, rel, e, wrapped t z])
        return { t with v, h := ← mkEqMP (← mkCongrArg claim h) t.h }
      let different : BuildM (Tree × Tree) := throwError if aboutPlace then addressChoiceGap else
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
  let n := info.types.size
  let Z ← resultType levels
  let rel ← relation levels
  let types := componentTypes n X
  let raw := (Array.range n).zip types.toArray |>.map fun (i, ty) => (Name.mkSimple s!"x{i+1}", ty)
  -- Which variables matter?
  let live ← withLocalDeclsDND raw fun xs => do
    let ctx ← read
    liveVariables (if ctx.separate then ctx.found.map (·.types.size) else #[]) xs (← reduceProjections (body.beta #[tupleE (types.zip xs.toList)]))
  let tys ← live.mapM fun i => do
    let some ty ← payloadTy? (← read).results.world info.types[i]! | throwError "a loop variable is not a number:{indentExpr info.types[i]!}"
    return ty
  let leanTys := (tys.map Ty.E).toList
  let Y := prodTy leanTys
  let π ← withLocalDeclD `x X fun x => do
    let comps := (projections types x).toArray
    mkLambdaFVars #[x] (tupleE (leanTys.zip ((live.zip tys).toList.map fun (i, ty) => ty.load comps[i]!)))
  let level : Level := { X, Y, π, count := n, live, tys }
  let number := (← get).size
  let name := (← read).base ++ (if number == 0 then `step else Name.mkSimple s!"step{number+1}")
  -- Reserve the number: the body may have loops of its own.
  modify (·.push { name, step := default, combinator := .anonymous, Y, before := none })
  let (ends, value, pass) ← withLocalDeclsDND ((variableNames info live []).zip leanTys.toArray) fun ys =>
    withLocalDeclsDND raw fun xs => do
      let vars := (live.zip (tys.zip ys)).foldl (init := xs) fun vars (i, ty, y) =>
        vars.set! i (machineVariable ty y xs[i]!)
      let t ← tree facts (level :: levels) (← reduceProjections (body.beta #[tupleE (types.zip vars.toList)]))
      let t ← decodedSizes tys (live.map (xs[·]!)) t
      -- A raw NaN payload need not round-trip through Lean's Float. Abstract only
      -- its decoded value, keeping the proof quantified over every raw payload.
      let value := (live.zip (tys.zip ys)).foldl (init := t.v) fun v (i, ty, y) =>
        if ty.encoded then
          let decoded := ty.load xs[i]!
          v.replace fun a => if a == decoded then some y else none
        else v
      return (t.ends, ← mkLambdaFVars ys value, ← mkLambdaFVars (ys ++ xs) t.h)
  -- The step takes the values it uses from outside the loop as parameters.
  let ctx ← read
  let value := readableInputs ctx.inputs value
  checkTextResult ctx.text value
  if ctx.choices.any (fun x => value.containsFVar x.fvarId!) ||
      ctx.inputs.any (fun i => i.cover.isSome && value.containsFVar i.raw.fvarId!) then
    throwError openReason (← getEnv) #[] value
  let lctx ← getLCtx
  let params := ((collectFVars {} value).fvarIds.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index).map mkFVar
  let value := renameBinders value (variableNames info live (params.toList.map fun p => (lctx.get! p.fvarId!).userName)).toList
  let definition ← mkLambdaFVars params value
  -- Two ways into the same loop give the same step.
  let mut name := name
  let env ← getEnv
  if let some l := (← get).find? fun l => (env.find? l.name).any (·.value! == definition) then
    name := l.name
  else addDef name (← inferType definition) definition
  let actual := params.map fun p => ((ctx.inputs.find? (·.param == p)).map (·.decoded)).getD p
  let step ← withLocalDeclD `x Y fun y => mkLambdaFVars #[y] (mkAppN (mkConst name) (actual ++ (projections leanTys y).toArray))
  let stepTy := mkApp2 (mkConst ``Sum [0,0]) Y Z
  let hstep ← withLocalDeclD `x X fun x => do
    let comps := (projections types x).toArray
    let h := pass.beta (((live.zip tys).map fun (i, ty) => ty.load comps[i]!) ++ comps)
    let v := step.beta #[π.beta #[x]]
    let goal := mkAppN (mkConst ``Same) #[stepTy, sumE (mkApp2 (mkConst ``Sum [0,0]) X T) endTy, ← relation (level :: levels), body.beta #[x],
      if ends then mkApp2 (mkConst ``Option.some [0]) stepTy v else v]
    mkLambdaFVars #[x] (mkApp2 (mkConst ``id [0]) goal h)
  let (y₀, hy) ← readTuple facts level x₀
  let hy ← castEq (π.beta #[x₀]) y₀ hy
  let combinator := if ends then ``whileLoop else ``whileLoop?
  let before ← do
    let some init := live.mapM fun i => info.init[i]! | pure none
    if init.any fun e => e.hasAnyFVar fun f => !lctx.contains f then pure none else
    let values ← (init.zip tys).mapM fun (e, ty) => match ty with
      | .bool => pure (loadedBool? e)
      | .string => textOf? e
      | .symbol world => symbolOf? world e
      | _ => pure (some e)
    let some init := values.mapM id | pure none
    let ys ← (init.zip tys).mapM fun (e, ty) => return (← readVariable ty facts e).1
    pure (some (tupleE (leanTys.zip ys.toList)))
  modify (·.set! number { name, step, combinator, Y, before := if ends then before else none })
  return { ends := false, v := mkApp4 (mkConst combinator) Y Z step y₀
           h := mkAppN (mkConst (if ends then ``Same.loop else ``Same.loop?)) #[X, Y, Z, T, rel, π, body, step, hstep, x₀, y₀, hy] }
/-- `t` with the size of the readable vector in the place of the size of the machine's, for the variables `xs` of the types `tys`. -/
partial def decodedSizes (tys : Array Ty) (xs : Array Expr) (t : Tree) : MetaM Tree := do
  let mut t := t
  for (ty, x) in tys.zip xs do
    let .array e := ty | continue
    let some f := e.loader? | continue
    let size (α x : Expr) := mkApp2 (mkConst ``Array.size [0]) α x
    let raw := size e.machine x
    unless (t.v.find? (· == raw)).isSome do continue
    let type ← inferType t.h
    let (F, F') ← withLocalDeclD `n (mkConst ``Nat) fun n => do
      let v := t.v.replace fun a => if a == raw then some n else none
      let claimed := type.appArg!.replace fun a => if a == raw then some n else none
      return (← mkLambdaFVars #[n] v, ← mkLambdaFVars #[n] (mkApp type.appFn! claimed))
    let same ← mkEqSymm (← mkAppOptM ``Array.size_map #[none, none, some f, some x])
    t := { t with v := F.beta #[size e.E (ty.load x)], h := ← mkEqMP (← mkCongrArg F' same) t.h }
  return t

/-- A readable version of what a call does, `r`. -/
partial def callTree (facts : Facts) (info : CallInfo) (o : CallResults) (r : Expr) : BuildM Tree := do
  let ctx ← read
  let call (readable h : Expr) (level : Level) (x : Expr) : BuildM Tree := do
    let (y, hy) ← readTuple facts level x
    let f' ← withLocalDeclD `y level.Y fun y => do mkLambdaFVars #[y] (mkAppN readable (projections (level.tys.map Ty.E).toList y).toArray)
    let relC := mkApp3 (mkConst ``AtReturn) o.T o.Z o.read
    let h := mkAppN (mkConst ``Same.at_) #[level.X, level.Y, o.Z, sumE o.T endTy, relC, level.π, r.appFn!, f', h, x, y, ← castEq (level.π.beta #[x]) y hy]
    return { ends := false, v := mkAppN readable (untuple level.count y).toArray, h }
  if let some s := ctx.selves.find? (·.f == r.getAppFn) then return ← call s.readable s.h s.level r.appArg!
  if let (``recursion, #[X, _, body, mono, x]) := r.getAppFnArgs then
    let lctx ← getLCtx
    let known := (← ctx.recursive.get).find? fun f => f.body == body && !f.readable.hasAnyFVar (!lctx.contains ·)
    let f ← match known with
      | some f => pure f
      | none => recursionTree info o X body mono
    return ← call f.readable f.h f.level x
  withReader (fun ctx => { ctx with over := some o }) (tree facts [] r)

/-- Define the readable version of a method that calls itself. -/
partial def recursionTree (info : CallInfo) (o : CallResults) (X body mono : Expr) : BuildM Recursive := do
  let ctx ← read
  let n := info.types.size
  let types := componentTypes n X
  let tys ← info.types.mapM fun type => do
    let some ty ← tyFor? ctx.results.world type | throwError "`{info.name}`, which it calls, takes an argument of type {← typeName ctx.results.world type}"
    return ty
  let leanTys := (tys.map Ty.E).toList
  let Y := prodTy leanTys
  let π ← withLocalDeclD `x X fun x => do
    let comps := (projections types x).toArray
    mkLambdaFVars #[x] (tupleE (leanTys.zip ((tys.zip comps).toList.map fun (ty, x) => ty.load x)))
  let level : Level := { X, Y, π, count := n, live := Array.range n, tys }
  let raw := named "x" types
  let result := mkApp (mkConst ``Option [0]) o.Z
  let relC := mkApp3 (mkConst ``AtReturn) o.T o.Z o.read
  let machine := sumE o.T endTy
  let same (e v : Expr) := mkAppN (mkConst ``Same) #[o.Z, machine, relC, e, v]
  let name ← id do
    if let some name := ctx.itself then if !(← getEnv).contains name then return name
    let name := ctx.base ++ Name.mkSimple info.name
    let others := (← ctx.recursive.get).size
    return if (← getEnv).contains name then name.appendAfter s!"_{others + 1}" else name
  let argumentNames := variableNames { types := info.types, names := info.names, init := #[] } (Array.range n) []
  let shortName := name.componentsRev.headD `f
  let functionTy ← (leanTys.foldrM mkArrow result : CoreM Expr)
  let (value, proof) ← withLocalDeclD `self (← mkArrow X (mkApp (mkConst ``Option [0]) machine)) fun self =>
    withLocalDeclD shortName functionTy fun self' => do
      let agrees ← withLocalDeclD `x X fun x => do
        mkForallFVars #[x] (same (mkApp self x) (mkAppN self' (projections leanTys (π.beta #[x])).toArray))
      withLocalDeclD `agrees agrees fun h => withLocalDeclsDND (argumentNames.zip leanTys.toArray) fun ys => withLocalDeclsDND raw fun xs => do
        let start := tupleE (types.zip (machineVariables tys ys xs).toList)
        let t ← withReader (fun ctx => { ctx with over := some o, itself := none, selves := { f := self, readable := self', h, level } :: ctx.selves }) do
          decodedSizes tys xs (← tree [] [] (← reduceProjections (body.beta #[self, start])))
        let value := if t.ends then mkApp2 (mkConst ``Option.some [0]) o.Z t.v else t.v
        return (← mkLambdaFVars (#[self'] ++ ys) (readFloats tys ys xs value), ← mkLambdaFVars (#[self, self', h] ++ ys ++ xs) t.h)
  if ctx.choices.any (fun x => value.containsFVar x.fvarId!) || ctx.inputs.any (fun i => i.cover.isSome && value.containsFVar i.raw.fvarId!) then
    throwError openReason (← getEnv) #[] value
  let lctx ← getLCtx
  let params := ((collectFVars {} value).fvarIds.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index).map mkFVar
  let curry (f : Expr) : MetaM Expr := withLocalDeclsDND (argumentNames.zip leanTys.toArray) fun ys => do
    mkLambdaFVars ys (mkApp f (tupleE (leanTys.zip ys.toList)))
  let body' ← withLocalDeclD shortName (← mkArrow Y result) fun f => withLocalDeclD (if n == 1 then argumentNames[0]! else `x) Y fun y => do
    mkLambdaFVars #[f, y] (← reduceProjections (value.beta (#[← curry f] ++ (projections leanTys y).toArray)))
  let steps := (← get).map (·.name) ++ (← ctx.recursive.get).filterMap (·.readable.getAppFn.constName?)
  let monoType := (← whnfCore (← inferType (mkApp3 (mkConst ``recursion) Y o.Z body'))).bindingDomain!
  let mono' ← mkFreshExprSyntheticOpaqueMVar (← unfolded steps monoType)
  Monotonicity.solveMono (goal := mono'.mvarId!)
  addDecl (.thmDecl { name := name ++ `mono, levelParams := [], type := ← mkForallFVars params monoType, value := ← mkLambdaFVars params (← instantiateMVars mono') })
  let mono' := mkAppN (mkConst (name ++ `mono)) params
  let f' := mkApp4 (mkConst ``recursion) Y o.Z body' mono'
  addDef name (← mkForallFVars params functionTy) (← mkLambdaFVars params (← curry f'))
  let readable := mkAppN (mkConst name) params
  withLocalDeclsDND (argumentNames.zip leanTys.toArray) fun ys => do
    let claim ← mkEq (mkAppN readable ys) (value.beta (#[readable] ++ ys))
    let proof := mkApp5 (mkConst ``recursion_unfold) Y o.Z body' mono' (tupleE (leanTys.zip ys.toList))
    addDecl (.thmDecl { name := name ++ `eq, levelParams := [], type := ← mkForallFVars (params ++ ys) claim, value := ← mkLambdaFVars (params ++ ys) (mkApp2 (mkConst ``id [0]) claim proof) })
  let step ← withLocalDeclD `f (← mkArrow X (mkApp (mkConst ``Option [0]) machine)) fun f => do withLocalDeclD `f' (← mkArrow Y result) fun f' => do
    let agrees ← withLocalDeclD `x X fun x => do mkForallFVars #[x] (same (mkApp f x) (mkApp f' (π.beta #[x])))
    withLocalDeclD `agrees agrees fun h => withLocalDeclD `x X fun x => do
      let comps := (projections types x).toArray
      let pf := proof.beta (#[f, ← curry f', h] ++ (tys.zip comps).map (fun (ty, x) => ty.load x) ++ comps)
      mkLambdaFVars #[f, f', h, x] (mkApp2 (mkConst ``id [0]) (same (body.beta #[f, x]) (body'.beta #[f', π.beta #[x]])) pf)
  let h := mkAppN (mkConst ``Same.recursion) #[X, Y, o.T, o.Z, o.read, π, body, mono, body', mono', step]
  let f : Recursive := { body, readable, h, level }
  ctx.recursive.modify (·.push f)
  return f

/-- The result `after r next`: a call and what follows. -/
partial def afterTree (facts : Facts) (levels : List Level) (T U r next : Expr) : BuildM Tree := do
  let ctx ← read
  let some info := (callTag? next).bind (ctx.calls[·]?) | throwError "unknown call"
  let o ← returnsOf info T
  let call ← callTree facts info o r
  let W ← resultType levels
  let rel ← relation levels
  let machine := sumE (← headType levels) endTy
  let same (e v : Expr) := mkAppN (mkConst ``Same) #[W, machine, rel, e, v]
  let resultName ← resultName
  -- What follows each way to be over, as a function of its readable payloads, and a proof for all payloads.
  let rec follow (i : Nat) (T next : Expr) : BuildM (List (Tree × Expr)) := do
    let some (tys, error?) := o.ways[i]? | return []
    let X := T.getArg! 0
    let count := (info.rets[i]!).1.size
    let types := componentTypes count X
    let leanTys := tys.map Ty.E
    let names := if tys.size == 1 then #[resultName] else leanTys.mapIdx fun j _ => resultName.appendAfter s!"_{j+1}"
    let here ← withLocalDeclsDND (names.zip leanTys) fun ys => withLocalDeclsDND (named "x" types) fun xs => do
      let start := tupleE (types.zip (if error?.isSome then xs else machineVariables tys ys xs).toList)
      let t ← tree facts levels (← reduceProjections ((next.getArg! 3).beta #[start]))
      let v := readFloats tys ys xs t.v
      if xs.any fun x => v.containsFVar x.fvarId! then
        let env ← getEnv
        throwError if error?.isSome then "it looks into an exception" else openReason env #[] v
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
    let some ((t, _), (tys, _)) := returning[i]? | return mkApp (mkConst ``Empty.elim [1]) R
    let leanTys := (tys.map Ty.E).toList
    let here (Y : Expr) : BuildM Expr := withLocalDeclD resultName Y fun y => do
      mkLambdaFVars #[y] (value t (t.v.beta (projections leanTys y).toArray))
    if i + 1 == returning.size then return ← here V
    let (A, B) := (V.getArg! 0, V.getArg! 1)
    return mkAppN (mkConst ``Sum.elim [0,0,1]) #[A, B, R, ← here A, ← onReturn (i + 1) B]
  let ok ← onReturn 0 o.V
  -- After an exception: one function of the exception for all of them.
  let throwing := (ways.toArray.zip o.ways).filterMap fun ((t, _), (_, error?)) => error?.map (value t t.v, ·)
  let error? ← if throwing.isEmpty then pure none else some <$> do
    let general ← throwing.mapM fun (v, error) => withLocalDeclD `e (mkConst ``JuliaError) fun e =>
      mkLambdaFVars #[e] (v.replace fun a => if a == error then some e else none)
    if general.all (· == general[0]!) then pure general[0]! else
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
        let (tys, _) := o.ways[i]!
        let here ← withLocalDeclD `x X fun x => do
          let comps := (projections (componentTypes (info.rets[i]!).1.size X) x).toArray
          let pf := h.beta ((tys.zip comps).map (fun (ty, x) => ty.load x) ++ comps)
          mkLambdaFVars #[x] (mkApp2 (mkConst ``id [0]) (claimAt (inject (mkApp3 (mkConst ``Sum.inl [0,0]) X T' x))) pf)
        let motive ← withLocalDeclD `t T fun t => mkLambdaFVars #[t] (claimAt (inject t))
        let others ← go (i + 1) T' (fun t => inject (mkApp3 (mkConst ``Sum.inr [0,0]) X T' t)) rest
        return mkAppN (mkConst ``elim_forall) #[X, T', motive, here, others]
    let hk ← go 0 T id ways
    let common := #[T, U] ++ (if lemma_ == ``Same.after_id then #[W] else #[o.Z, W]) ++ #[o.read, rel, r, next]
    let z := if lemma_ == ``Same.after && call.ends then some_ o.Z call.v else call.v
    let r' := if lemma_ == ``Same.after_id && call.ends then some_ W call.v else z
    let args := if lemma_ == ``Same.after_id then #[r', call.h, hk] else #[r', next', call.h, hk]
    return mkApp2 (mkConst ``id [0]) (same (mkAppN (mkConst ``after) #[T, U, r, next]) result) (mkAppN (mkConst lemma_) (common ++ args))
  let rethrow := error?.all rethrows
  -- The result of the call can be the result.
  let same_ := levels.isEmpty && W == o.Z && rethrow && returning.toList.zipIdx.all fun (((t, _), _), i) =>
    let n := (o.ways[i]!).1.size
    t.ends && n == 1 && t.v.isLambda && t.v.bindingBody! == o.value i (.bvar 0)
  if same_ then
    let next' := .lam `z o.Z (some_ W (.bvar 0)) .default
    return { ends := call.ends, v := call.v, h := ← related ``Same.after_id next' (if call.ends then some_ W call.v else call.v) }
  let monad := if ends && call.ends then mkApp (mkConst ``Except [0,0]) (mkConst ``JuliaError)
    else mkApp2 (mkConst ``ExceptT [0,0]) (mkConst ``JuliaError) (mkConst ``Option [0])
  let bind (m α β x f : Expr) : MetaM Expr := mkAppOptM ``Bind.bind #[some m, none, some α, some β, some x, some f]
  let optional (ends : Bool) (Z : Expr) (v : Expr) := if ends then some_ Z v else v
  let monadic := error?.isSome && rethrow && levels.isEmpty
  let okOptional ← withLocalDeclD resultName o.V fun v => mkLambdaFVars #[v] (optional ends W (ok.beta #[v]))
  -- `next' z`, for a result `z` of the call.
  let next' ← withLocalDeclD resultName o.Z fun z => do
    let v ← if !monadic then pure (optional ends W (general z)) else
      if ends && call.ends then some_ W <$> bind monad o.V W.appArg! z ok
      else bind monad o.V W.appArg! (some_ o.Z z) okOptional
    mkLambdaFVars #[z] v
  if call.ends then
    let z := call.v
    let v ← if monadic then
        if ends then bind monad o.V W.appArg! z ok else bind monad o.V W.appArg! (some_ o.Z z) okOptional
      else if error?.isNone && uses ok > 1 && z.approxDepth > 2 then pure (.letE resultName o.Z z ok.bindingBody! false)
      else pure (general z)
    return { ends, v, h := ← related ``Same.after_some next' (optional ends W v) }
  let v ← if monadic then bind monad o.V W.appArg! call.v okOptional else
    bind (mkConst ``Option [0]) o.Z W call.v next'
  return { ends := false, v, h := ← related ``Same.after next' v }

end


/-! ## The function -/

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
  | (``loop, #[_, _, body, _]) => outcomes body.consumeMData.getLambdaBody found
  | (``after, #[_, _, _, next]) => (nexts next).foldl (init := found) fun found k => outcomes k found
  | _ => found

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
  n.getPrefix == ``BitVec || n.getPrefix == ``Val || n.getPrefix == ``JType || n.getString! ∈ ["toBitVec", "ofBitVec", "toNat"]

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
  /-- The same constructors, with some of the vectors empty and on the memory that empty vectors share. -/
  shared : Array Case := #[]

instance : Inhabited Case := ⟨{ known := [], inputs := #[], base := .anonymous, starts := [], args := default, heaps := [], out := default, config := default, state := {} }⟩

/-- `e` with the bits of the inputs in the place of their decoded values. -/
def Case.decoded (c : Case) (e : Expr) : Expr := whileBits c.inputs c.inputs.size e

/-- The arguments that have objects, with the values that the run starts with. -/
def Case.arguments (c : Case) (types : Array DataTy) : List OwnArgument :=
  let values := match (c.state.start.getArg! 6).getAppFnArgs with
    | (``Control.call, #[_, args]) => (args.listLit?.map (·.2)).getD []
    | _ => []
  (types.toList.zip (c.known.zip values)).zipIdx.filterMap fun ((ty, k, v), index) =>
    if ty.hasObjects then some { index, ty, x := c.decoded (ty.term k), v } else none

/-- Is the object at the address `a` the same in both heaps? A vector is the same if it has the same elements, wherever they
are. The memory of a vector is a part of it. -/
def sameObject (old new : Expr) (a : Nat) : Bool :=
  -- Not every state has worked out the addresses in it.
  let known (e : Expr) := e.replace fun e => if e.isAppOfArity ``memoryAddress 1 then e.appArg!.nat?.map fun n => mkNatLit (memoryAddress n) else none
  let elements (m : MemoryAt) := match m.cells.getAppFnArgs with
    | (``Coding.fill, #[_, _, _, _, xs]) => some xs
    | _ => none
  let at_ := mkNatLit a
  match vectorAt? old at_, vectorAt? new at_ with
  | some (n, _, m), some (n', _, m') => match elements m, elements m' with
    | some xs, some xs' => xs == xs'
    | _, _ => n == n' && known m.md == known m'.md
  | _, _ => (memoryAt? old at_).isSome || (objectAt? old a).map known == (objectAt? new a).map known

/-- Which of the arguments the method changes, on some path that returns. The objects of an argument are at the addresses
between the sizes of the memory before and after it. -/
def Case.changed (c : Case) (types : Array DataTy) : MetaM (List Nat) := do
  let ends := (outcomes c.out).filter (returned? · |>.isSome)
  let sizes ← c.heaps.toArray.mapM fun h => do
    let some n := (← kw (mkApp2 (mkConst ``Array.size [0]) (mkConst ``HeapObject) h)).rawNatLit? | throwError "the size of the memory is not known"
    return n
  let old := c.state.start.getArg! 2
  return (List.range types.size).filter fun i =>
    (List.range' sizes[i]! (sizes[i+1]! - sizes[i]!)).any fun a => ends.any fun e => !sameObject old (e.getArg! 1) a

/-- What the paths of all `cases` return. -/
def resultsOf (world : Expr) (types : Array DataTy) (cases : Array Case) : MetaM Results := do
  let ends := cases.map fun c => outcomes c.out
  let value ← joinTypes world (← ends.flatten.filterMapM fun e => (returned? e).mapM (valueTy world (e.getArg! 1)))
  let throws := ends.flatten.any (·.getArg! 0 |>.isAppOf ``Outcome.threw)
  unless types.any (·.hasObjects) do return { world, ty := value, throws }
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
  return { world, throws, effect, parts, ty := match parts with | [t] => t | _ => .tuple parts }

/-- Does the run `c` leave the arguments and return as `effect` says? -/
def Case.fits (c : Case) (world : Expr) (types : Array DataTy) (effect : Effect) : MetaM Bool := do
  unless (← c.changed types).all effect.changed.contains do return false
  let returned (e : Expr) : MetaM Bool := do
    let some v := returned? e | return true
    match effect.returned with
    | .value => return true
    | .nothing => return ((← valueTy world (e.getArg! 1) v) matches DataTy.nothing)
    | .argument i => return ((c.arguments types).find? (·.index == i)).any (·.v == v)
  (outcomes c.out).allM returned

/-- The elements of the vector `param`, the first of which is number `first` of a memory with `length` elements. `c` has the other
bytes there. The machine gets these as variables, with hypotheses that every vector satisfies. -/
def withVectorInput {α : Type} [Inhabited α] (world : Expr) (name : Name) (t : Ty) (param : Expr) (next : Input → MetaM α) : MetaM α := do
  let store ← elementStore world t
  let e := store.elements
  let nat := mkConst ``Nat
  let withRaw (k : Expr → Expr → Expr → MetaM α) : MetaM α :=
    if !t.encoded then k param param ((Ty.array t).stored param) else
      withLocalDeclD name (Ty.array t).machine fun raw => k raw ((Ty.array t).load raw) raw
  withRaw fun raw decoded xs => withLocalDeclsDND #[(`others, mkConst ``Cells), (`first, nat), (`length, nat)] fun vars => do
    let #[c, first, length] := vars | throwError "unexpected variables"
    let elements := mkApp2 (mkConst ``Array.size [0]) t.E decoded
    let bytes := mkNatMul (mkApp2 (mkConst ``Coding.size) e.type e.coding) length
    let claims := #[mkNatLE (mkNatAdd first elements) length, mkNatLT (mkNatLit 0) length, mkNatLE bytes (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 40]), mkApp3 (mkConst ``Cells.Fit) store.size store.layout c]
    withLocalDeclsDND (claims.map (holdsFor, ·)) fun hs => do
      let value := mkAppN (mkConst ``withVector) #[e.type, world, t.E, store.inst, e.coding, store.storage, store.zeroinit, default,
        mkApp2 (mkConst ``sizeBits) t.E decoded, xs, c, first, length]
      next { param, raw, value, decoded, cover := if t.encoded then some ``allPlacedVector else none, hidden := vars ++ hs }

/-- Name the numbers in the arguments `todo`: a Lean type, a choice of constructors, a variable for the whole
argument and its name. -/
partial def withInputs {α : Type} [Inhabited α] (world : Expr) (next : Array Input → List Given → MetaM α) :
    List (DataTy × Given × Expr × Name) → Array Input → List Given → MetaM α
  | [], inputs, known => next inputs known.reverse
  | (t, k, x, name) :: rest, inputs, known => do
    let rec go (numbers : List (Name × DataTy)) (inputs : Array Input) (xs : List Expr) : MetaM α := do
      let (n, leaf) :: more := numbers | withInputs world next rest inputs (k.fill xs.reverse :: known)
      let go (i : Input) : MetaM α := go more (inputs.push i) (i.param :: xs)
      let named (go : Expr → MetaM α) : MetaM α := if t matches .prim _ | .vector _ then go x else
        withLocalDeclD n (match leaf with | .bits _ p => p.E | _ => leaf.E) go
      named fun param => do
        match leaf with
        | .vector element => withVectorInput world n element param go
        | .bits wrapper p =>
          let value := mkApp3 (mkConst ``Val.bits) (← tagE world (mkConst wrapper)) (mkNatLit p.width) (p.toBV param)
          go { param, raw := param, value, decoded := param, cover := none }
        | .string =>
          withLocalDeclD n (mkConst ``SomeString) fun raw => go {
            param, raw, value := mkApp (mkConst ``Val.str) (.proj ``SomeString 0 raw)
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

/-- Define `name` and prove its agreement for all choices of NaNs and all choices for each `muladd`. Then specialize
that proof to the interpreter's own choices. A function that calls `muladd` keeps the choice as its argument `fused`.
If arguments have objects, the result says how to read what the function returns. -/
def defineWith (name : Name) (params : Array Expr) (world f : Expr) (maxSteps : Nat) : MetaM (Option Effect) := do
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
  let choices := choices.push (free `text `messageText, textTy)
  let shapes := DataTy.shapes.all types.toList
  if shapes.length > mostCases then
    throwError "its arguments can be of too many kinds: there are {shapes.length} ways to choose a type or a name for each"
  let attempt (withText : Bool) : MetaM (Option Effect) := withLocalDeclsDND choices fun choices => do
    let text ← if withText then mkSome textTy choices[5]! else mkNone textTy
    let config := mkAppN (mkConst ``withChoices) (#[world] ++ choices.extract 0 4 |>.push text)
    let later := (choices[3]!, ← mkSome sameTy choices[4]!)
    let start (base : Name) (inputs : Array Input) (known : List Given) (before : Option Case) : MetaM Case := do
      let (starts, heaps) ← (types.toList.zip known).foldlM (init := ([], [mkApp (mkConst ``sessionHeap) world])) fun (starts, heaps) (t, k) => do
        let (v, heap) ← t.start world inputs k heaps.head!
        return (v :: starts, heap :: heaps)
      let args ← mkListLit (mkConst ``Val) starts.reverse
      let heap := if types.any (·.hasObjects) then some heaps.head! else none
      let (r, state, config) ← execute (base ++ `_run) (choices ++ inputs.flatMap fun i => #[i.raw] ++ i.hidden) world config f args maxSteps (some later) heap (leanType? world)
        (before.elim {} (·.state))
      return { known, inputs, base, starts := starts.reverse, args, heaps := heaps.reverse, out := r.out, config, state }
    let rec run (shapes : List (List Given)) (cases : Array Case) : MetaM (Option Effect) := do
      let shape :: rest := shapes | assemble types names choices sameTy withText cases
      let todo := (types.toList.zip shape).zip (params.toList.zip names.toList) |>.map fun ((t, k), x, n) => (t, k, x, n)
      withInputs world (next := fun inputs known => do
        let base := if cases.isEmpty && rest.isEmpty then name else name ++ Name.mkSimple s!"case{cases.size + 1}"
        let usual ← start base inputs known (cases.back?.map fun c => c.shared.back?.getD c)
        let shared ← (DataTy.sharings.all (types.toList.zip known)).tail.foldlM (init := #[]) fun shared known =>
          return shared.push (← start (base ++ Name.mkSimple s!"_shared{shared.size + 1}")
            (inputs.filter fun i => known.any (·.numbers.contains i.param)) known (shared.back?.getD usual))
        run rest (cases.push { usual with shared })) todo #[] []
    run shapes #[]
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
 assemble (types : Array DataTy) (names : Array Name) (choices : Array Expr) (sameTy : Expr) (withText : Bool) (cases : Array Case) :
    MetaM (Option Effect) := do
  let #[choice, negative, fused, same?, same, text] := choices | throwError "unexpected choices"
  let results ← resultsOf world types cases
  let recursive ← IO.mkRef #[]
  let nans := #[choice, negative]
  let shares := if cases.any fun c => c.state.needsLater || c.shared.any (·.state.needsLater) then #[same] else #[]
  let texts := if withText then #[text] else #[]
  -- What the run did not ask gets the interpreter's answer.
  let given ← if shares.isEmpty then mkNone sameTy else mkSome sameTy same
  let settle (e : Expr) : Expr := (e.replaceFVar same? given).replaceFVar same (shares[0]?.getD (mkConst ``neverSame))
    |>.replaceFVar text (texts[0]?.getD (mkConst ``emptyText))
  let treeOf (c : Case) (itself : Option Name) : MetaM (Tree × Array Loop) := do
    let ctx : Ctx := { results := { results with arguments := c.arguments types }, base := c.base, found := c.state.found, calls := c.state.called, separate := c.state.separate, inputs := c.inputs, choices := nans,
                       text, same := shares[0]?, hidden := c.inputs.flatMap (·.hidden), recursive, itself }
    ((tree [] [] c.out).run ctx).run #[]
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
  let (trees, loops) ← readable (if plain then some name else none)
  let (trees, loops) ← if !(← getEnv).contains name || isItself trees then pure (trees, loops) else
    setEnv env
    recursive.set #[]
    readable none
  let R := results.type
  let some_ (ty x : Expr) := mkApp2 (mkConst ``Option.some [0]) ty x
  let ends := trees.all (·.ends)
  let type := if ends then R else mkApp (mkConst ``Option [0]) R
  let bodies ← (trees.zip cases).mapM fun (t, c) => do
    let body := readableInputs c.inputs t.v
    checkTextResult text body
    if nans.any (fun x => body.containsFVar x.fvarId!) ||
        c.inputs.any (fun i => i.cover.isSome && body.containsFVar i.raw.fvarId!) then
      throwError openReason (← getEnv) types body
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
  unless isItself trees do
    let rec split : List (DataTy × Expr) → List Given → MetaM Expr
      | [], ks => inCase ks.reverse (bodies[·]!)
      | (t, x) :: rest, ks => t.takeApart type x fun k => split rest (k :: ks)
    let body ← wholeStructs (← split (types.zip params).toList [])
    addDef name (← mkForallFVars (fuses ++ params) type) (← mkLambdaFVars (fuses ++ params) body)
  let helpers := loops.map (·.name) ++ (← recursive.get).filterMap (·.readable.getAppFn.constName?)
  let defined := helpers.foldl (init := #[name]) fun ns n => if ns.contains n then ns else ns.push n
  for n in defined do
    let value := (← getConstInfo n).value!
    if (value.find? fun e => e.isConst && isEncoding e.constName!).isSome then
      trace[julia.run] "a result without a readable form:{indentExpr value}"
      throwError "it works on the single bits of a number in a way that has no readable form yet, such as a shift by an amount that depends on an argument. \
        Write that part with arithmetic or comparisons"
  let E := mkApp2 (mkConst ``Except [0,0]) (mkConst ``JuliaError) results.ty.E
  let ok := mkApp2 (mkConst ``Except.ok [0,0]) (mkConst ``JuliaError) results.ty.E
  let value (xs : List Expr) : Expr := mkAppN (mkConst name) (fuses ++ xs)
  let claim (xs : List Expr) : Expr := if results.throws then if ends then some_ R (value xs) else value xs
    else if ends then some_ E (mkApp ok (value xs)) else mkAppN (mkConst ``Option.map [0,0]) #[R, E, ok, value xs]
  let config := settle (cases[0]!).config
  let session := mkApp (mkConst ``sessionHeap) world
  -- Integers and Booleans have one encoding. The theorem speaks about every Julia value that stands for another argument.
  let quantified (t : DataTy) : Bool := !(t matches .prim (.int _) | .prim .bool)
  let represents (t : DataTy) (x v : Expr) : MetaM Expr := do
    let .prim p := t | return mkApp (← representsE world emptyHeap t.E x) v
    return mkApp5 (mkConst ``JuliaPrim.represents) p.E (← synthInstance (mkApp (mkConst ``JuliaPrim) p.E)) world x v
  let single (t : DataTy) (x : Expr) : MetaM Expr :=
    return mkApp4 (mkConst ``JuliaPrim.val) t.E (← synthInstance (mkApp (mkConst ``JuliaPrim) t.E)) world x
  -- The claim about the arguments `xs` with the values `vs`, where `heap` is in memory if they have objects.
  let conclusion (config : Expr) (xs vs : List Expr) (heap : Expr) : MetaM Expr := do
    let args ← mkListLit (mkConst ``Val) vs
    let some effect := results.effect | return mkAppN (mkConst ``AgreesWith) #[results.ty.E, world, ← results.inst, config, f, args, claim xs]
    let arguments := (types.toList.zip (xs.zip vs)).zipIdx.filterMap fun ((ty, x, v), index) =>
      if ty.hasObjects then some { index, ty, x, v } else none
    return mkAppN (mkConst ``AgreesIn) #[results.ty.E, world, config, heap, f, args, claim xs, ← { results with arguments }.means effect]
  -- What the theorem supposes about the value `v` of the argument `x`, with `heap` in memory: more variables and a
  -- hypothesis. `next` gets them and the memory with the objects of `x`.
  let supposing {α : Type} (t : DataTy) (x v heap : Expr) (next : Array Expr → Expr → MetaM α) : MetaM α := do
    unless t.hasObjects do return ← withLocalDeclD `h (← represents t x v) fun h => next #[h] heap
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
    let h ← if let some effect := results.effect then do
        let means ← { results with arguments := c.arguments types }.means effect
        let args := #[results.ty.E, world, f, c.args, c.out, c.config, means, heap, result, run, same]
        pure (mkAppN (mkConst (if results.throws then ``agreesIn else ``agreesIn_ok)) args)
      else do
        let args := #[results.ty.E, world, ← results.inst, f, c.args, c.out, c.config, result, run, same]
        pure (mkAppN (mkConst (if results.throws then ``agrees else ``agrees_ok)) args)
    return mkApp2 (mkConst ``id [0]) (c.decoded (← conclusion config xs c.starts heap)) (settle h)
  -- With empty vectors on the shared memory, the run has to give the same function.
  let concludeShared (c : Case) : MetaM Expr := do
    let refuse {α : Type} (what : MessageData) : MetaM α := do
      trace[julia.run] "{c.base} differs: {what}"
      throwError sharedMemoryGap
    if let some effect := results.effect then
      unless ← c.fits world types effect do refuse "it changes or returns something else"
    if !results.throws && (outcomes c.out).any (·.getArg! 0 |>.isAppOf ``Outcome.threw) then refuse "it throws"
    let (t, loops) ← treeOf c none
    let found := readableInputs c.inputs (if t.ends then some_ R t.v else t.v)
    let names := defined ++ loops.map (·.name) ++ (← recursive.get).filterMap (·.readable.getAppFn.constName?)
    match ← sameAtEmpty? (← unfolded names (resultAt c)) (← unfolded names found) with
    | .error (x, y) => refuse m!"{x}\n{y}"
    | .ok h => conclude c (← mkAppM ``Same.at_empty #[c.decoded (asProof (← mkEq (resultAt c) found) h), t.h])
  let proofs ← (trees.zip cases).mapM fun (t, c) => do
    let proved := (c.known.flatMap (·.shares), ← conclude c t.h) ::
      (← c.shared.mapM fun c => return (c.known.flatMap (·.shares), ← concludeShared c)).toList
    let xs := (types.toList.zip c.known).map fun (t, k) => t.term k
    -- From the values that the arguments before number `i` start with to all values of the others.
    let rec go (earlier : Array Input) (chosen : List Given) (given : List Expr) (heap : Expr) : List (DataTy × Given) → MetaM Expr
      | [] => match proved.lookup (chosen.flatMap (·.shares)) with
        | some h => return h
        | none => throwError "a choice of vectors without a run"
      | (t, k) :: todo => do
        let next (earlier : Array Input) (k : Given) (v heap : Expr) := go earlier (chosen ++ [k]) (v :: given) heap todo
        let rest (v heap : Expr) := statement xs ((types.toList.zip xs).drop (chosen.length + 1)) (v :: given) heap
        if t.hasObjects then return ← t.coverPlaced world c.inputs earlier k heap rest next
        let known := earlier ++ c.inputs.filter (k.numbers.contains ·.param)
        let h ← next known k (← t.start world c.inputs k heap).1 heap
        if quantified t then t.cover world known earlier.size k (rest · heap) h else return h
    go #[] [] [] session (types.toList.zip c.known)
  -- For all arguments, then for all their values.
  let rec forAll (done : List Given) (xs : List Expr) : List (DataTy × Name) → MetaM Expr
    | [] => inCase done.reverse (proofs[·]!)
    | (t, n) :: rest => do
      let rec goal : List (DataTy × Name) → List Expr → MetaM Expr
        | [], xs => let xs := xs.reverse; statement xs (types.toList.zip xs) [] session
        | (t, n) :: rest, xs => withLocalDeclD n t.E fun x => do mkForallFVars #[x] (← goal rest (x :: xs))
      t.forAll n (fun x => goal rest (x :: xs)) fun k => forAll (k :: done) (t.term k :: xs) rest
  let all ← forAll [] [] (types.toList.zip names.toList)
  let general := name ++ `agreesWithNaNs
  -- Each argument is followed by its value.
  let rec order (todo : List (DataTy × Name)) (binders xs values : Array Expr) (given : List Expr) (heap : Expr) : MetaM (Expr × Expr) := do
    let (t, n) :: rest := todo
      | return (← mkForallFVars binders (← conclusion config xs.toList given.reverse heap), ← mkLambdaFVars binders (mkAppN (mkAppN all xs) values))
    withLocalDeclD n t.E fun x => do
      unless quantified t do return ← order rest (binders.push x) (xs.push x) values ((← single t x) :: given) heap
      withLocalDeclD `v (mkConst ``Val) fun v => supposing t x v heap fun more heap => do
        order rest (binders ++ #[x, v] ++ more) (xs.push x) (values.push v ++ more) (v :: given) heap
  let (statement, h) ← order (types.toList.zip names.toList) #[] #[] #[] [] session
  let choices := #[choice, negative, fused] ++ shares ++ texts
  addDecl (.thmDecl { name := general, levelParams := [], type := ← mkForallFVars choices statement,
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
  addDecl (.thmDecl { name := name ++ `agrees, levelParams := [], type := ← mkForallFVars (fuses ++ shares ++ texts) ordinary,
                      value := ← mkLambdaFVars (fuses ++ shares ++ texts) specialized })
  return results.effect

/-- `defineWith` for arguments of the given types. The declared ones can have universe levels that are not known yet. -/
def defineFunction (name : Name) (params : Array Expr) (world f : Expr) (maxSteps : Nat) : MetaM (Option Effect) := do
  let declared ← params.mapM fun x => do
    let type ← inferType x
    let some t ← DataTy.of? type world | throwError "`{type}` does not stand for a Julia type"
    return (((← getLCtx).get! x.fvarId!).userName, t.E)
  withLocalDeclsDND declared fun params => defineWith name params world f maxSteps

end J2L.Import
