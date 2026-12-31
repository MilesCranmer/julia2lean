import Julia2Lean.Import.Readable
import Julia2Lean.Import.Calls

/-!
# From a run to a function and its theorem

A run (`Execute.lean`) is a tree of undecided comparisons, loops, calls and outcomes. This file
writes the same tree as a readable Lean function `f`, and proves `f.agrees`.
-/

/-- `throw e` and `.error e` are the same. -/
@[simp] theorem JuliaError.throw_eq_error {α : Type} (e : JuliaError) : (throw e : Except JuliaError α) = .error e := rfl

namespace J2L.Import

open Lean Meta

/-- The kinds of values that a method can return (`JuliaReturn`). -/
inductive ResultTy where
  | prim (t : Ty)
  | nothing
  | string
  | symbol
  | tuple (first second : ResultTy) (rest : List ResultTy)
  deriving Inhabited

partial def ResultTy.E : ResultTy → Expr
  | .prim t => t.E
  | .nothing => mkConst ``Unit
  | .string => mkConst ``String
  | .symbol => mkConst ``JuliaSymbol
  | .tuple a b rest => prodTy ((a :: b :: rest).map E)

/-- The type's name in Julia. -/
partial def ResultTy.julia : ResultTy → String
  | .prim (.int p) => p.name
  | .prim .float64 => "Float64"
  | .prim .float32 => "Float32"
  | .prim .bool => "Bool"
  | .prim .count => "Int64"
  | .nothing => "Nothing"
  | .string => "String"
  | .symbol => "Symbol"
  | .tuple a b rest => s!"Tuple\{{", ".intercalate ((a :: b :: rest).map julia)}}"

/-- What the leaves of the tree hold. -/
structure Results where
  world : Expr
  /-- The type of the values returned. -/
  ty : ResultTy
  /-- Some path throws. -/
  throws : Bool

def Results.type (r : Results) : Expr :=
  if r.throws then mkApp2 (mkConst ``Except [0,0]) (mkConst ``JuliaError) r.ty.E else r.ty.E

def Results.inst (r : Results) : MetaM Expr := synthInstance (mkApp (mkConst ``JuliaReturn) r.ty.E)

/-- `Results.type → Outcome → Prop` -/
def Results.ends (r : Results) : MetaM Expr := do
  return mkApp3 (mkConst (if r.throws then ``Ends else ``Returns)) r.ty.E (← r.inst) r.world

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

/-- The text of a Julia string, given by its bytes. -/
def stringOf (bytes : Expr) : MetaM String := do
  let some (_, bytes) := bytes.listLit? | throwError "it returns a string that is not fixed"
  let bytes ← bytes.mapM fun b => do
    let some b := (← kw (mkApp (mkConst ``UInt8.toNat) b)).rawNatLit? | throwError "it returns a string that is not fixed"
    return b.toUInt8
  let some s := String.fromUTF8? ⟨bytes.toArray⟩ | throwError "it returns a string that is not valid UTF-8"
  return s

/-- The Julia value `v` as a readable `x`, with a proof of `JuliaReturn.represents world x v`. -/
partial def ResultTy.read (world : Expr) (facts : Facts) (ty : ResultTy) (v : Expr) : MetaM (Expr × Expr) := do
  match ty with
  | .prim t =>
    let (x, h) ← lift t facts v.appArg!
    let h ← match t with
      | .float64 | .float32 => mkAppM ``And.intro #[← mkEqRefl v.getAppArgs[0]!, h]
      | _ => mkCongrArg v.appFn! h
    return (x, h)
  | .nothing => return (mkConst ``Unit.unit, ← mkEqRefl v)
  | .string => return (mkStrLit (← stringOf v.appArg!), ← mkEqRefl v)
  | .symbol =>
    let found ← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``World.symbols) world, v.appArg!]
    let some name ← evalString? found | throwError "it returns an unknown symbol"
    let motive ← withLocalDeclD `id (mkConst ``Nat) fun id => do
      mkLambdaFVars #[id] (mkAnd (← mkEq v (mkApp v.appFn! id)) (← mkEq (found.replace fun e => if e == v.appArg! then some id else none) (← mkAppM ``Option.some #[mkStrLit name])))
    let h ← mkAppM ``And.intro #[← mkEqRefl v, ← mkEqRefl (← mkAppM ``Option.some #[mkStrLit name])]
    return (mkApp (mkConst ``JuliaSymbol.mk) (mkStrLit name), mkApp4 (mkConst ``Exists.intro [1]) (mkConst ``Nat) motive v.appArg! h)
  | .tuple a b rest =>
    let some (_, vs) := v.appArg!.listLit? | throwError "it returns a tuple of unknown length"
    let tys := a :: b :: rest
    let elements ← (tys.zip vs).mapM fun (ty, v) => return (ty.E, ← ty.read world facts v)
    let hs := elements.map (·.2.2)
    let h ← hs.dropLast.foldrM (fun h all => mkAppM ``And.intro #[h, all]) hs.getLast!
    return (tupleE (elements.map fun (t, x, _) => (t, x)), ← mkAppM ``And.intro #[← mkEqRefl v.getAppArgs[0]!, h])

/-- An outcome as a readable result `z`, with a proof of `ends z o`. -/
def Results.leaf (r : Results) (facts : Facts) (o : Expr) : MetaM (Expr × Expr) := do
  let done (z h : Expr) : MetaM (Expr × Expr) :=
    return (z, mkApp2 (mkConst ``id [0]) (mkApp2 (← r.ends) z o) h)
  match o.getAppFnArgs with
  | (``Outcome.returned, #[v]) =>
    let (x, represents) ← r.ty.read r.world facts v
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

/-- The machine gets arbitrary bits, including noncanonical NaNs. Only their
decoded value may occur in the readable function. -/
structure Input where
  param : Expr
  raw : Expr
  value : Expr
  decoded : Expr
  cover : Option Name

def readableInputs (inputs : Array Input) (e : Expr) : Expr :=
  inputs.foldl (init := e) fun e i =>
    if i.cover.isNone then e else e.replace fun a => if a == i.decoded then some i.param else none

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

/-- Why `value`, a result in the interpreter's terms, is not a function of the arguments. -/
def openReason (value : Expr) : String :=
  if (value.find? (·.isConstOf ``readLE)).isSome then
    "it reads memory as another type than the one that was written there, which has no readable form yet"
  else nanReason

structure Ctx where
  results : Results
  base : Name
  found : Array LoopInfo
  calls : Array CallInfo
  inputs : Array Input
  choices : Array Expr
  /-- Whether two different allocations have the same address, if the run asks that. -/
  same : Option Expr := none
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

/-- The relation between `Z` and `T ⊕ Outcome`. -/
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

/-- Which of a loop's variables `xs` decide something: a comparison, a result, an outer
loop's variables, or another variable that does. -/
partial def liveVariables (xs : Array Expr) (body : Expr) : Array Nat := Id.run do
  let (uses, arrivals) := split body
  let mut live := (Array.range xs.size).filter fun i => uses.any (·.containsFVar xs[i]!.fvarId!)
  repeat
    let new := (Array.range xs.size).filter fun i => !live.contains i &&
      arrivals.any fun vals => live.any fun j => (vals[j]!).containsFVar xs[i]!.fvarId!
    if new.isEmpty then break
    live := live ++ new
  return live.qsort (· < ·)
where
  /-- What the body looks at, and the new values of the variables on each way to the next pass. -/
  split (e : Expr) : List Expr × List (List Expr) :=
    match e.getAppFnArgs with
    | (``ite, #[_, q, _, a, b]) =>
      let (ua, aa) := split a
      let (ub, ab) := split b
      (q :: ua ++ ub, aa ++ ab)
    | (``Option.some, #[_, r]) => match r.getAppFnArgs with
      | (``Sum.inl, #[_, _, v]) => match v.getAppFnArgs with
        | (``Sum.inl, #[_, _, x]) => ([], [untuple xs.size x])
        | _ => ([v], [])
      | _ => ([r], [])
    | (``after, #[_, _, r, next]) =>
      (nexts next).foldl (init := ([r], [])) fun (us, as) k => let (u, a) := split k; (us ++ u, as ++ a)
    -- An inner loop: all it reads counts as looked at.
    | _ => ([e], [])

/-- `decide q` as a Boolean on typed numbers. -/
theorem decide_congr' {q q' : Prop} [Decidable q] [Decidable q'] (h : q ↔ q') : decide q = decide q' := decide_eq_decide.mpr h

/-- What the loop variable `x` of the machine holds: a payload, or already a `Bool`. -/
def Ty.load (t : Ty) (x : Expr) : Expr :=
  match t with
  | .int p => p.ofBV x
  | .float64 => mkApp (mkConst ``read64) x
  | .float32 => mkApp (mkConst ``read32) x
  | .bool | .count => x

/-- The machine's loop variable `e` as a readable value `y`, with a proof of `t.load e = y`. -/
def readVariable (t : Ty) (facts : Facts) (e : Expr) : MetaM (Expr × Expr) := do
  match t with
  | .float64 | .float32 | .count => lift t facts e
  | .int p =>
    let (y, h) ← lift t facts e
    return (y, ← castEq (p.ofBV e) y (← mkCongrArg (mkConst (p.type ++ `ofBitVec)) h))
  | .bool =>
    let (``Decidable.decide, #[q, inst]) := e.getAppFnArgs | return (e, ← mkEqRefl e)
    let (q', h) ← liftCond facts q
    let inst' ← synthInstance (mkApp (mkConst ``Decidable) q')
    return (mkApp2 (mkConst ``Decidable.decide) q' inst', ← mkAppOptM ``decide_congr' #[some q, some q', some inst, some inst', some h])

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
    let some (i, x) := onlyEnd? (mkApp2 (mkConst ``Option.some [0]) o.T (mkApp3 (mkConst ``Sum.inl [0,0]) o.T outcomeTy t))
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
def afterPass {X T : Type} (body : X → Option ((X ⊕ T) ⊕ Outcome)) : Option ((X ⊕ T) ⊕ Outcome) → Option (T ⊕ Outcome)
  | none => none
  | some (.inl (.inl x)) => loop body x
  | some (.inl (.inr t)) => some (.inl t)
  | some (.inr o) => some (.inr o)

theorem loop_eq_afterPass {X T : Type} (body : X → Option ((X ⊕ T) ⊕ Outcome)) (x : X) :
    loop body x = afterPass body (body x) := by
  rw [loop]; cases body x with
  | none => rfl
  | some r => rcases r with (_ | _) | _ <;> rfl

theorem afterPass_ite {X T : Type} (body : X → Option ((X ⊕ T) ⊕ Outcome)) (q : Prop) [Decidable q] {a b : Option ((X ⊕ T) ⊕ Outcome)}
    {a' b' : Option (T ⊕ Outcome)} (ha : afterPass body a = a') (hb : afterPass body b = b') :
    afterPass body (if q then a else b) = if q then a' else b' := by subst ha hb; split <;> rfl

theorem afterPass_true {X T : Type} (body : X → Option ((X ⊕ T) ⊕ Outcome)) (q : Prop) [Decidable q] {a b : Option ((X ⊕ T) ⊕ Outcome)}
    {a' : Option (T ⊕ Outcome)} (hq : decide q = true) (ha : afterPass body a = a') : afterPass body (if q then a else b) = a' := by
  rw [ite_eq_left (of_decide_eq_true hq)]; exact ha

theorem afterPass_false {X T : Type} (body : X → Option ((X ⊕ T) ⊕ Outcome)) (q : Prop) [Decidable q] {a b : Option ((X ⊕ T) ⊕ Outcome)}
    {b' : Option (T ⊕ Outcome)} (hq : decide q = false) (hb : afterPass body b = b') : afterPass body (if q then a else b) = b' := by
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
    let ty := mkApp (mkConst ``Option [0]) (sumE T outcomeTy)
    return some (mkAppN (mkConst ``ite [1]) #[ty, q, inst, a', b'], mkAppN (mkConst ``afterPass_ite) #[X, T, body, q, inst, a, b, a', b', ha, hb])
  | (``Option.some, #[_, r]) =>
    let done (r : Expr) : MetaM (Option (Expr × Expr)) := do
      let e' := mkApp2 (mkConst ``Option.some [0]) (sumE T outcomeTy) r
      return some (e', ← castEq after e' (← mkEqRefl e'))
    match r.getAppFnArgs with
    | (``Sum.inr, #[_, _, o]) => done (mkApp3 (mkConst ``Sum.inr [0,0]) T outcomeTy o)
    | (``Sum.inl, #[_, _, v]) => match v.getAppFnArgs with
      | (``Sum.inr, #[_, _, t]) => done (mkApp3 (mkConst ``Sum.inl [0,0]) T outcomeTy t)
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

partial def componentTypes (n : Nat) (X : Expr) : List Expr :=
  if n == 0 then [] else if n == 1 then [X] else match X.getAppFnArgs with
    | (``Prod, #[a, b]) => a :: componentTypes (n - 1) b
    | _ => [X]

/-- The Julia name of the type `tag`. -/
def typeName (world tag : Expr) : MetaM String := do
  let (``JType.dt, #[_, _]) := tag.getAppFnArgs | return "another type"
  let v := mkApp2 (mkConst ``Val.struct_) tag (mkApp (mkConst ``List.nil [0]) (mkConst ``Val))
  return ((← evalString? (mkApp2 (mkConst ``typeNameOf) world v)).getD "another type").replace "Core." ""

/-- How the ends of the call `info` read, where the machine has the type `T` for them. -/
partial def returnsOf (info : CallInfo) (T : Expr) : BuildM CallResults := do
  let world := (← read).results.world
  let ways ← info.rets.mapM fun (types, thrown?) => do
    let error? ← thrown?.mapM fun e => do
      let some name ← evalString? (mkApp2 (mkConst ``typeNameOf) world e) | throwError "it throws a mutable object"
      pure (errorE name)
    let tys ← if error?.isSome then pure #[] else types.mapM fun type => do
      let some ty ← tyFor? world type | throwError "`{info.name}`, which it calls, returns a value of type {← typeName world type}"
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

/-- The readable variables `ys` for the machine's `xs`: bytes for integers, and the machine's own bits for floats. -/
def machineVariables (tys : Array Ty) (ys xs : Array Expr) : Array Expr :=
  tys.mapIdx fun i ty => match ty with | .int p => p.toBV ys[i]! | .bool | .count => ys[i]! | .float64 | .float32 => xs[i]!

/-- `v` with `ys` in the place of the decoded floats among `xs`. -/
def readFloats (tys : Array Ty) (ys xs : Array Expr) (v : Expr) : Expr :=
  (tys.zip (ys.zip xs)).foldl (init := v) fun v (ty, y, x) => match ty with
    | .float64 | .float32 => v.replace fun a => if a == ty.load x then some y else none
    | _ => v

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
    if (← read).same.any (q.containsFVar ·.fvarId!) then
      let x ← tree facts levels a
      let y ← tree facts levels b
      unless x.ends == y.ends && x.v == y.v do throwError addressChoiceGap
      let v := if x.ends then mkApp2 (mkConst ``Option.some [0]) Z x.v else x.v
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
  machineType (levels : List Level) : BuildM Expr := return sumE (← headType levels) outcomeTy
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
    return liveVariables xs (← reduceProjections (body.beta #[tupleE (types.zip xs.toList)]))
  let tys ← live.mapM fun i => do
    let some ty ← tyFor? (← read).results.world info.types[i]! | throwError "a loop variable is not a number:{indentExpr info.types[i]!}"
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
        vars.set! i (match ty with | .int p => p.toBV y | .bool | .count => y | .float64 | .float32 => xs[i]!)
      let t ← tree facts (level :: levels) (← reduceProjections (body.beta #[tupleE (types.zip vars.toList)]))
      -- A raw NaN payload need not round-trip through Lean's Float. Abstract only
      -- its decoded value, keeping the proof quantified over every raw payload.
      let value := (live.zip (tys.zip ys)).foldl (init := t.v) fun v (i, ty, y) =>
        match ty with
        | .float64 | .float32 =>
          let decoded := ty.load xs[i]!
          v.replace fun a => if a == decoded then some y else none
        | _ => v
      return (t.ends, ← mkLambdaFVars ys value, ← mkLambdaFVars (ys ++ xs) t.h)
  -- The step takes the values it uses from outside the loop as parameters.
  let ctx ← read
  let value := readableInputs ctx.inputs value
  if ctx.choices.any (fun x => value.containsFVar x.fvarId!) ||
      ctx.inputs.any (fun i => i.cover.isSome && value.containsFVar i.raw.fvarId!) then
    throwError openReason value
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
    let goal := mkAppN (mkConst ``Same) #[stepTy, sumE (mkApp2 (mkConst ``Sum [0,0]) X T) outcomeTy, ← relation (level :: levels), body.beta #[x],
      if ends then mkApp2 (mkConst ``Option.some [0]) stepTy v else v]
    mkLambdaFVars #[x] (mkApp2 (mkConst ``id [0]) goal h)
  let (y₀, hy) ← readTuple facts level x₀
  let hy ← castEq (π.beta #[x₀]) y₀ hy
  let combinator := if ends then ``whileLoop else ``whileLoop?
  let before ← do
    let some init := live.mapM fun i => info.init[i]! | pure none
    if init.any fun e => e.hasAnyFVar fun f => !lctx.contains f then pure none else
    let some init := (init.zip tys).mapM fun (e, ty) => (match ty with | .bool => loadedBool? e | _ => some e) | pure none
    let ys ← (init.zip tys).mapM fun (e, ty) => return (← readVariable ty facts e).1
    pure (some (tupleE (leanTys.zip ys.toList)))
  modify (·.set! number { name, step, combinator, Y, before := if ends then before else none })
  return { ends := false, v := mkApp4 (mkConst combinator) Y Z step y₀
           h := mkAppN (mkConst (if ends then ``Same.loop else ``Same.loop?)) #[X, Y, Z, T, rel, π, body, step, hstep, x₀, y₀, hy] }
/-- A readable version of what a call does, `r`. -/
partial def callTree (facts : Facts) (info : CallInfo) (o : CallResults) (r : Expr) : BuildM Tree := do
  let ctx ← read
  let call (readable h : Expr) (level : Level) (x : Expr) : BuildM Tree := do
    let (y, hy) ← readTuple facts level x
    let f' ← withLocalDeclD `y level.Y fun y => do mkLambdaFVars #[y] (mkAppN readable (projections (level.tys.map Ty.E).toList y).toArray)
    let relC := mkApp3 (mkConst ``AtReturn) o.T o.Z o.read
    let h := mkAppN (mkConst ``Same.at_) #[level.X, level.Y, o.Z, sumE o.T outcomeTy, relC, level.π, r.appFn!, f', h, x, y, ← castEq (level.π.beta #[x]) y hy]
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
  let machine := sumE o.T outcomeTy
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
          tree [] [] (← reduceProjections (body.beta #[self, start]))
        let value := if t.ends then mkApp2 (mkConst ``Option.some [0]) o.Z t.v else t.v
        return (← mkLambdaFVars (#[self'] ++ ys) (readFloats tys ys xs value), ← mkLambdaFVars (#[self, self', h] ++ ys ++ xs) t.h)
  if ctx.choices.any (fun x => value.containsFVar x.fvarId!) || ctx.inputs.any (fun i => i.cover.isSome && value.containsFVar i.raw.fvarId!) then
    throwError nanReason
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
  let machine := sumE (← headType levels) outcomeTy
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
      if xs.any fun x => v.containsFVar x.fvarId! then throwError if error?.isSome then "it looks into an exception" else nanReason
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

/-- The outcomes at the leaves of a run's result. -/
partial def outcomes (e : Expr) (found : Array Expr := #[]) : Array Expr :=
  match e.getAppFnArgs with
  | (``ite, #[_, _, _, a, b]) => outcomes b (outcomes a found)
  | (``Option.some, #[_, r]) => match r.getAppFnArgs with
    | (``Sum.inr, #[_, _, o]) => found.push o
    | _ => found
  | (``loop, #[_, _, body, _]) => outcomes body.consumeMData.getLambdaBody found
  | (``after, #[_, _, _, next]) => (nexts next).foldl (init := found) fun found k => outcomes k found
  | _ => found

/-- What kind of value `v` is, if a method can return it. -/
partial def resultTy (world v : Expr) : MetaM ResultTy := do
  let supported := "Only integers of up to 64 bits, `Bool`, `Float64`, `Float32`, `nothing`, fixed strings, symbols and tuples of these are supported"
  let is (tag : Expr) (field : Name) : MetaM Bool := do
    let (``JType.dt, #[k, _]) := tag.getAppFnArgs | return false
    return (Kernel.isDefEq (← getEnv) (← getLCtx) k (mkApp (mkConst field) (mkApp (mkConst ``World.wk) world))) matches .ok true
  match v.getAppFnArgs with
  | (``Val.bits, #[tag, _, _]) =>
    let some ty ← tyFor? world tag | throwError "it returns a value of type `{← typeName world tag}`. {supported}"
    return .prim ty
  | (``Val.struct_, #[tag, vs]) =>
    if ← is tag ``WellKnown.nothing then return .nothing
    unless ← is tag ``WellKnown.tuple do throwError "it returns a value of type `{← typeName world tag}`. {supported}"
    let some (_, vs) := vs.listLit? | throwError "it returns a tuple of unknown length"
    match ← vs.mapM (resultTy world) with
    | a :: b :: rest =>
      if (b :: rest).getLast! matches .tuple .. then
        throwError "it returns a tuple that ends in a tuple, which is not supported. Put the inner tuple first or return one flat tuple"
      return .tuple a b rest
    | _ => throwError "it returns a tuple with fewer than two elements, which is not supported. Return the element itself"
  | (``Val.str, _) => return .string
  | (``Val.sym, _) => return .symbol
  | (``Val.obj, _) => throwError "it returns an object from memory, such as an array or a string made at run time. {supported}"
  | _ => throwError "it returns a type, a function or another value that is not supported. {supported}"

def resultsOf (world out : Expr) : MetaM Results := do
  let outs := outcomes out
  let mut tys : Array ResultTy := #[]
  for o in outs do
    if let (``Outcome.returned, #[v]) := o.getAppFnArgs then
      let ty ← resultTy world v
      unless tys.any (·.E == ty.E) do tys := tys.push ty
  let some ty := tys[0]? | throwError "it never returns a value"
  if tys.size > 1 then
    throwError "it returns different types on different paths: {", ".intercalate (tys.map fun t => t.julia).toList}. Return the same type on every path"
  return { world, ty, throws := outs.any (·.isAppOf ``Outcome.threw) }

/-- Constants that only make sense inside the interpreter. -/
def isEncoding (n : Name) : Bool :=
  n.getPrefix == ``BitVec || n.getPrefix == ``Val || n.getPrefix == ``JType || n.getString! ∈ ["toBitVec", "ofBitVec", "toNat"]

/-- Turn the theorem about raw bits into one about every Julia representative
of each readable argument. Integer and Boolean arguments have a unique encoding. -/
def coverInputs (w : Expr) (inputs : Array Input) (type h : Expr) : MetaM (Expr × Expr) := do
  let mut type := type
  let mut h := h
  for i in inputs.reverse do
    h ← mkLambdaFVars #[i.raw] h
    if let some cover := i.cover then
      let motive ← withLocalDeclD `v (mkConst ``Val) fun v => do
        let p := type.replace fun a =>
          if a == i.value then some v else if a == i.decoded then some i.param else none
        mkLambdaFVars #[i.param, v] p
      h := mkApp3 (mkConst cover) w motive h
      type ← Core.betaReduce (← inferType h)
    else type ← mkForallFVars #[i.param] type
  return (type, h)

/-- Define `name` and prove its agreement for all choices of NaNs and all choices for each `muladd`. Then specialize
that proof to the interpreter's own choices. A function that calls `muladd` keeps the choice as its argument `fused`. -/
def defineFunction (name : Name) (params : Array Expr) (world f : Expr) (maxSteps : Nat) : MetaM (Array Name) := do
  let decls : Array (Name × Expr) ← params.mapM fun x => do
    let ty ← inferType x
    let raw := if ty.isConstOf ``Float then mkApp (mkConst ``BitVec) (mkNatLit 64)
      else if ty.isConstOf ``Float32 then mkApp (mkConst ``BitVec) (mkNatLit 32) else ty
    return (((← getLCtx).get! x.fvarId!).userName, raw)
  let free (n other : Name) := if decls.any (·.1 == n) then other else n
  let sameTy ← mkArrow (mkConst ``Location) (← mkArrow (mkConst ``Location) (mkConst ``Bool))
  let choices := #[(`choice, mkConst ``NaNChoice), (`negative, mkConst ``Bool),
    (free `fused `muladdFused, ← mkArrow (mkConst ``Nat) (mkConst ``Bool)),
    -- Whether pointers into two allocations are equal: open until the run asks.
    (`same?, mkApp (mkConst ``Option [0]) sameTy), (free `same `sameAddress, sameTy)]
  withLocalDeclsDND (choices ++ decls) fun xs => do
    let choices := xs.extract 0 5
    let inputs ← params.mapIdxM fun j x => do
      let ty ← inferType x
      let v := mkApp4 (mkConst ``JuliaPrim.val) ty (← synthInstance (mkApp (mkConst ``JuliaPrim) ty)) world x
      unless ty.isConstOf ``Float || ty.isConstOf ``Float32 do
        return ({ param := x, raw := x, value := v, decoded := x, cover := none } : Input)
      let wide := ty.isConstOf ``Float
      let raw := xs[j+5]!
      return { param := x, raw, value := mkApp (← kw v).appFn! raw,
               decoded := mkApp (mkConst (if wide then ``read64 else ``read32)) raw,
               cover := some (if wide then ``allFloat64 else ``allFloat32) }
    defineRaw inputs choices (mkAppN (mkConst ``withChoices) (#[world] ++ choices.extract 0 4))
where
 defineRaw (inputs : Array Input) (choices : Array Expr) (config : Expr) : MetaM (Array Name) := do
  let args ← mkListLit (mkConst ``Val) (inputs.toList.map (·.value))
  let proof := name ++ `_run
  let raw := choices ++ inputs.map (·.raw)
  let #[choice, negative, fused, same?, same] := choices | throwError "unexpected choices"
  let sameTy ← inferType same
  let (r, st, config) ← execute proof raw world config f args maxSteps (some (same?, ← mkSome sameTy same))
  let results ← resultsOf world r.out
  let recursive ← IO.mkRef #[]
  let nans := #[choice, negative]
  let shares := if st.needsLater then #[same] else #[]
  -- What the run did not ask gets the interpreter's answer.
  let never := mkConst ``neverSame
  let settle (e : Expr) : MetaM Expr := return (e.replaceFVar same? (← mkNone sameTy)).replaceFVar same (shares[0]?.getD never)
  let ctx : Ctx := { results, base := name, found := st.found, calls := st.called, inputs, choices := nans, same := shares[0]?, recursive }
  let readable (itself : Option Name) : MetaM (Tree × Array Loop) := ((tree [] [] r.out).run { ctx with itself }).run #[]
  -- A method that calls itself is the recursive function, if it hands its arguments on as they are.
  let env ← getEnv
  let isItself (t : Tree) : Bool := t.v == mkAppN (mkConst name) (inputs.map (·.decoded))
  let (t, loops) ← readable (some name)
  let (t, loops) ← if !(← getEnv).contains name || isItself t then pure (t, loops) else
    setEnv env
    recursive.set #[]
    readable none
  let R := results.type
  let type := if t.ends then R else mkApp (mkConst ``Option [0]) R
  let body := readableInputs inputs t.v
  if nans.any (fun x => body.containsFVar x.fvarId!) ||
      inputs.any (fun i => i.cover.isSome && body.containsFVar i.raw.fvarId!) then
    throwError openReason body
  if body.containsFVar same.fvarId! then throwError addressChoiceGap
  let fuses := if body.containsFVar fused.fvarId! then #[fused] else #[]
  unless isItself t do addDef name (← mkForallFVars (fuses ++ params) type) (← mkLambdaFVars (fuses ++ params) body)
  let helpers := loops.map (·.name) ++ (← recursive.get).filterMap (·.readable.getAppFn.constName?)
  let defined := helpers.foldl (init := #[name]) fun ns n => if ns.contains n then ns else ns.push n
  for n in defined do
    let value := (← getConstInfo n).value!
    if (value.find? fun e => e.isConst && isEncoding e.constName!).isSome then
      throwError "its result has no readable form yet. In the interpreter's terms, it is{indentExpr value}"
  let run := mkAppN (mkConst proof) raw
  let value := mkAppN (mkConst name) (fuses ++ inputs.map (·.decoded))
  let inst ← results.inst
  let some_ (ty x : Expr) := mkApp2 (mkConst ``Option.some [0]) ty x
  let result := if t.ends then some_ R value else value
  let h := mkAppN (mkConst (if results.throws then ``agrees else ``agrees_ok))
    #[results.ty.E, inst, world, f, args, r.out, config, result, run, t.h]
  let E := mkApp2 (mkConst ``Except [0,0]) (mkConst ``JuliaError) results.ty.E
  let ok := mkApp2 (mkConst ``Except.ok [0,0]) (mkConst ``JuliaError) results.ty.E
  let claim := if results.throws then result else if t.ends then some_ E (mkApp ok value) else
    mkAppN (mkConst ``Option.map [0,0]) #[R, E, ok, value]
  let statement := mkAppN (mkConst ``AgreesWith) #[results.ty.E, inst, world, config, f, args, claim]
  let (statement, h) ← coverInputs world inputs statement (mkApp2 (mkConst ``id [0]) statement h)
  let general := name ++ `agreesWithNaNs
  let choices := #[choice, negative, fused] ++ shares
  let statement ← settle statement
  addDecl (.thmDecl { name := general, levelParams := [], type := ← mkForallFVars choices statement,
                      value := ← mkLambdaFVars choices (← settle h) })
  let cfg := mkApp (mkConst ``Config.forWorld) world
  let ordinary := statement.replace fun e => match e.getAppFnArgs with
    | (``AgreesWith, #[ty, inst, w, _, f, args, result]) => some <| if fuses.isEmpty && shares.isEmpty
      then mkAppN (mkConst ``Agrees) #[ty, inst, w, f, args, result]
      else
        let cfg := if fuses.isEmpty then cfg else mkApp2 (mkConst ``Config.fusing) w fused
        mkAppN (mkConst ``AgreesWith) #[ty, inst, w, shares.foldl (mkApp2 (mkConst ``Config.sharing)) cfg, f, args, result]
    | _ => none
  let specialized := mkAppN (mkConst general) (#[mkApp (mkConst ``Config.nanChoice) cfg,
    mkApp (mkConst ``Config.negativeDefaultNaN) cfg, fuses[0]?.getD (mkApp (mkConst ``defaultFused) world)] ++ shares)
  addDecl (.thmDecl { name := name ++ `agrees, levelParams := [], type := ← mkForallFVars (fuses ++ shares) ordinary,
                      value := ← mkLambdaFVars (fuses ++ shares) specialized })
  return defined

end J2L.Import
