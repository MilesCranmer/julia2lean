import Julia2Lean.Import.View
import Julia2Lean.Import.Dispatch
import Julia2Lean.Import.Function
import Lean.Elab.PreDefinition.Main

/-!
# One theorem per method

`summarize` runs a call of a method on unknown arguments, an unknown heap and an unknown rest
of the stack, and proves what the call does, as a Lean function of the arguments. An argument
with a view (`View.lean`) is an unknown Julia value that stands for the Lean value `t`:

* when the machine tests, dispatches on or reads something that depends on `t`, the run splits on
  `t`'s constructor;
* a call of the method itself on parts of `t` is closed by the induction hypothesis;
* any other call uses the theorem of the method it calls, which is proved the first time.
* a loop that splits on parts of `t` from pass to pass gets a theorem too, about the method's frame at the
  place of the split. The next pass is closed by its induction hypothesis.

A method can return a number, `nothing`, an immutable value or a value with a view, and it can
allocate. It can also change the object that is its only argument with a view, if it then returns
`nothing`; the theorem assumes that no two parts of that object are the same object.

As in `Execute.lean`, the program here is not trusted: the kernel checks each step.
-/

namespace J2L.Import.Summarize

open Lean Meta Elab

/-! ## What a call returns -/

inductive Returned where
  | number (ty : Ty)
  /-- A value given exactly, in the interpreter's terms. -/
  | raw
  | nothing
  | object (view : View)
  /-- `nothing`, after changing the object that was its argument. -/
  | update (view : View)
  /-- `result`, after changing the object that was its argument, which can have other parts then. Without a `result`, the
  call returns that object itself. -/
  | change (view : View) (result : Option Returned)
  deriving Inhabited

/-- Does the call change the object that was its argument? -/
def Returned.changes : Returned → Bool
  | .update _ | .change .. => true
  | _ => false

structure Outcomes where
  returned : Returned
  throws : Bool := false
  /-- The call allocates: the heap it leaves is the one it got, with more objects. -/
  allocates : Bool := false
  /-- At most how many objects, if that does not depend on the arguments. -/
  count : Option Nat := some 0
  /-- The call allocates memory for arrays: it needs a tidy heap with room for this many objects. -/
  memory : Option Nat := none
  deriving Inhabited

partial def Returned.type : Returned → Expr
  | .number ty => ty.E
  | .raw => mkConst ``Val
  | .nothing => mkConst ``Unit
  | .object v | .update v | .change v none | .change v (some .nothing) => v.type
  | .change v (some r) => mkApp2 (mkConst ``Prod [0, 0]) r.type v.type

/-- The value that a method changes, and the addresses of all its parts. -/
abbrev Own := Expr × Expr

partial def Returned.same : Returned → Returned → Bool
  | .number s, .number t => s.E == t.E
  | .raw, .raw | .nothing, .nothing => true
  | .object v, .object u | .update v, .update u | .change v none, .change u none => v == u
  | .change v (some r), .change u (some q) => v == u && r.same q
  | _, _ => false

def heapSize (heap : Expr) : Expr := mkApp2 (mkConst ``Array.size [0]) objectTy heap

/-- `Heap → Val → type → Prop`, for a call that starts on `heap`. -/
partial def Returned.relation (world heap : Expr) (own : Option Own) : Returned → MetaM Expr
  | .number ty => return mkApp3 (mkConst ``IsPrim) world ty.E (← synthInstance (mkApp (mkConst ``JuliaPrim) ty.E))
  | .raw => return mkConst ``IsVal
  | .nothing => return mkApp (mkConst ``IsNothing) world
  | .object v => return mkConst v.at_
  | .update v => do
    let some (a, parts) := own | throwError "it changes an unknown object"
    return mkAppN (mkConst ``IsUpdate) #[world, v.type, mkConst v.owns, a, parts]
  | .change v result => do
    let some (a, parts) := own | throwError "it changes an unknown object"
    let returns (r : Expr) := mkAppN (mkConst ``IsChanged) #[v.type, mkConst v.owns, r, a, parts, heapSize heap]
    match result with
    | none => return returns a
    | some .nothing => return returns (mkApp (mkConst ``nothingVal) world)
    | some r => return mkAppN (mkConst ``IsChange) #[r.type, v.type, ← r.relation world heap own, mkConst v.owns, a, parts, heapSize heap]

def Outcomes.type (o : Outcomes) : Expr :=
  if o.throws then mkApp2 (mkConst ``Except [0, 0]) (mkConst ``JuliaError) o.returned.type else o.returned.type

def grownE (world h h' : Expr) : Expr := mkApp3 (mkConst ``Heap.Grown) world h h'
def tidyE (world heap : Expr) : Expr := mkApp2 (mkConst ``Heap.Tidy) world heap
def natLe (a b : Expr) : Expr := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) a b
def natAdd (a b : Expr) : Expr := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
  (mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat)) a b
/-- `heap.size + n < 2 ^ 21`: the model's address space holds 2 ^ 21 objects. -/
def roomE (heap : Expr) (n : Nat) : MetaM Expr := do
  mkAppM ``LT.lt #[natAdd (heapSize heap) (mkNatLit n), ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 21]]

/-- What the call that starts on `heap` leaves: `Heap → Prop`. -/
def Outcomes.leaves (o : Outcomes) (world heap : Expr) (own : Option Own) : Expr :=
  if let (true, some (_, parts)) := (o.returned.changes, own) then
    let relation := if o.returned matches .update _ then ``Heap.Changed else ``Heap.Touched
    .lam `heap' heapTy (mkApp4 (mkConst relation) world heap (.bvar 0) parts) .default else
  let grown := grownE world heap (.bvar 0)
  .lam `heap' heapTy (if !o.allocates then mkApp3 (mkConst ``Eq [1]) heapTy (.bvar 0) heap else match o.count with
    | none => grown
    | some n => mkAnd grown (natLe (heapSize (.bvar 0)) (natAdd (heapSize heap) (mkNatLit n)))) .default

/-- What holds for the result and the heap of the call: `Except Val Val → Heap → Prop`. -/
def Outcomes.post (o : Outcomes) (world heap x : Expr) (own : Option Own) : MetaM Expr := do
  let E ← o.returned.relation world heap own
  if o.throws then return mkAppN (mkConst ``GivesOrThrows) #[o.returned.type, world, o.leaves world heap own, E, x]
  return mkAppN (mkConst ``Gives) #[o.returned.type, o.leaves world heap own, E, x]

/-- Does the Lean type `type`, such as `Maybe Int64`, have all the values that `r` can be? -/
partial def Returned.within (wider : View → List View) (r : Returned) (type : Expr) : Bool :=
  r.type == type && !(r matches .nothing | .raw | .update _ | .change ..) || match r, type.getAppFnArgs with
    | .nothing, (``Maybe, _) => true
    | _, (``Maybe, #[α]) => r.within wider α
    | _, (``Sum, #[α, β]) => r.within wider α || r.within wider β
    | .object v, _ => (wider v).any (·.type == type)
    | _, _ => false

/-- What a refusal calls the values that `r` can be. -/
def Returned.name : Returned → String
  | .number ty => match ty.E with
    | .const ``Float _ => "a `Float64`"
    | .const n _ => s!"a `{n}`"
    | _ => "a number"
  | .nothing => "`nothing`"
  | .object v => s!"a `{v.key}`"
  | .update v | .change v _ => s!"`nothing` or a value, after changing a `{v.key}`,"
  | .raw => "a value that no Lean type describes"

/-- What both allow, if anything. A value of a view is also one of each view in `wider`, by its predicate. One of `views`
can have both. -/
partial def Returned.join (views : List View) (wider : View → List View) (a b : Returned) : Option Returned :=
  if a.same b then some a else match a, b with
    -- `nothing` can be one of the values of a view. If it is not, the next run fails.
    | .object v, .nothing | .nothing, .object v => some (.object ((wider v).headD v))
    | .object v, .object u =>
      if (wider v).contains u then some b else if (wider u).contains v then some a else
        ((wider v).find? (wider u).contains).map .object <|> together
    | .change v (some r), .change u (some q) => if v == u then (r.join views wider q).map fun r => .change v (some r) else none
    -- The object itself is also a value of its view.
    | .change v none, .change u (some q) | .change u (some q), .change v none =>
      if v == u then ((Returned.object v).join views wider q).map fun r => .change v (some r) else none
    | _, _ => together
where
  together : Option Returned :=
    let both := views.filter fun u => a.within wider u.type && b.within wider u.type
    (both.toArray.qsort (·.type.approxDepth < ·.type.approxDepth))[0]?.map .object

/-- The outcomes that both allow, if any. -/
def Outcomes.join (views : List View) (wider : View → List View) (a b : Outcomes) : Option Outcomes := do
  let returned ← a.returned.join views wider b.returned
  return { returned, throws := a.throws || b.throws, allocates := a.allocates || b.allocates
           count := do return max (← a.count) (← b.count) }

def differentResults (a b : Returned) : MessageData :=
  m!"it returns {a.name} on one path and {b.name} on another, and no Lean type has both. Return values of one type, or `nothing` and values of one type"

/-! ## Calls, with their numbers and values taken out -/

/-- What stood at a position of a call: a payload of a Julia type, or a value that is an
object or has a view. -/
inductive Item where
  | payload (type : Expr) (width : Expr) (bits : Expr)
  | value (v : Expr)
  deriving Inhabited

/-- `e` with each payload replaced by its position, and each object or value with a view by
`Val.obj` of its position. -/
partial def callShape (hasView : Expr → Bool) (e : Expr) : StateM (Array Item) Expr := do
  let here (i : Item) : StateM (Array Item) Expr := modifyGet fun s => (.lit (.natVal s.size), s.push i)
  if hasView e || e.isFVar || e.isAppOfArity ``Val.obj 1 then return mkApp (mkConst ``Val.obj) (← here (.value e))
  match e.getAppFnArgs with
  | (``Val.bits, #[t, n, b]) => return mkApp3 e.getAppFn t n (← here (.payload t n b))
  | (``JType.dt, _) => return e
  | _ => if e.isApp then return mkAppN e.getAppFn (← e.getAppArgs.mapM (callShape hasView)) else return e

/-- What stands in `e` at the positions of `shape`, if `e` has this shape. Any value can stand in the place of a value. -/
partial def itemsAt? (shape e : Expr) (size : Nat) : Option (Array Item) := do
  let items ← (go shape e).run (Array.replicate size none)
  items.2.mapM id
where
  go (shape e : Expr) : StateT (Array (Option Item)) Option Unit := do
    match shape.getAppFnArgs, e.getAppFnArgs with
    | (``Val.obj, #[.lit (.natVal i)]), _ => modify (·.set! i (some (.value e)))
    | (``Val.bits, #[t, n, .lit (.natVal i)]), (``Val.bits, #[t', n', b]) =>
      guard (t == t' && n == n')
      modify (·.set! i (some (.payload t n b)))
    | (``Val.bits, _), _ => failure
    | (``JType.dt, _), _ => guard (shape == e)
    | _, _ =>
      if shape.isApp then
        guard (e.isApp && shape.getAppFn == e.getAppFn && shape.getAppNumArgs == e.getAppNumArgs)
        for s in shape.getAppArgs, x in e.getAppArgs do go s x
      else guard (shape == e)

/-- The call with `xs` at its positions. -/
partial def fillCall (shape : Expr) (xs : Array Expr) : Expr :=
  let at_ (i : Expr) := match i with | .lit (.natVal i) => xs[i]! | _ => i
  match shape.getAppFnArgs with
  | (``Val.bits, #[t, n, i]) => mkApp3 shape.getAppFn t n (at_ i)
  | (``Val.obj, #[i]) => at_ i
  | (``JType.dt, _) => shape
  | _ => if shape.isApp then mkAppN shape.getAppFn (shape.getAppArgs.map (fillCall · xs)) else shape

inductive Slot where
  | fixed (bits : Expr)
  /-- Parameter `i`, a number of type `ty`. -/
  | number (ty : Ty) (i : Nat)
  | bits (i : Nat)
  /-- A value that stands for `tree`, a function of the parameters. -/
  | viewed (view : View) (tree : Expr)
  deriving Inhabited

/-- The parameter that the slot is, if it is one. -/
def Slot.param? : Slot → MetaM (Option Nat)
  | .number _ i | .bits i => return some i
  | .viewed _ tree => lambdaTelescope tree fun ps x => return ps.idxOf? x
  | .fixed _ => return none

/-- The calls that one theorem is about. Or the states at one place of a loop: then the shape is that
of the method's frame and the control, as a pair. -/
structure Pattern where
  shape : Expr
  /-- The place of the loop: a method and a statement in it. -/
  loop : Option Expr := none
  /-- The parameter that gets smaller from pass to pass. -/
  walks : Option Nat := none
  slots : Array Slot
  /-- Names and types of what varies. -/
  params : Array (Name × Expr)
  deriving Inhabited

/-- A float parameter comes with its actual bits and a proof of what they decode to. -/
structure FloatEncoding where
  width : Nat
  read : Name
  cover : Name
  deriving Inhabited

def encoding? : Ty → Option FloatEncoding
  | .float64 => some ⟨64, ``read64, ``same_float64⟩
  | .float32 => some ⟨32, ``read32, ``same_float32⟩
  | _ => none

def FloatEncoding.bits (e : FloatEncoding) : Expr := mkApp (mkConst ``BitVec) (mkNatLit e.width)

def Pattern.floats (p : Pattern) : Array (FloatEncoding × Nat) :=
  p.slots.filterMap fun
    | .number ty i => (encoding? ty).map (·, i)
    | _ => none

def Pattern.withFloats {n : Type → Type} [Monad n] [MonadControlT MetaM n] [MonadLiftT MetaM n] {α : Type} [Inhabited α]
    (p : Pattern) (ps : Array Expr) (k : Array Expr → Array Expr → n α) : n α := do
  let floats := p.floats
  withLocalDeclsDND (floats.map fun (e, _) => (`bits, e.bits)) fun raw => do
    let hs ← (floats.zip raw).mapM fun ((e, i), b) => do
      pure (`decoded, ← mkEq (mkApp (mkConst e.read) b) ps[i]!)
    withLocalDeclsDND hs (k raw)

/-- The values with a view that the call has. In a loop, places of the frame with the same parameter have the
same value. -/
def Pattern.values (p : Pattern) : Array (View × Expr) :=
  p.slots.foldl (init := #[]) fun vs => fun
    | .viewed v t => if p.loop.isSome && vs.any (·.2 == t) then vs else vs.push (v, t)
    | _ => vs

/-- The call with these parameters, its values `vals` with a view and its floating-point payloads in `raw`. -/
def Pattern.call (p : Pattern) (ps vals raw : Array Expr) : Expr := Id.run do
  let mut xs := #[]
  let mut k := 0
  let mut j := 0
  for s in p.slots do
    match s with
    | .fixed b => xs := xs.push b
    | .number ty i =>
      if (encoding? ty).isSome then xs := xs.push raw[j]!; j := j + 1
      else xs := xs.push (ty.stored ps[i]!)
    | .bits i => xs := xs.push ps[i]!
    | .viewed _ t =>
      let i := if p.loop.isSome then p.values.findIdx (·.2 == t) else k
      xs := xs.push vals[i]!; k := k + 1
  fillCall p.shape xs

structure Summary where
  pattern : Pattern
  outcomes : Outcomes
  /-- The result as a function of the parameters. -/
  value : Expr
  /-- The definition that `value` calls, if the result has one of its own. -/
  function : Option Name := none
  thm : Name
  deriving Inhabited

/-- Theorems about methods that `julia_function` proved, for later commands and files. -/
initialize summariesExt : SimplePersistentEnvExtension Summary (Array Summary) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun xss => xss.foldl (init := #[]) (· ++ ·) }

/-! ## The run -/

/-- The variable `x` came from `depth` splits in a row at one place of the code, each on a part of the
value before. -/
structure Walk where
  x : Expr
  place : Expr
  depth : Nat

/-- The first time that the run was at a place of the method's own code. -/
structure Visit where
  place : Expr
  /-- After how many steps. -/
  steps : Nat
  /-- The method's frame and the control. -/
  at_ : Expr

/-- What a method that changes its object did to the heap so far. -/
structure Changes where
  /-- The heap at the start. -/
  start : Expr
  /-- The addresses of the object's parts at the start. -/
  parts : Expr
  /-- Can it make new objects and change which parts the object has? -/
  grows : Bool
  /-- `start.Touched world heap parts`, or `start.Changed world heap parts` if it does not grow. -/
  proof : Expr

/-- What is known at a point of the run. -/
structure Point where
  world : Expr
  known : Known := []
  heap : Expr
  reads : Array Read := #[]
  views : Array Viewed := #[]
  /-- Earlier heaps `h`, each with a proof of `h.Grown world heap`. -/
  older : Array (Expr × Expr) := #[]
  /-- A proof of `heap.Tidy world`, if that is known. -/
  tidy : Option Expr := none
  /-- At most how many objects were allocated so far. -/
  count : Option Nat := some 0
  /-- Proofs of inequalities between addresses and heap sizes. -/
  sizes : Array Expr := #[]
  /-- Proofs about lists of addresses: which objects are parts of which. -/
  parts : Array Expr := #[]
  /-- Before each step that makes objects: the addresses of these parts are on the heap, so no new object is one of them. -/
  before : Array Expr := #[]
  /-- For a method that changes its object: nothing else changed so far. -/
  changed : Option Changes := none
  /-- A change to an object ended what was known about a value with a view, which the object may be a part of. -/
  forgot : Bool := false
  /-- What the method's parameters are on this path. -/
  params : Array Expr := #[]
  /-- The induction hypothesis. -/
  ih : Option Expr := none
  walked : Array Walk := #[]
  steps : Nat := 0
  visits : List Visit := []

def Point.map (c : Point) (f : Expr → Expr) : Point where
  world := c.world
  known := c.known.map fun (q, sign, h) => (f q, sign, f h)
  heap := f c.heap
  reads := c.reads.map fun r => { r with heap := f r.heap, addr := f r.addr, obj := f r.obj, proof := f r.proof }
  views := c.views.map fun v =>
    { v with heap := f v.heap, val := f v.val, tree := f v.tree, proof := f v.proof, own := v.own.map fun (s, h) => (f s, f h) }
  parts := c.parts.map f
  before := c.before.map f
  changed := c.changed.map fun h => { h with start := f h.start, parts := f h.parts, proof := f h.proof }
  older := c.older.map fun (h, e) => (f h, f e)
  sizes := c.sizes.map f
  tidy := c.tidy.map f
  count := c.count
  params := c.params.map f
  ih := c.ih.map f
  walked := c.walked
  steps := c.steps
  visits := c.visits

def Point.grown? (c : Point) (heap : Expr) : Option Expr := (c.older.find? (·.1 == heap)).map (·.2)

/-- Can the Julia value `v` be another one in the next pass of a loop, as far as a view describes it? -/
def Point.varies (c : Point) (v : Expr) : Bool := v.hasFVar && c.views.any (·.val == v)

/-- `h ⊑ c.heap` for the earlier heap `h`. -/
def Point.kept (c : Point) (h : Expr) : Expr := mkAppN (mkConst ``Heap.Grown.kept) #[c.world, h, c.heap, (c.grown? h).get!]
/-- A proof that the object is on the current heap. -/
def Point.readNow (c : Point) (r : Read) : Expr :=
  if r.heap == c.heap then r.proof else mkApp3 (c.kept r.heap) r.addr r.obj r.proof
def Point.viewNow (c : Point) (v : Viewed) : Expr :=
  if v.heap == c.heap then v.proof
  else mkAppN (mkConst v.view.mono) #[v.heap, c.heap, c.kept v.heap, v.val, v.tree, v.proof]

/-- `v` on the heap `new`, where its parts `s` are the same by `same`; `h` says that it has these parts. -/
def _root_.J2L.Import.Viewed.framed (v : Viewed) (new same s h : Expr) : Viewed :=
  let h := mkAppN (mkConst v.view.frame) #[v.heap, new, v.val, v.tree, s, same, h]
  { v with heap := new, proof := mkAppN (mkConst v.view.forget) #[new, v.val, v.tree, s, h], own := some (s, h) }

/-- `v`, which has the parts `s` by `h`, has them on its heap. -/
def _root_.J2L.Import.Viewed.bound (v : Viewed) (s h : Expr) : Expr := mkAppN (mkConst v.view.bound) #[v.heap, v.val, v.tree, s, h]

/-- That the parts of each value are on its heap. -/
def Point.bounds (c : Point) : Array Expr := c.views.filterMap fun v => v.own.map fun (s, h) => v.bound s h

/-- What is known about `v`, on the current heap. -/
def Point.now (c : Point) (v : Viewed) : Viewed :=
  if v.heap == c.heap then v else match v.own with
  | none => { v with heap := c.heap, proof := c.viewNow v }
  | some (s, h) => v.framed c.heap (mkAppN (mkConst ``grown_apart) #[v.heap, c.heap, s, c.kept v.heap, v.bound s h]) s h

/-- `heap` is now `new`, which has at most `n` more objects, by `e : heap.Grown world new`. -/
def Point.onto (c : Point) (new e : Expr) (n : Option Nat) (sizes : Array Expr) : Point :=
  let older := c.older.map fun (h, p) => (h, mkAppN (mkConst ``Heap.Grown.trans) #[c.world, h, c.heap, new, p, e])
  let size := mkApp3 (mkConst ``Heap.Extends.size) c.heap new (mkAppN (mkConst ``Heap.Grown.kept) #[c.world, c.heap, new, e])
  { c with heap := new, older := older.push (new, mkApp2 (mkConst ``Heap.Grown.refl) c.world new)
           tidy := c.tidy.map fun t => mkAppN (mkConst ``Heap.Grown.tidy) #[c.world, c.heap, new, e, t]
           count := do return (← c.count) + (← n), sizes := c.sizes.push size ++ sizes
           before := c.before ++ c.bounds
           changed := c.changed.bind fun h => if !h.grows then none else
             some { h with proof := mkAppN (mkConst ``Heap.Touched.grow) #[c.world, h.start, c.heap, new, h.parts, h.proof, e] } }

structure Run where
  world : Expr
  config : Expr
  choices : Array Expr
  pattern : Pattern
  /-- Variables for what is around the call. -/
  around : Array Expr
  /-- The heap at the start. -/
  start : Expr
  /-- The value that the method changes. -/
  own : Option Own
  /-- What the call returns. Until the first path ends this is unknown, and nothing is proved. -/
  outcomes : Option Outcomes
  /-- The view of the result, if that is known before. -/
  expected : Option View := none
  /-- A variable for the function being defined. -/
  self : Expr

/-- What the run of one method found out so far. -/
structure Findings where
  /-- The outcomes that a path had, when they are not the expected ones. -/
  wanted : Option Outcomes := none
  /-- The path stopped at a call of the method itself, before anything is known about its result. -/
  recursion : Bool := false
  /-- The method calls itself, so the run needs the induction hypothesis. -/
  recursive : Bool := false
  /-- The method needs a tidy heap with room for this many objects. -/
  memory : Option Nat := none
  /-- The method changes its object. -/
  changes : Bool := false
  /-- It also returns something, or the object can have other parts then. -/
  grows : Bool := false
  /-- How many of the method's loops have theorems since the run started. -/
  loops : Nat := 0
  /-- A path split on the constructor of a value. -/
  splits : Bool := false
  steps : Nat := 0

structure RunState where
  summaries : Array Summary := #[]
  /-- Calls that cannot be summarized. With a reason if the method calls itself on parts of a value
  with a view: then it does not help to go into it either. -/
  failed : Std.HashMap Expr (Option MessageData) := {}
  active : List Pattern := []
  /-- A method that is being summarized further out was called. -/
  mutual_ : Bool := false
  /-- How many theorems about calls were tried, for their names. -/
  tried : Nat := 0
  /-- Why a loop has no theorem. -/
  loopFailed : Option MessageData := none
  /-- Comparisons `x === y` that what is known about the heap does not decide. -/
  undecided : Std.HashSet Expr := {}
  /-- Those that depend on whether two references are to the same object. -/
  identities : Std.HashSet Expr := {}
  /-- About the method that is being summarized. -/
  now : Findings := {}

abbrev X := StateRefT RunState M

/-- The most machine steps in one method, without the calls in it that have their own theorem. -/
def stepsPerMethod : Nat := 3000

/-- How often one place of the code may split on a part of the value it split on before. Code
that goes on without end is a loop along a list or a tree. -/
def deepestWalk : Nat := 4

def nanDecls : Array (Name × Expr) := #[(`choice, mkConst ``NaNChoice), (`negative, mkConst ``Bool)]

private def identityReason := "its result depends on object identity: two different objects can have the same Lean value"

def listTy (α : Expr) : Expr := mkApp (mkConst ``List [0]) α
def pairTy (α β : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) α β
def aroundDecls : Array (Name × Expr) :=
  let nat := mkConst ``Nat
  #[(`rest, listTy (mkConst ``Frame)), (`exceptions, listTy (mkConst ``Val)), (`scope, mkConst ``Val),
    (`muladds, nat), (`nextTVar, nat), (`bindings, listTy (pairTy nat nat))]

/-- The start of a call `call` on `heap`, with variables around it. -/
def startE (world config heap call : Expr) (around : Array Expr) : Expr :=
  mkAppN (mkConst ``State.mk) #[world, config, heap, around[0]!, around[1]!, around[2]!, call, around[3]!, around[4]!, around[5]!]

/-- The state with only the method's own frame above what is around the call. `at_` is the pair of that
frame and the control. -/
def loopStateE (world config heap at_ : Expr) (around : Array Expr) : Expr :=
  let (frame, control) := (at_.getAppArgs[2]!, at_.getAppArgs[3]!)
  mkAppN (mkConst ``State.mk) #[world, config, heap, mkApp3 (mkConst ``List.cons [0]) (mkConst ``Frame) frame around[0]!,
    around[1]!, around[2]!, control, around[3]!, around[4]!, around[5]!]

/-- The state that the theorem for `p` is about. -/
def Pattern.state (p : Pattern) (world config heap : Expr) (ps vals raw around : Array Expr) : Expr :=
  (if p.loop.isSome then loopStateE else startE) world config heap (p.call ps vals raw) around

/-- `Ends world config (fun around => s) post` -/
def endsE (world config : Expr) (around : Array Expr) (s post : Expr) : MetaM Expr := do
  return mkApp4 (mkConst ``Ends) world config (← mkLambdaFVars around s) post

def Run.post (g : Run) (out : Expr) : MetaM Expr := do
  let some o := g.outcomes | throwError "outcomes unknown"
  o.post g.world g.start out g.own

/-- What a result `out` at state `s` claims. -/
def Run.claim (g : Run) (s out : Expr) : MetaM Expr := do endsE g.world g.config g.around s (← g.post out)

/-- Only a decoded float may leave the scope of its existential bits. Keep the bits in the
machine state and transport the result along the decoding equality. -/
def decodedResult (g : Run) (s : Expr) (r : Res) (facts : Array Expr) : MetaM Res := do
  let mut r := r
  for h in facts do
    let some (ty, lhs, rhs) := (← inferType h).eq? | continue
    unless lhs.isAppOf ``read64 || lhs.isAppOf ``read32 do continue
    let put (x : Expr) := r.out.replace fun a => if a == lhs then some x else none
    let out := put rhs
    if out == r.out then continue
    let P ← withLocalDeclD `x ty fun x => do mkLambdaFVars #[x] (← g.claim s (put x))
    r := { out, proof := ← mkEqMP (← mkCongrArg P h) r.proof }
  return r

inductive Evaluated where
  /-- A normal form, and a proof of equality. -/
  | done (t proof : Expr)
  /-- Stuck on the marked comparison `d`. -/
  | branch (t proof d : Expr)
  /-- Stuck on the constructor of the variable `x`. -/
  | variable (x : Expr)
  /-- Stuck on a value that has a view: on its form, or on the object it refers to. -/
  | value (v : Viewed)
  /-- Stuck on the constructor of the Lean value that `v` stands for. -/
  | tree (v : Viewed)

/-- If `e` is stuck on a read from the heap: the read, and a function that takes a value `v` and
a proof of `read = v` to the term with `v` in its place, and a proof that this is equal to `e`. -/
partial def stuckRead? (e : Expr) : MetaM (Option (Expr × (Expr → Expr → MetaM (Expr × Expr)))) := do
  if isHeapRead e then return some (e, fun v h => return (v, h))
  let e ← kw e
  match e.getAppFn with
  | .proj n i s =>
    let some (read, value) ← stuckRead? s | return none
    return some (read, fun v h => do
      let (s', hs) ← value v h
      let F ← withLocalDeclD `x (← inferType s) fun x => mkLambdaFVars #[x] (mkAppN (.proj n i x) e.getAppArgs)
      return (F.beta #[s'], ← mkCongrArg F hs))
  | fn@(.const c _) =>
    let some (.recInfo r) := (← getEnv).find? c | return none
    let args := e.getAppArgs
    let i := r.getMajorIdx
    let some major := args[i]? | return none
    let some (read, value) ← stuckRead? major.headBeta | return none
    return some (read, fun v h => do
      let (major', hm) ← value v h
      along fn args i major major' hm)
  | _ => return none
where
  /-- `fn args` with `major'` as argument `i`, by `hm : major = major'`. Arguments after it can be
  functions of a proof about `major`; they get that proof back from one about `major'`. -/
  along (fn : Expr) (args : Array Expr) (i : Nat) (major major' hm : Expr) : MetaM (Expr × Expr) := do
    let head (m : Expr) := mkAppN fn (args[:i].toArray.push m)
    let extra := args[i+1:].toArray
    let ty ← inferType major
    -- `fn args` for `m`, given `e : major = m`.
    let at_ (m e : Expr) : MetaM Expr := do
      let mut f := head m
      for x in extra do
        let .forallE _ d _ _ ← whnf (← inferType f) | throwError "not a function"
        let x' ← match ← whnfR d with
          | .forallE n p _ _ => do
            if (← isProp p) && !(← sameType p x) then
              let back ← withLocalDeclD `m ty fun m => do
                let .forallE _ d _ _ ← whnf (← inferType (head m)) | throwError "not a function"
                mkLambdaFVars #[m] (← whnfR d).bindingDomain!
              withLocalDeclD n p fun h => do
                mkLambdaFVars #[h] (x.beta #[← mkEqMPR (← mkCongrArg back e) h])
            else pure x
          | _ => pure x
        f := mkApp f x'
      return f
    let motive ← withLocalDeclD `m ty fun m => do
      withLocalDeclD `e (← mkEq major m) fun e => do
        mkLambdaFVars #[m, e] (← mkEq (mkAppN (head major) extra) (← at_ m e))
    let result ← at_ major' hm
    let refl ← mkEqRefl (mkAppN (head major) extra)
    -- Only the kernel can see that `refl` has the type it needs here.
    return (result, mkAppN (mkConst ``Eq.rec [0, ← getLevel ty]) #[ty, major, motive, refl, major', hm])
  sameType (p x : Expr) : MetaM Bool := do
    let .forallE _ d _ _ ← whnfR (← inferType x) | return true
    return d == p

/-- The term whose constructor `e` waits for. -/
partial def stuckOn (e : Expr) : MetaM Expr := do
  let e ← kw e
  match e.getAppFn with
  | .proj _ _ s => stuckOn s
  | .const c _ =>
    let some (.recInfo r) := (← getEnv).find? c | return e
    let some major := e.getAppArgs[r.getMajorIdx]? | return e
    stuckOn major
  | _ => return e

def sameE (a b : Expr) : MetaM Bool := do
  return a == b || (Kernel.isDefEq (← getEnv) (← getLCtx) a b) matches .ok true

/-- Does `v` refer to the object at `a`? -/
def _root_.J2L.Import.Viewed.isAt (v : Viewed) (a : Expr) : Bool := v.val.isAppOfArity ``Val.obj 1 && v.val.appArg! == a

/-- The term whose constructor `e` waits for, where a call of a Julia function that has a definition counts
as one term. The definition is recursive, so splitting on its argument gives another call to split on. -/
partial def waitsFor (e : Expr) : X Expr := do
  let functions := ((← get).summaries ++ summariesExt.getState (← getEnv)).filterMap (·.function)
  let isCall (e : Expr) : Bool := !e.hasLooseBVars && e.getAppFn.constName?.any functions.contains
  let some call := e.find? isCall | stuckOn e
  withLocalDeclD `call (← inferType call) fun x => do
    let b ← waitsFor (e.replace fun t => if t == call then some x else none)
    return b.replaceFVar x call

/-- What determines `e`, which is stuck on a variable, if a view covers it. -/
def splittable? (c : Point) (e : Expr) : X (Option Evaluated) := do
  let b ← waitsFor e
  unless b.isFVar do return none
  if (← viewOf? (← inferType b)).isSome then return some (.variable b)
  if let some v := c.views.find? (·.val == b) then return some (.value v)
  let ty ← whnfR (← inferType b)
  if ty.isAppOf ``Array then
    -- The unknown fields of an object that has a view.
    for r in c.reads do
      if r.obj.getAppArgs[1]? == some b then
        if let some v := c.views.find? (·.isAt r.addr) then return some (.tree v)
  if ty.isAppOf ``Option || ty.isConstOf ``Val then
    if c.forgot then
      -- With the addresses of its parts, the run knows what a change leaves as it was.
      modify fun s => { s with now.changes := true }
      throwError "it changes an object that existed before the call, and then uses the parts of that object"
    throwError "it reads a field that the view leaves open"
  if ty.isAppOf ``List then
    throwError "it reads or tests a field that can be unset, and the view leaves that open"
  return none

/-- Does `q` mention an address or a heap? -/
def aboutAddresses (q : Expr) : MetaM Bool := do
  (collectFVars {} q).fvarIds.anyM fun x => do
    let ty ← x.getType
    return ty.isConstOf ``Nat || ty.isConstOf ``Heap

/-- Evaluate `e : ty` with what is known about the heap. -/
partial def evaluate (c : Point) (ty e : Expr) : X Evaluated := go e (rflE ty e)
where
  /-- Decide the comparisons `x === y` in the normal form `t` that wait for the kind of an object:
  a payload can contain them. `proof : e = t`. -/
  identities (t proof : Expr) : X Evaluated := do
    let undecided := (← get).undecided
    let waits (e : Expr) : Bool := e.isAppOfArity ``egal 2 && !e.hasLooseBVars && e.containsFVar c.heap.fvarId! && !undecided.contains e
    let some b := t.find? waits | return .done t proof
    let bool := mkConst ``Bool
    let later (identity := false) : X Evaluated := do
      modify fun s => { s with undecided := s.undecided.insert b
                               identities := if identity then s.identities.insert b else s.identities }
      identities t proof
    let mut b' := b.getAppFn
    let mut h := rflE (← inferType b') b'
    for x in b.getAppArgs do
      match ← evaluate c valTy x with
      | .done x' hx =>
        h ← mkCongr h hx
        b' := mkApp b' x'
      | .branch .. => return ← later
      | waiting => return waiting
    match ← evaluate c bool b' with
    | .done v hv =>
      unless v.isConstOf ``Bool.true || v.isConstOf ``Bool.false do return ← later true
      let F ← withLocalDeclD `b bool fun x => mkLambdaFVars #[x] (t.replace fun e => if e == b then some x else none)
      let (t', _) ← (nf ty (F.beta #[v])).run none
      identities t' (transE ty e t t' proof (← mkCongrArg F (transE bool b b' v h hv)))
    | .branch _ _ d => later (← aboutAddresses d)
    | waiting => return waiting
  go (e' proof : Expr) : X Evaluated := do
    let (t, atom) ← (nf ty e').run none
    let some d := atom | return ← identities t proof
    let identities := (← get).identities
    -- The type of a decision has the comparison as it was before the run evaluated a part of it.
    if (d.find? identities.contains).isSome || ((← inferType d).find? identities.contains).isSome then throwError identityReason
    let some part := (t.find? fun e => (stuck? e).isSome).bind stuck? | throwError "nothing is stuck"
    if let some (read, value) ← stuckRead? (part.replace marked?) then
      let #[_, _, _, _, _, heap, a] := read.getAppArgs | throwError "not a read"
      unless ← sameE heap c.heap do throwError "it reads a heap that is not the current one:{indentExpr heap}"
      let some r ← c.reads.findM? (sameE ·.addr a) | do
        let some v ← c.views.findM? (fun v => do
          let (``Val.obj, #[b]) := v.val.getAppFnArgs | return false
          sameE b a) | do
            if c.forgot then modify fun s => { s with now.changes := true }
            throwError "it reads an object that nothing is known about"
        return .value v
      let (part', h) ← value (mkApp2 (mkConst ``Option.some [0]) objectTy r.obj) (c.readNow r)
      let F ← withLocalDeclD `x (← inferType part) fun x => do
        mkLambdaFVars #[x] (t.replace fun e => if (stuck? e).isSome then some x else none)
      let e'' := F.beta #[part']
      let h ← mkCongrArg F h
      return ← go e'' (transE ty e t e'' proof h)
    if let some r ← splittable? c d then return r
    let dty ← whnfR (← inferType d)
    if dty.isAppOf ``Decidable || dty.isConstOf ``Bool then return .branch t proof d
    throwError "it depends on more than numbers and the shape of objects:{indentExpr (← waitsFor d)}"

/-- Prove `a < b`, `a ≤ b` or `a ≠ b` for addresses and heap sizes. -/
def bySizes? (c : Point) (goal : Expr) : MetaM (Option Expr) := do
  let g ← mkFreshExprMVar goal
  try
    let some g' ← g.mvarId!.falseOrByContra | return some (← instantiateMVars g)
    g'.withContext do Lean.Elab.Tactic.Omega.omega (c.sizes.toList ++ (← getLocalHyps).toList) g' {}
    return some (← instantiateMVars g)
  catch _ => return none

def mkNotMem (x s : Expr) : MetaM Expr := return mkApp (mkConst ``Not) (← mkAppM ``Membership.mem #[s, x])

/-- What is known about addresses: which objects are parts of which, and which ones are newer. -/
def Point.addresses (c : Point) : MetaM (Array Expr) := do
  let mut facts := c.parts ++ c.before ++ c.sizes
  for r in c.reads do facts := facts.push (← mkAppM ``lt_size #[c.readNow r])
  for v in c.views do
    if let some (s, h) := v.own then facts := facts ++ #[v.bound s h, mkAppN (mkConst v.view.nodup) #[v.heap, v.val, v.tree, s, h]]
  return facts

/-- Prove `goal`, about addresses and lists of them. -/
def Point.address? (c : Point) (goal : Expr) : MetaM (Option Expr) := do
  if let some h ← setFact? c.parts goal then return some h
  if c.changed.any (!·.grows) || !c.views.any (·.own.isSome) then return none
  addressFact? (← c.addresses) goal

/-- `∀ x, x ∈ s → claim x` -/
def allOf (s : Expr) (claim : Expr → MetaM Expr) : MetaM Expr := withLocalDeclD `x (mkConst ``Nat) fun x => do
  mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[s, x]) (← claim x))

/-- `x ∈ parts ∨ start.size ≤ x`: a method that changes the object with these `parts` can change the object at `x`. -/
def Changes.allows (h : Changes) (x : Expr) : MetaM Expr := do
  return mkOr (← mkAppM ``Membership.mem #[h.parts, x]) (natLe (heapSize h.start) x)

/-- `heap` is now `new`, which has `obj` at `b` and is otherwise the same. Keep what is not
about the object at `b`. -/
def Point.written (c : Point) (new b obj hb others tidy size : Expr) : MetaM Point := do
  let mut older := #[]
  let mut sizes := c.sizes ++ #[← mkAppM ``lt_size #[hb], size]
  for (h, e) in c.older do
    let some before ← bySizes? c (← mkAppM ``LE.le #[← mkAppM ``Array.size #[h], b]) | continue
    older := older.push (h, mkAppN (mkConst ``grown_written) #[c.world, h, c.heap, new, b, e, before, others, tidy])
  let kept (h : Expr) : Bool := older.any (·.1 == h)
  let mut reads := #[{ heap := new, addr := b, obj, proof := hb }]
  for r in c.reads do
    if r.addr == b then continue
    if kept r.heap then reads := reads.push r; continue
    let goal ← mkAppM ``Ne #[r.addr, b]
    let some ne := (← bySizes? c goal) <|> (← c.address? goal) | continue
    reads := reads.push { r with heap := new, proof := mkAppN (mkConst ``kept_written) #[c.heap, new, r.addr, b, r.obj, others, c.readNow r, ne] }
  let mut views := #[]
  for v in c.views do
    if kept v.heap then views := views.push v; continue
    let v := c.now v
    let some (s, h) := v.own | continue
    let some apart ← c.address? (← mkNotMem b s) | continue
    views := views.push (v.framed new (mkAppN (mkConst ``apart_write) #[c.heap, new, b, s, others, apart]) s h)
  let changed ← c.changed.bindM fun h => do
    let some mem ← c.address? (← if h.grows then h.allows b else mkAppM ``Membership.mem #[h.parts, b]) | return none
    let thm := if h.grows then ``Heap.Touched.write else ``Heap.Changed.write
    return some { h with proof := mkAppN (mkConst thm) #[c.world, h.start, c.heap, new, h.parts, b, h.proof, mem, others, tidy, size] }
  return { c with heap := new, older := older.push (new, mkApp2 (mkConst ``Heap.Grown.refl) c.world new), sizes, reads, views, changed
                  forgot := c.forgot || views.size < c.views.size
                  tidy := c.tidy.map fun t => mkApp tidy t }

/-- `heap` is now `new`, after a call that changed only the objects at `s` and made new ones, by `h : heap.Touched world new s`. -/
def Point.touched (c : Point) (new s h : Expr) : MetaM Point := do
  let reads ← c.reads.filterMapM fun r => do
    let some apart ← c.address? (← mkNotMem r.addr s) | return none
    return some { r with heap := new, proof := mkAppN (mkConst ``Heap.Touched.read) #[c.world, c.heap, new, s, r.addr, r.obj, h, apart, c.readNow r] }
  let views ← c.views.filterMapM fun v => do
    let v := c.now v
    let some (s', h') := v.own | return none
    let some apart ← c.address? (← allOf s' (mkNotMem · s)) | return none
    return some (v.framed new (mkAppN (mkConst ``Heap.Touched.apart) #[c.world, c.heap, new, s, s', h, apart, v.bound s' h']) s' h')
  let changed ← c.changed.bindM fun p => do
    unless p.grows do return none
    let some sub ← c.address? (← allOf s p.allows) | return none
    return some { p with proof := mkAppN (mkConst ``Heap.Touched.call) #[c.world, p.start, c.heap, new, p.parts, s, p.proof, sub, h] }
  let mut older := #[]
  -- For a method that made the objects itself, there are only new ones.
  if c.changed.isNone then
    for (h₀, e) in c.older do
      let some newer ← c.address? (← allOf s fun x => pure (natLe (heapSize h₀) x)) | continue
      older := older.push (h₀, mkAppN (mkConst ``Heap.Touched.grown) #[c.world, c.heap, new, s, h₀, e, newer, h])
  return { c with heap := new, older := older.push (new, mkApp2 (mkConst ``Heap.Grown.refl) c.world new), reads, views, changed
                  sizes := c.sizes.push (mkAppN (mkConst ``Heap.Touched.size) #[c.world, c.heap, new, s, h])
                  count := none, before := c.before ++ c.bounds, forgot := c.forgot || views.size < c.views.size
                  tidy := c.tidy.map fun t => mkAppN (mkConst ``Heap.Touched.tidy) #[c.world, c.heap, new, s, h, t] }

/-- `heap` is now `new`, after a call that changed only the objects at `s`, by `h`. -/
def Point.called (c : Point) (new s h : Expr) : MetaM Point := do
  let reads ← c.reads.filterMapM fun r => do
    let some apart ← setFact? c.parts (← mkNotMem r.addr s) | return none
    return some { r with heap := new, proof := mkAppN (mkConst ``kept_call) #[c.world, c.heap, new, s, r.addr, r.obj, h, apart, c.readNow r] }
  let views ← c.views.filterMapM fun v => do
    let some (s', h') := v.own | return none
    let disjoint ← withLocalDeclD `x (mkConst ``Nat) fun x => do
      mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[s', x]) (← mkNotMem x s))
    let some apart ← setFact? c.parts disjoint | return none
    return some (v.framed new (mkAppN (mkConst ``apart_call) #[c.world, c.heap, new, s', s, h, apart]) s' h')
  let changed ← c.changed.bindM fun p => do
    let all := p.parts
    let sub ← withLocalDeclD `x (mkConst ``Nat) fun x => do
      mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[s, x]) (← mkAppM ``Membership.mem #[all, x]))
    let some sub ← setFact? c.parts sub | return none
    return some { p with proof := mkAppN (mkConst ``Heap.Changed.call) #[c.world, p.start, c.heap, new, all, s, p.proof, sub, h] }
  let size := mkAppN (mkConst ``Heap.Changed.size) #[c.world, c.heap, new, s, h]
  return { c with heap := new, older := #[(new, mkApp2 (mkConst ``Heap.Grown.refl) c.world new)], reads, views, changed, sizes := c.sizes.push size
                  forgot := c.forgot || views.size < c.views.size
                  tidy := c.tidy.map fun t => mkAppN (mkConst ``Heap.Changed.tidy) #[c.world, c.heap, new, s, h, t] }

def sizeOfE (e : Expr) : MetaM Expr := mkAppM ``SizeOf.sizeOf #[e]

/-- What gets smaller from call to call: the sizes of the Lean values with a view. -/
def measure (p : Pattern) (ps : Array Expr) : MetaM (Option Expr) := do
  if let some i := p.walks then return some (← sizeOfE ps[i]!)
  let mut sum := none
  for x in ps, (_, ty) in p.params do
    if (← viewOf? ty).isSome then
      let s ← sizeOfE x
      sum := some (← match sum with | none => pure s | some t => mkAppM ``HAdd.hAdd #[t, s])
  return sum

/-- Equations for the sizes of the constructor applications in `es`. -/
partial def sizeEquations (e : Expr) : MetaM (Array Expr) := do
  let .const n _ := e.getAppFn | return #[]
  let some (.ctorInfo _) := (← getEnv).find? n | return #[]
  let spec := n ++ `sizeOf_spec
  unless (← getEnv).contains spec do return #[]
  let spec := mkConst spec e.getAppFn.constLevels!
  let (xs, _, equation) ← forallMetaTelescope (← inferType spec)
  let some (_, lhs, _) := equation.eq? | return #[]
  unless ← isDefEq lhs.appArg! e do return #[]
  for x in xs do
    unless ← x.mvarId!.isAssigned do x.mvarId!.assign (← synthInstance (← inferType x))
  return #[← instantiateMVars (mkAppN spec xs)] ++ (← e.getAppArgs.mapM sizeEquations).flatten

/-- The name of the Julia value for parameter `i` of `n`. -/
def valueName (n i : Nat) : Name := if n == 1 then `v else Name.mkSimple s!"v{i+1}"

/-- The number of variables and hypotheses in the theorem for `p`. -/
def Pattern.arity (p : Pattern) (o : Outcomes) : Nat :=
  p.params.size + 1 + 2 * (p.values.size + p.floats.size) + (if o.memory.isSome then 2 else 0) +
    (if o.returned.changes then 2 else 0)

/-- The list `s` of the addresses of the value's objects, and `h : Owns heap v tree s`. -/
def Pattern.withParts {n : Type → Type} [Monad n] [MonadControlT MetaM n] [MonadLiftT MetaM n] {α : Type}
    (p : Pattern) (heap : Expr) (vals ps : Array Expr) (k : Expr → Expr → n α) : n α := do
  let #[(v, tree)] := p.values | (throwError "it changes one of several arguments that contain themselves, which is not supported. \
    Let it change one and take the parts of the others" : MetaM _)
  unless (← (getEnv : MetaM _)).contains v.owns do (throwError "it changes an object that existed before the call" : MetaM _)
  withLocalDeclD `parts (mkApp (mkConst ``List [0]) (mkConst ``Nat)) fun s =>
    withLocalDeclD `owns (mkAppN (mkConst v.owns) #[heap, vals[0]!, tree.beta ps, s]) fun h => k s h

/-- The type of the theorem for `p` about results `value ps`, for all parameters. With `less`,
only for smaller ones: the induction hypothesis. -/
def Pattern.theorem_ (p : Pattern) (world config : Expr) (o : Outcomes) (value : Array Expr → MetaM Expr) (less : Option Expr := none) : MetaM Expr := do
  withLocalDeclsDND p.params fun ps => withLocalDeclD `heap heapTy fun heap => p.withFloats ps fun raw decoded => do
    let n := p.values.size
    withLocalDeclsDND ((Array.range n).map fun i => (valueName n i, valTy)) fun vals => do
      let hyps := (p.values.zip vals).mapIdx fun i ((v, tree), a) =>
        (if n == 1 then `h else Name.mkSimple s!"h{i+1}", mkApp3 (mkConst v.at_) heap a (tree.beta ps))
      let hyps ← match o.memory with
        | none => pure hyps
        | some k => pure (hyps ++ #[(`tidy, tidyE world heap), (`room, ← roomE heap k)])
      let less ← do
        let some m := less | pure #[]
        let some m' ← measure p ps | throwError "it calls itself, and none of its arguments is an object with a view"
        pure #[(`less, ← mkAppM ``LT.lt #[m', m])]
      let finish (hs : Array Expr) (own : Option Own) : MetaM Expr := withLocalDeclsDND less fun less => do
        withLocalDeclsDND aroundDecls fun around => do
          let claim ← endsE world config around (p.state world config heap ps vals raw around) (← o.post world heap (← value ps) own)
          mkForallFVars (ps ++ #[heap] ++ vals ++ raw ++ decoded ++ hs ++ less) claim
      withLocalDeclsDND hyps fun hs => do
        unless o.returned.changes do return ← finish hs none
        p.withParts heap vals ps fun s h => finish (hs ++ #[s, h]) (some (vals[0]!, s))

/-- How a call fits a pattern: its parameters, its values with a view, and proofs `actual = stored` for
payloads that are not literally the stored form of a parameter. -/
structure Fit where
  params : Array Expr
  values : Array Viewed
  floats : Array Expr
  /-- The call with its payloads replaced, and a proof that it is the same. -/
  call : Expr
  same : Option Expr

/-- A payload as a number of type `ty`, with a proof if both are not the same by evaluation. -/
def asNumber (ty : Ty) (b : Expr) : MetaM (Expr × Option Expr) := do
  let (x, h) ← lift ty [] b
  if ← sameE b (ty.stored x) then return (x, none)
  return (x, some h)

/-- Does this call belong to `p`? -/
def Pattern.fit? (p : Pattern) (c : Point) (shape : Expr) (items : Array Item) : MetaM (Option Fit) := do
  unless p.shape == shape && p.slots.size == items.size do return none
  for s in p.slots, i in items do
    if let (.fixed b, .payload _ _ b') := (s, i) then unless b == b' do return none
  let mut found : Array (Option Expr) := p.params.map fun _ => none
  let mut values := #[]
  let mut bits := #[]
  let mut raw := #[]
  let mut decoded := #[]
  let mut proofs : Array (Nat × Expr) := #[]
  for s in p.slots, i in items, k in [0:items.size] do
    let before := match s with | .number _ i | .bits i => found[i]! | _ => none
    match s, i with
    | .fixed b, _ => bits := bits.push b
    | .bits i, .payload _ _ b | .bits i, .value b =>
      if before.any (· != b) then return none
      found := found.set! i (some b); bits := bits.push b
    | .number ty i, .payload _ _ b =>
      if (encoding? ty).isSome then
        let (x, h) ← lift ty [] b
        if before.any (· != x) then return none
        found := found.set! i (some x)
        bits := bits.push b
        raw := raw.push b
        decoded := decoded.push h
        continue
      let (x, h) ← asNumber ty b
      if before.any (· != x) then return none
      if let some h := h then proofs := proofs.push (k, h)
      found := found.set! i (some x); bits := bits.push (ty.stored x)
    | .viewed view tree, .value a =>
      let v? ← match c.views.find? fun v => v.val == a && v.view == view with
        | some v => pure (some v)
        -- The argument of a method for one struct, where the value is known to be one.
        | none => c.views.findSomeM? fun v => if v.val == a then v.narrowed? view else pure none
      let some v := v? | return none
      if p.loop.isSome then
        if let some i := (p.slots.take k).findIdx? fun | .viewed _ t => t == tree | _ => false then
          let .value b := items[i]! | return none
          unless a == b do return none
          bits := bits.push a
          continue
      -- The tree is one parameter, or constructors applied to parameters.
      let (xs, _, body) ← lambdaMetaTelescope tree
      unless ← isDefEq body v.tree do return none
      for x in xs, i in [0:xs.size] do
        let x' ← instantiateMVars x
        unless x'.isMVar do
          if found[i]!.any (· != x') then return none
          found := found.set! i (some x')
      values := values.push v; bits := bits.push a
    | _, _ => return none
  let some params := found.mapM id | return none
  let mut same := none
  let mut actual := items.map fun | .payload _ _ b => b | .value a => a
  for (k, h) in proofs do
    -- Replace one payload at a time.
    let b := actual[k]!
    let F ← withLocalDeclD `b (← inferType b) fun x => mkLambdaFVars #[x] (fillCall shape (actual.set! k x))
    let step ← mkCongrArg F h
    same := some (← match same with | none => pure step | some h' => mkEqTrans h' step)
    actual := actual.set! k bits[k]!
  return some { params, values, floats := raw ++ decoded, call := fillCall shape bits, same }

/-- The pattern of a call. A general one has a parameter for each number and each value with a view;
a special one keeps numbers that are known, and the constructors of values.

For a `loop`, given by the positions `keep` and the array `same`, only the numbers at the positions `keep`
are fixed, position `k` has the same parameter as position `same[k]`, and a value that is also a part of
another one has the same parameter in both. -/
def Pattern.of? (world : Expr) (c : Point) (general : Bool) (shape : Expr) (items : Array Item)
    (loop : Option (Array Nat × Array Nat) := none) (unknown : Array Nat := #[]) : MetaM (Option Pattern) := do
  let mut params : Array (Name × Expr) := #[]
  let mut slots := #[]
  -- For each value with a view: its constructor, if that is kept, and the parameters for its arguments or for itself.
  let mut trees : Array (Option Expr × Array Nat) := #[]
  let mut variables : Array (Expr × Nat) := #[]
  let name (i : Nat) := Name.mkSimple s!"x{i+1}"
  for i in items, k in [0:items.size] do
    if let some (_, same) := loop then
      let j := same[k]!
      if j < k then
        if slots[j]! matches .viewed .. then
          trees := trees.push trees[(slots.take j).countP (· matches .viewed ..)]!
        slots := slots.push slots[j]!
        continue
    match i with
    | .payload t n b =>
      if closed b && loop.elim (!general) (·.1.contains k) then slots := slots.push (.fixed b); continue
      match ← tyFor? world t with
      | some ty => slots := slots.push (.number ty params.size); params := params.push (name params.size, ty.E)
      | none => slots := slots.push (.bits params.size); params := params.push (name params.size, mkApp (mkConst ``BitVec) n)
    | .value a =>
      if unknown.contains k then
        slots := slots.push (.bits params.size); params := params.push (name params.size, valTy)
        continue
      let some v := c.views.find? (·.val == a) | return none
      let ctor ← if general then pure none else isCtorApp? v.tree
      let mut at_ := #[]
      for x in (ctor.map (·.2)).getD #[v.tree] do
        if loop.isSome && x.isFVar then
          if let some (_, i) := variables.find? (·.1 == x) then
            at_ := at_.push i
            continue
          variables := variables.push (x, params.size)
        at_ := at_.push params.size
        params := params.push (name params.size, ← inferType x)
      trees := trees.push (ctor.map fun (ctor, _) => mkConst ctor.name, at_)
      slots := slots.push (.viewed v.view default)
  -- Trees as functions of all parameters.
  let mut k := 0
  for i in [0:slots.size] do
    if let .viewed v _ := slots[i]! then
      let (ctor, at_) := trees[k]!
      let tree ← withLocalDeclsDND params fun ps => do
        let xs := at_.map (ps[·]!)
        mkLambdaFVars ps (match ctor with | some ctor => mkAppN ctor xs | none => xs[0]!)
      slots := slots.set! i (.viewed v tree)
      k := k + 1
  return some { shape, slots, params }

def Pattern.key (p : Pattern) : Expr :=
  mkAppN p.shape (p.slots.map fun
    | .fixed b => b
    | .viewed _ tree => tree
    | _ => mkConst `parameter)

/-- What the value of a result depends on first. -/
inductive Form where
  | plain
  | cond (q : Expr)
  /-- The constructor of a variable. -/
  | splits (x : Expr)

/-- `z` with its closed numbers and Booleans evaluated. -/
def tidy (z : Expr) : X Expr := do
  Meta.transform z (pre := fun e => do
    if e.hasFVar || e.hasLooseBVars || e.isLit || e.isLambda || e.isSort then return .continue
    if e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOfArity ``Neg.neg 3 then return .continue
    let ty ← whnfR (← inferType e)
    if ty.isConstOf ``Bool then return .done (← kw e)
    if let some p := prims.find? fun p => ty.isConstOf p.type then
      if e.isConst then return .done e
      let .lit (.natVal v) ← kw (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit p.width) (p.toBV e)) | return .continue
      return .done (← numeral p (if p.signed then (BitVec.ofNat p.width v).toInt else v))
    return .continue)

def isConstructorApp (env : Environment) (e : Expr) : Bool :=
  (e.getAppFn.constName?.bind env.find?) matches some (.ctorInfo _)

/-- Evaluate the result `z` of a call as far as it helps the reader. -/
partial def headForm (z : Expr) : X (Expr × Form) := do
  let z ← tidy z.headBeta
  let ty ← whnfR (← inferType z)
  if closed z && !ty.isAppOf ``Except then return (z, .plain)
  match z.getAppFnArgs with
  | (``ite, #[_, q, inst, a, b]) =>
    if closed inst then
      match (← kw inst).getAppFnArgs with
      | (``Decidable.isTrue, _) => return ← headForm a
      | (``Decidable.isFalse, _) => return ← headForm b
      | _ => pure ()
    return (z, .cond q)
  | _ =>
    if let some m ← matchMatcherApp? z then
      let z' ← whnfCore z
      if z' != z then return ← headForm z'
      for x in m.discrs do
        if x.isFVar && (← viewOf? (← inferType x)).isSome then return (z, .splits x)
      return (z, .plain)
    let .const n _ := z.getAppFn | return (z, .plain)
    if (← isRecursiveDefinition n) || isConstructorApp (← getEnv) z then return (z, .plain)
    let some z' ← unfoldDefinition? z | return (z, .plain)
    let (z', form) ← headForm z'
    if ty.isAppOf ``Except || closed z' || form matches .splits _ then return (z', form)
    return (z, .plain)

/-- The name of the Julia function that a call with this shape calls, as part of a Lean name. -/
def calleeName (world shape : Expr) : MetaM String := do
  let unnamed := "call"
  let (``Control.call, #[f, _]) := shape.getAppFnArgs | return unnamed
  let (``Val.struct_, #[type, _]) := f.getAppFnArgs | return unnamed
  let (``JType.dt, #[n, _]) := type.getAppFnArgs | return unnamed
  let typename ← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``World.typenames) world, n]
  let some name ← evalString? (← mkAppM ``Option.map #[mkConst ``TypeNameDef.name, typename]) | return unnamed
  -- `Base.#promote`, `Main.##count_nodes#16`
  let parts := ((name.splitOn ".").getLast!.splitOn "#").filter fun s => !s.isEmpty && !s.isNat
  return (parts.head?.getD unnamed)

/-- The parameters that the result `value = fun self ps => ...` depends on, other than by handing them on
to `self`, where `ps` has `n` elements. -/
def liveParams (n : Nat) (value : Expr) : MetaM (Array Nat) := lambdaBoundedTelescope value (n + 1) fun xs out => do
  let used (live : Array Nat) : Array Nat :=
    let out := out.replace fun e =>
      if e.getAppFn == xs[0]! && e.getAppNumArgs == n then some (mkAppN (mkConst `next) (live.map (e.getArg! ·))) else none
    (Array.range n).filter fun i => out.containsFVar xs[i+1]!.fvarId!
  let mut live := #[]
  for _ in [0:n] do live := used live
  return live

/-- `match x with ...` for a value with a view; `alternatives` has one function per constructor. -/
def matchE (v : View) (R x : Expr) (alternatives : Array Expr) : MetaM Expr := do
  let some value := (← getConstInfo v.cases).value? | throwError "`{v.cases}` has no value"
  Core.betaReduce (value.beta (#[R, x] ++ alternatives))

/-- If `name` calls itself on other values of a struct than its parameter, take that parameter apart first. Then Lean sees
that the new value is a part of the old one. -/
def withOpenStructs (name : Name) (value : Expr) : MetaM Expr := lambdaTelescope value fun ps body => do
  let mut body := body
  for p in ps, i in [0:ps.size] do
    let some v ← viewOf? (← inferType p) | continue
    let [c] ← v.ctors | continue
    unless (body.find? fun e => e.isAppOfArity name ps.size && e.getArg! i != p).isSome do continue
    let whole := body
    let parts ← forallTelescope (← inferType (v.ctor c)) fun xs _ => do
      let body ← Meta.transform (whole.replaceFVar p (mkAppN (v.ctor c) xs)) (pre := fun e => do
        if let .reduced e ← reduceMatcher? e then return .visit e
        let some info ← e.getAppFn.constName?.bindM (getProjectionFnInfo? ·) | return .continue
        let some whole := e.getAppArgs[info.numParams]? | return .continue
        unless whole.isAppOf c do return .continue
        return .visit (mkAppN (whole.getAppArgs[info.numParams + info.i]!) e.getAppArgs[info.numParams+1:]))
      mkLambdaFVars xs body
    body ← matchE v (← inferType whole) p #[parts]
  mkLambdaFVars ps body

/-- Define a function by recursion on a value with a view. -/
def defineRecursive (name : Name) (type value : Expr) : MetaM Unit := do
  let value ← withOpenStructs name value
  Term.TermElabM.run' do
    addPreDefinitions (← getLCtx, ← getLocalInstances) #[
      { ref := .missing, kind := .def, levelParams := [], modifiers := {}, declName := name, binders := .missing, type, value, termination := .none }]

initialize registerTraceClass `julia.summary

/-- Where the machine is: the method of the innermost frame, the statement, and what it is about to do there. -/
def placeOf (s : Expr) : Expr :=
  let a := s.getAppArgs
  match a[3]!.getAppFnArgs with
  | (``List.cons, #[_, frame, _]) => let f := frame.getAppArgs; mkApp2 f[0]! f[3]! a[6]!.getAppFn
  | _ => a[6]!.getAppFn

/-- If only the method's own frame is above what is around the call: that frame and the control, as a pair. -/
def Run.ownFrame? (g : Run) (s : Expr) : Option Expr := do
  let a := s.getAppArgs
  let (``List.cons, #[_, frame, rest]) := a[3]!.getAppFnArgs | none
  guard (rest == g.around[0]! && a[4]! == g.around[1]! && a[5]! == g.around[2]! && a[7]! == g.around[3]! && a[8]! == g.around[4]! && a[9]! == g.around[5]!)
  return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Frame) (mkConst ``Control) frame a[6]!

/-- `here`, a frame and a control, with only those SSA values that the frame in `first` also has, and a proof
of `SsaLe` for the two. -/
def withoutLater? (first here : Expr) : Option (Expr × Expr) := do
  let frame := here.getAppArgs[2]!
  let ssa := frame.getAppArgs[4]!
  let (ssa', le) ← restrict? first.getAppArgs[2]!.getAppArgs[4]! ssa
  return (mkAppN here.getAppFn (here.getAppArgs.set! 2 (mkAppN frame.getAppFn (frame.getAppArgs.set! 4 ssa'))), le)

/-- `F`, if the result `outs[i]` for each constructor `cᵢ` is `fun xs => F (cᵢ xs)`: then the result
is `F x`, and the reader need not see the constructors. -/
def uniformResult? (v : View) (ctors : List Name) (outs : List Expr) : MetaM (Option Expr) := do
  let applied (ctor : Name) (out : Expr) (k : Array Expr → Expr → Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
    forallTelescope (← inferType (v.ctor ctor)) fun xs _ => k xs (mkAppN (v.ctor ctor) xs) (out.beta xs)
  (ctors.zip outs).findSomeM? fun (ctor, out) => do
    let some F ← applied ctor out fun xs value out => withLocalDeclD `x v.type fun x => do
        let out := out.replace fun e => if e == value then some x else none
        if xs.any fun y => out.containsFVar y.fvarId! then return none
        some <$> mkLambdaFVars #[x] out
      | return none
    for (ctor, out) in ctors.zip outs do
      let same ← applied ctor out fun _ value out => do
        let r := F.beta #[value]
        -- A result without variables was evaluated.
        return if r == out || (closed out && closed r && (← sameE r out)) then some out else none
      if same.isNone then return none
    return some F

/-- Record what a path returned and stop, if that is not what was expected. -/
def expect (g : Run) (o : Outcomes) : X Outcomes := do
  let joined ← match g.outcomes with
    | none => pure o
    | some e =>
      let embeddings := juliaEmbeddings.getState (← getEnv)
      let views ← allViews
      let wider (v : View) : List View := views.filter fun u => embeddings.any fun m => m.source == v.at_ && m.target == u.at_
      let some j := e.join views wider o | throwError differentResults e.returned o.returned
      if j.returned.same e.returned && j.throws == e.throws && j.allocates == e.allocates && j.count == e.count then return e
      pure j
  modify fun s => { s with now.wanted := some joined }
  throwError "outcomes found"

def leafHeap (g : Run) (c : Point) (o : Outcomes) : X Expr := do
  if o.returned.changes then
    let some h := c.changed | throwError "it changes an object that is not a part of its argument"
    return h.proof
  if o.allocates then
    let some e := c.grown? g.start | do
      modify fun s => { s with now.changes := true }
      throwError "it changes an object that existed before the call"
    let some n := o.count | return e
    let some h ← bySizes? c (natLe (heapSize c.heap) (natAdd (heapSize g.start) (mkNatLit n))) | throwError "cannot count the new objects"
    return ← mkAppM ``And.intro #[e, h]
  return rflE heapTy c.heap

/-- What is known, for `assemble`. -/
def Point.found (c : Point) : Found where
  reads := c.reads.map fun r => { r with heap := c.heap, proof := c.readNow r }
  views := c.views.map c.now
  others := c.parts
  prove := c.address?

/-- Normal form of `e : ty`, which has holes. -/
def nfWithHoles (cfg : Cfg) (ty e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let holes := (← getMVars e).map Expr.mvar
  let decls ← holes.mapM fun h => return (`hole, ← inferType h)
  withLocalDeclsDND decls fun xs => do
    let e := e.replace fun e => (holes.idxOf? e).map (xs[·]!)
    let e ← (((nf ty e).run' none).run cfg).run' {}
    return e.replaceFVars xs holes

/-- The Lean value that the Julia value `val` stands for, by `view` if that is given. -/
def viewed? (c : Point) (val : Expr) (view : Option View := none) : X (Option Viewed) := do
  let known (v : Viewed) := v.val == val && view.all (· == v.view)
  if let some v := c.views.find? known then return some { v with heap := c.heap, proof := c.viewNow v }
  let views ← allViews
  let cfg ← readThe Cfg
  for v in view.map ([·]) |>.getD views do
    let state ← (Meta.saveState : MetaM _)
    let hole ← mkFreshExprMVar v.type
    if let some proof ← assemble views c.found (nfWithHoles cfg) (mkApp3 (mkConst v.at_) c.heap val hole) then
      let tree ← instantiateMVars hole
      unless tree.hasExprMVar do
        return some { heap := c.heap, val, tree, proof := ← instantiateMVars proof, view := v }
    (state.restore : MetaM _)
  return none

def listNat : Expr := mkApp (mkConst ``List [0]) (mkConst ``Nat)

/-- For a call that changes its object: find that object's parts. -/
def owned (c : Point) (o : Outcomes) (fit : Fit) : X Fit := do
  unless o.returned.changes do return fit
  let v := c.now fit.values[0]!
  unless (← getEnv).contains v.view.owns do throwError "it changes an object that existed before the call"
  let own ← if v.own.isSome then pure v.own else do
    -- The method can have made the object itself.
    let hole ← mkFreshExprMVar listNat
    let h ← assemble (← allViews) c.found (nfWithHoles (← readThe Cfg)) (mkAppN (mkConst v.view.owns) #[c.heap, v.val, v.tree, hole])
    h.mapM fun h => return (← instantiateMVars hole, ← instantiateMVars h)
  if own.isNone then
    modify fun s => { s with now.changes := true }
    throwError "it changes an object that existed before the call"
  if c.changed.any (!·.grows) && !(o.returned matches .update _) then
    modify fun s => { s with now.grows := true }
    throwError "it can change which parts its object has"
  return { fit with values := fit.values.set! 0 { v with own } }

/-- `c` with a view of each value in `items`. One that also describes what stood there in the first pass of the loop, if
possible: `first` has those values. -/
def Point.described (c : Point) (items first : Array Item) : X Point := do
  let mut c := c
  for i in items, k in [0:items.size] do
    let .value v := i | continue
    let before := match first[k]? with | some (.value v₁) => if v₁ == v then none else some v₁ | _ => none
    let fits (view : View) : X (Option Viewed) := do
      if let some v₁ := before then if (← viewed? c v₁ view).isNone then return none
      viewed? c v view
    let known := c.views.filter (·.val == v)
    let views := known.map (·.view) ++ (← allViews)
    if let some w ← views.findSomeM? fits then
      if known[0]?.any (·.view == w.view) then continue
      c := { c with views := #[w] ++ c.views }
  return c

/-- The parts of the object that the call changes, and a proof that these are all. -/
def Fit.parts (fit : Fit) (o : Outcomes) : Array Expr :=
  if !o.returned.changes then #[] else match fit.values[0]!.own with
  | some (s, h) => #[s, h]
  | none => #[]

/-- Proofs that the heap is tidy and has room for `k` more objects. -/
def memory (c : Point) (k : Nat) : X (Array Expr) := do
  let some before := c.count | throwError "how much memory it allocates depends on its arguments"
  if let some tidy := c.tidy then
    if let some room ← bySizes? c (← roomE c.heap k) then return #[tidy, room]
  modify fun s => { s with now.memory := some (before + k) }
  throwError "it needs room on the heap"

mutual

/-- Run from the normal-form state `s`. The result's proof is about `s`. -/
partial def go (g : Run) (c : Point) (s : Expr) : X Res := do
  let a := s.getAppArgs
  let c := match g.ownFrame? s with
    | none => c
    | some at_ =>
      let place := placeOf s
      if c.visits.any (·.place == place) then c else { c with visits := { place, steps := c.steps, at_ } :: c.visits }
  let control := a[6]!
  let back := a[3]! == g.around[0]!
  match control.getAppFnArgs with
  | (``Control.finished, #[o]) =>
    match o.getAppFnArgs with
    | (``Outcome.gap, #[why]) => refuseGap s why
    | (``Outcome.ub, #[why]) => refuse s m!"it can reach undefined behaviour: {← evalString why}"
    | _ => throwError "a call ended the machine"
  | (``Control.returning, #[v]) => if back then return ← returned g c s v
  | (``Control.unwinding, #[e]) => if back then return ← threw g c s e
  | (``Control.call, #[f, args]) =>
    -- With no frame of its own, this is the call that the theorem is about.
    if !f.isAppOf ``Val.builtin then return ← if back then enter g c s else call g c s
    let op := f.appArg!
    if op.isConstOf ``Builtin.muladd_float then
      refuse s "it calls `muladd` and handles objects that a view describes, which is not supported together yet"
    if fastFloatOps.contains op.constName! then
      refuse s m!"{op.constName!.getString!}: @fastmath allows any rewriting that is right for real numbers, so no finite list of answers exists; write the formula without @fastmath"
    if let some (t, pf) ← floatStep? s op args then return ← next g c s t pf
    if op.isConstOf ``Builtin.memorynew then
      if let some r ← emptyMemory? g c s then return r
    if op.isConstOf ``Builtin._apply_iterate then
      if let some r ← splat? g c s then return r
    if let some (t, pf) ← (globalStep? s op args : M _) then return ← next g c s t pf
    if !special.contains op.constName! then
      let ty := mkApp (mkConst ``Result) (mkConst ``BuiltinAction)
      return ← resolve g c s ty (builtinE s op args) fun c r h => do
        let (t, pf) ← builtinStep s op args r h
        next g c s t pf
  | _ => pure ()
  resolve g c s stateTy (runE 1 s) fun c t pf => next g c s t pf

/-- `f(args...)` where an argument is an array. -/
partial def splat? (g : Run) (c : Point) (s : Expr) : X (Option Res) := do
  let a := s.getAppArgs
  let some (_, iterate :: f :: args) := a[6]!.appArg!.listLit? | return none
  unless args.any (·.isAppOfArity ``Val.obj 1) do return none
  let val := mkConst ``Val
  let resultTy := mkApp (mkConst ``Result) (mkApp (mkConst ``Option [0]) (listTy val))
  let direct (x : Expr) : X (Option (Expr × Expr)) := do
    if let (``Val.obj, #[p]) := x.getAppFnArgs then return ← emptyArray? c p
    let e := mkApp4 (mkConst ``splatDirect) g.world c.heap a[1]! x
    let (r, stuck) ← (nf resultTy e).run none
    let (``Result.ok, #[_, xs]) := r.getAppFnArgs | return none
    let (``Option.some, #[_, xs]) := xs.getAppFnArgs | return none
    if stuck.isSome then return none
    return some (xs, rflE resultTy r)
  let nil := mkApp (mkConst ``List.nil [0]) val
  let mut out := nil
  let mut rest := nil
  let mut proof := none
  for x in args.reverse do
    let some (xs, h) ← direct x | return none
    let h' ← match proof with
      | some h => pure h
      | none => do
        let ty ← inferType (mkApp4 (mkConst ``splitApply) g.world c.heap a[1]! nil)
        pure (rflE ty (← kw (mkApp4 (mkConst ``splitApply) g.world c.heap a[1]! nil)))
    proof := some (mkAppN (mkConst ``splitApply_cons) #[g.world, c.heap, a[1]!, x, rest, xs, out, h, h'])
    out := ← (nf (listTy val) (← mkAppM ``HAppend.hAppend #[xs, out])).run' none
    rest := mkApp3 (mkConst ``List.cons [0]) val x rest
  let some h := proof | return none
  let t := mkAppN s.getAppFn (a.set! 6 (mkApp2 (mkConst ``Control.call) f out))
  let step := mkAppN (mkConst ``step_apply) (a[:6].toArray ++ #[iterate, f, rest, out] ++ a[7:].toArray ++ #[h])
  return some (← next g c s t step)

/-- The array at `p` is empty: `splatDirect world heap config (.obj p) = .ok (some [])`, with a proof. -/
partial def emptyArray? (c : Point) (p : Expr) : X (Option (Expr × Expr)) := do
  let some r := c.reads.find? (·.addr == p) | return none
  let (``HeapObject.mk, #[ty, fields, _, _]) := r.obj.getAppFnArgs | return none
  let (``JType.dt, #[n, ps]) := ty.getAppFnArgs | return none
  let some (_, [ref, dims]) := fields.appArg!.listLit? | return none
  let (``Option.some, #[_, ref]) := ref.getAppFnArgs | return none
  let (``Option.some, #[_, dims]) := dims.getAppFnArgs | return none
  let (``Val.struct_, #[rty, ref]) := ref.getAppFnArgs | return none
  let (``Val.struct_, #[tt, dims]) := dims.getAppFnArgs | return none
  let (``JType.dt, #[rn, rs]) := rty.getAppFnArgs | return none
  let some (_, [ptr, mem]) := ref.listLit? | return none
  let some (_, [dim]) := dims.listLit? | return none
  let (``Val.bits, #[pt, _, _]) := ptr.getAppFnArgs | return none
  let (``Val.bits, #[it, _, size]) := dim.getAppFnArgs | return none
  let (``Val.obj, #[a]) := mem.getAppFnArgs | return none
  unless closed size do return none
  unless (← kw (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) size)) == .lit (.natVal 0) do return none
  let some m := c.reads.find? (·.addr == a) | return none
  let (``HeapObject.mk, #[mty, mfields, data, _]) := m.obj.getAppFnArgs | return none
  let (``JType.dt, #[k, qs]) := mty.getAppFnArgs | return none
  let (``Option.some, #[_, md]) := data.getAppFnArgs | return none
  let need ← memory c 0
  let fits ← mkAppM ``LT.lt #[natAdd a (mkNatLit 1), ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 21]]
  let some room ← bySizes? { c with sizes := c.sizes ++ need[1:].toArray } fits | return none
  let partsTy := mkApp (mkConst ``Result) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``JType))
  let parts ← (nf partsTy (mkApp2 (mkConst ``memoryParts) c.world mty)).run' none
  let (``Result.ok, #[_, pair]) := parts.getAppFnArgs | return none
  let #[_, _, kind, elem] := pair.getAppArgs | return none
  let true_ := rflE (mkConst ``Bool) (mkConst ``true)
  let false_ := rflE (mkConst ``Bool) (mkConst ``false)
  let none_ := rflE (mkApp (mkConst ``Option [0]) (mkConst ``Nat)) (mkApp (mkConst ``Option.none [0]) (mkConst ``Nat))
  let zero := rflE (mkConst ``Nat) (mkNatLit 0)
  let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Val)
  let data := #[c.world, c.heap, (← readThe Cfg).config, p, n, rn, k, a, kind, ps, rs, qs, elem, pt, it, tt, mfields, md]
  return some (nil, mkAppN (mkConst ``splat_empty) <| data ++ #[c.readNow r, c.readNow m, false_, true_, false_, rflE partsTy parts, false_, false_, none_, zero, room])

/-- An allocation of memory of length 0. -/
partial def emptyMemory? (g : Run) (c : Point) (s : Expr) : X (Option Res) := do
  let a := s.getAppArgs
  let some (_, [t, n]) := a[6]!.appArg!.listLit? | return none
  let (``Val.type_, #[t]) := t.getAppFnArgs | return none
  let (``JType.dt, #[k, ps]) := t.getAppFnArgs | return none
  let (``Val.bits, #[_, _, n]) := n.getAppFnArgs | return none
  unless closed t && closed n do return none
  unless (← kw (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) n)) == .lit (.natVal 0) do return none
  let need ← memory c 1
  let eval (e : Expr) : X (Option Expr) := do
    let (``Result.ok, #[_, r]) := (← kw e).getAppFnArgs | return none
    return some r
  let some info ← eval (mkApp2 (mkConst ``typeInfo) g.world t) | return none
  let (storageE, zeroinitE) ← do
    let ty := mkApp (mkConst ``Result) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``ElementStorage) (mkConst ``Bool))
    let (``Result.ok, #[_, r]) := (← (nf ty (mkApp2 (mkConst ``memoryStorage) g.world t)).run' none).getAppFnArgs | return none
    let (``Prod.mk, #[_, _, x, y]) := r.getAppFnArgs | return none
    pure (x, y)
  let true_ := rflE (mkConst ``Bool) (mkConst ``true)
  let F ← mkLambdaFVars g.around a[3]!
  let E ← mkLambdaFVars g.around a[4]!
  let obj (addr : Expr) : X Expr := do
    (nf objectTy (mkAppN (mkConst ``Import.emptyObject) #[g.world, t, storageE, zeroinitE, addr])).run' none
  withLocalDeclD `heap heapTy fun new => withLocalDeclD `b (mkConst ``Nat) fun b => do
    let obj ← obj b
    withLocalDeclD `he (grownE g.world c.heap new) fun he => do
      withLocalDeclD `hn (natLe (heapSize new) (natAdd (heapSize c.heap) (mkNatLit 1))) fun hn => do
        withLocalDeclD `hb (← isRead new b obj) fun hb => do
          let c' := c.onto new he (some 1) #[hn, ← mkAppM ``lt_size #[hb]]
          let t' := mkAppN s.getAppFn ((a.set! 2 new).set! 6 (mkApp (mkConst ``Control.returning) (mkApp (mkConst ``Val.obj) b)))
          let r ← go g { c' with reads := c.reads.push { heap := new, addr := b, obj, proof := hb } } t'
          if r.out.hasAnyFVar fun x => x == new.fvarId! || x == b.fvarId! then throwError "the result mentions an address"
          let next ← mkLambdaFVars #[new, b, he, hn, hb] r.proof
          return some { r with proof := mkAppN (mkConst ``Ends.emptyMemory) #[g.world, g.config, ← g.post r.out, c.heap, k, ps, info, storageE, zeroinitE, F, E,
            true_, ← mkEqRefl (← mkAppOptM ``Result.ok #[none, info]), true_, ← mkEqRefl (← mkAppOptM ``Result.ok #[none, ← mkAppM ``Prod.mk #[storageE, zeroinitE]]), true_,
            need[0]!, need[1]!, next] }

/-- Evaluate `e : ty`, splitting the run where the result is not determined, and go on with `k`. -/
partial def resolve (g : Run) (c : Point) (s ty e : Expr) (k : Point → Expr → Expr → X Res) : X Res := do
  match ← evaluate c ty e with
  | .done t pf => k c t pf
  | .variable x => splitVariable g c s x
  | .value v => look g c s v
  | .tree v => splitTree g c s v
  | .branch t pf d =>
    let b ← branchOn c.known t d
    let side (c : Point) (sign : Bool) (h : Expr) : X Res := do
      let (e', pf') ← b.decide ty sign h
      resolve g c s ty e' fun c u pf'' => k c u (transE ty e e' u (transE ty e t e' pf pf') pf'')
    if let some (sign, h) ← b.known? c.known then return ← side c sign h
    if ← aboutAddresses b.q then
      if let some h ← bySizes? c b.q then return ← side c true h
      if let some h ← bySizes? c (neg b.q) then return ← side c false h
    splitOn g c s b.q side

/-- Both ways to decide `q`. -/
partial def splitOn (g : Run) (c : Point) (s q : Expr) (side : Point → Bool → Expr → X Res) : X Res := do
  let under (sign : Bool) : X Res :=
    withLocalDeclD `h (if sign then q else neg q) fun h => do
      let r ← side { c with known := (q, sign, h) :: c.known } sign h
      if r.out.containsFVar h.fvarId! then throwError "the result mentions a path hypothesis"
      return { r with proof := ← mkLambdaFVars #[h] r.proof }
  let [x, y] ← ways g [under true, under false] | throwError "two ways"
  let S ← mkLambdaFVars g.around s
  if x.out == y.out then
    return { x with proof := mkAppN (mkConst ``Ends.both) #[g.world, g.config, S, ← g.post x.out, q, x.proof, y.proof] }
  let some o := g.outcomes | throwError "outcomes unknown"
  let (q', hq) ← liftCond (c.known.map (·.2.2)) q
  let inst ← synthInstance (mkApp (mkConst ``Decidable) q')
  let P ← withLocalDeclD `z o.type fun z => do mkLambdaFVars #[z] (← g.post z)
  return { out := mkAppN (mkConst ``ite [1]) #[o.type, q', inst, x.out, y.out]
           proof := mkAppN (mkConst ``Ends.split) #[g.world, g.config, S, o.type, P, q, q', inst, x.out, y.out, hq, x.proof, y.proof] }

/-- Follow all paths. While nothing is known about the results, a path that needs them is left
for one that ends without them. -/
partial def ways (g : Run) (paths : List (X Res)) : X (List Res) := do
  if g.outcomes.isSome then return ← paths.mapM id
  for p in paths do
    try discard p catch e =>
      unless (← get).now.recursion do throw e
      modify fun s => { s with now.recursion := false }
  modify fun s => { s with now.recursion := true }
  throwError "it always calls itself"

/-- The run splits on `x` at `place`. If that is in a loop, use a theorem about the loop, or prove one. After
that the run starts again, and can use it from the first pass on. -/
partial def loop? (g : Run) (c : Point) (s x place : Expr) : X (Option Res) := do
  let some here := g.ownFrame? s | return none
  let first := (c.visits.find? (·.place == place)).filter (·.steps < c.steps)
  let own := g.pattern.loop == some place
  if own && first.isSome then
    if let some (fit, s', le) ← loopFit? c s here g.pattern then return some (← recur g c s fit (some (s', le)))
  unless own && first.isNone do
    for m in (← get).summaries do
      if m.pattern.loop == some place then
        if let some (fit, s', le) ← loopFit? c s here m.pattern then
          let fit ← owned c m.outcomes fit
          let callee := mkAppN (mkConst m.thm) (g.choices ++ fit.params ++ #[c.heap] ++ fit.values.map (·.val) ++ fit.floats ++ fit.values.map c.viewNow ++ fit.parts m.outcomes)
          return some (← finishLoop g c s fit s' le m.outcomes callee (m.value.beta fit.params))
  let some { at_ := first, .. } := first | return none
  let some (at_, _) := withoutLater? first here | return none
  let (shape, items) := (callShape c.varies at_).run #[]
  let (shape₁, items₁) := (callShape c.varies first).run #[]
  -- A variable that starts as `nothing` can hold an object later.
  let (shape₁, items₁) := if shape == shape₁ then (shape₁, items₁) else match itemsAt? shape first items.size with
    | some items₁ => (shape, items₁)
    | none => (shape₁, items₁)
  let c ← c.described items (if shape == shape₁ then items₁ else #[])
  let equal (items : Array Item) (i j : Nat) : Bool := match items[i]!, items[j]! with
    | .payload _ _ a, .payload _ _ b | .value a, .value b => a == b
    | _, _ => false
  let both := shape == shape₁
  -- A number that the first pass did not change is a constant of the loop. Two places of the frame that
  -- have the same value before and after it stand for one variable.
  let keep := (Array.range items.size).filter fun i => both && match items[i]!, items₁[i]! with
    | .payload _ _ b, .payload _ _ b₁ => b == b₁
    | _, _ => false
  let same := (Array.range items.size).map fun i =>
    ((Array.range i).find? fun j => equal items i j && (!both || equal items₁ i j)).getD i
  -- A method that changes an object knows only one value from pass to pass: the one that it goes along. Others in the
  -- frame, such as the object of the pass before, can then be any value.
  let along (i : Item) := match i with | .value v => c.views.any fun w => w.val == v && w.tree == x | _ => false
  let unknown := if g.own.isNone || !items.any along then #[] else (Array.range items.size).filter fun i => items[i]! matches .value _ && !along items[i]!
  for general in [false, true] do
    let some p ← Pattern.of? g.world c general shape items (some (keep, same)) unknown | do
      modify fun s => { s with loopFailed := s.loopFailed <|> some m!"it makes or changes an object in that loop, or holds one without a Lean type" }
      return none
    -- The variables of the Julia code, by their names there.
    let mut names : Array (Option Name) := p.params.map fun _ => none
    for (slot, v) in trieEntries at_.getAppArgs[2]!.getAppArgs[5]! do
      let some name ← slotName? s slot | continue
      let some k := (Array.range items.size).find? fun k => match items[k]! with
          | .value w => w == v
          | .payload _ _ b => v.isAppOfArity ``Val.bits 3 && v.appArg! == b
        | continue
      let some i ← p.slots[k]!.param? | continue
      if names[i]!.isNone then names := names.set! i (some name)
    let params := (p.params.zip names).map fun (q : (Name × Expr) × Option Name) => (q.2.getD q.1.1, q.1.2)
    let p : Pattern := { p with loop := some place, params }
    if (← get).failed.contains p.key then continue
    -- The parameter for the value that the run splits on.
    let mut walks := #[]
    for slot in p.slots, i in items do
      let .value v := i | continue
      unless c.views.any fun w => w.val == v && w.tree == x do continue
      if let some i ← slot.param? then unless walks.contains i do walks := walks.push i
    for i in walks.filter (names[·]!.isSome) ++ walks.filter (names[·]!.isNone) do
      match ← summarize? g.world { p with walks := some i } with
      | .ok _ =>
        modify fun s => { s with now.loops := s.now.loops + 1 }
        throwError "a loop has a theorem now"
      | .error why => modify fun s => { s with loopFailed := s.loopFailed <|> why }
    modify fun s => { s with failed := s.failed.insert p.key none }
  return none

/-- Does `p`, about a loop, fit the state `s`, with the frame and control `here`? Also `s` without the SSA
values that `p` does not have, and a proof that the frame has the others in addition. -/
partial def loopFit? (c : Point) (s here : Expr) (p : Pattern) : X (Option (Fit × Expr × Expr)) := do
  let some (at_, le) := withoutLater? p.shape here | return none
  let some items := itemsAt? p.shape at_ p.slots.size | return none
  let mut c := c
  for slot in p.slots, i in items do
    if let (.viewed view _, .value v) := (slot, i) then
      unless c.views.any fun w => w.val == v && w.view == view do
        let some w ← viewed? c v view | return none
        c := { c with views := c.views.push w }
  let some fit ← p.fit? c p.shape items | return none
  let frame := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Frame) at_.getAppArgs[2]! s.getAppArgs[3]!.appArg!
  return some (fit, mkAppN s.getAppFn (s.getAppArgs.set! 3 frame), le)

/-- The theorem `callee` about a loop says what happens from `s'` on: the result is `x`. `s` is `s'` with
more SSA values, by `le`. -/
partial def finishLoop (g : Run) (c : Point) (s : Expr) (fit : Fit) (s' le : Expr) (o : Outcomes) (callee x : Expr) : X Res := do
  -- If the loop leaves the heap as it was when the method started, its theorem is the claim.
  let same := c.heap == g.start && !o.allocates && !o.returned.changes
  if !same && o.throws then throwError "a loop that can throw in a method that makes or changes objects is not supported. Write the loop as a recursive function"
  let out? ← if !same then pure none else do
    let e ← expect g o
    if e.returned.same o.returned && !e.allocates then
      pure (some (if e.throws && !o.throws then mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``JuliaError) o.returned.type x else x))
    else if o.throws then
      throwError differentResults e.returned o.returned
    else pure none
  let own := if o.returned.changes then fit.values[0]?.bind fun v => v.own.map fun (s, _) => (v.val, s) else none
  let Q ← match out? with
    | some out => g.post out
    | none => o.post g.world c.heap x own
  let S' ← mkLambdaFVars g.around s'
  let mut proof := callee
  if let some same := fit.same then
    let pairTy := pairTy (mkConst ``Frame) (mkConst ``Control)
    let F ← withLocalDeclD `at_ pairTy fun at_ => do
      let a := s'.getAppArgs
      let frames := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Frame) (.proj ``Prod 0 at_) g.around[0]!
      mkLambdaFVars #[at_] (mkAppN s'.getAppFn ((a.set! 3 frames).set! 6 (.proj ``Prod 1 at_)))
    let S ← mkLambdaFVars g.around (loopStateE g.world g.config c.heap fit.call g.around)
    proof := mkAppN (mkConst ``Ends.at_) #[g.world, g.config, S', S, Q, ← mkLambdaFVars g.around (← mkCongrArg F same), callee]
  let a := s.getAppArgs
  let frame := s'.getAppArgs[3]!.appFn!.appArg!
  let ssa := (a[3]!.appFn!.appArg!).getAppArgs[4]!
  let more ← mkLambdaFVars g.around (mkAppN (mkConst ``stateAbove) (a[:3].toArray ++ #[frame, ssa, g.around[0]!] ++ a[4:].toArray ++ #[le]))
  let S ← mkLambdaFVars g.around s
  proof := mkAppN (mkConst ``Ends.extra) #[g.world, g.config, S', S, Q, proof, more]
  if let some out := out? then return { out, proof }
  after g c (mkAppN s.getAppFn (a.set! 3 g.around[0]!)) { fit with same := none } o proof x (loop := some S)

/-- Split on the constructor of the variable `x`, and go on from `s`. -/
partial def splitVariable (g : Run) (c : Point) (s x : Expr) : X Res := do
  let some v ← viewOf? (← inferType x) | throwError "no view"
  let ctors ← v.ctors
  let place := placeOf s
  if let some r ← loop? g c s x place then return r
  let before := c.walked.find? fun w => w.x == x && w.place == place
  let walk : Walk := { x, place, depth := (before.map (·.depth)).getD 0 + 1 }
  modify fun s => { s with now.splits := true }
  if walk.depth > deepestWalk then
    match (← get).loopFailed with
    | some why => refuse s m!"it goes along a `{v.key}` in a loop that cannot be described: {why}. Write the loop as a recursive function"
    | none => refuse s m!"it goes along a `{v.key}` in a loop or a helper function that has no theorem of its own. Write it as a recursive function"
  let deps := (← collectForwardDeps #[x] false).filter (· != x)
  let path (ctor : Name) (k : Array Expr → Array Expr → Res → X Res) : X Res := do
    forallTelescope (← inferType (v.ctor ctor)) fun xs _ => do
      let value := mkAppN (v.ctor ctor) xs
      let rec copies (i : Nat) (new : Array Expr) : X Res := do
        if h : i < deps.size then
          let ty := (← inferType deps[i]).replaceFVars (#[x] ++ deps[:i].toArray) (#[value] ++ new)
          withLocalDeclD (← deps[i].fvarId!.getUserName) ty fun d => copies (i + 1) (new.push d)
        else
          let subst (e : Expr) : Expr := e.replaceFVars (#[x] ++ deps) (#[value] ++ new)
          -- What was read from the object while the constructor was unknown is not needed any more.
          let c := { c with reads := c.reads.filter fun r => !c.views.any fun w => w.tree == x && w.isAt r.addr }
          let others := c.walked.filter fun w => w.x == x && w.place != place
          let walked := c.walked ++ xs.flatMap fun y => (others.push walk).map ({ · with x := y })
          k xs new (← go g { c.map subst with walked } (subst s))
      copies 0 #[]
  let results ← ways g <| ctors.map fun ctor => path ctor fun xs new r => do
    if new.any fun d => r.out.containsFVar d.fvarId! then throwError "the result mentions a hypothesis"
    return { out := ← mkLambdaFVars xs r.out, proof := ← mkLambdaFVars (xs ++ new) r.proof }
  let some o := g.outcomes | throwError "outcomes unknown"
  let outs := results.map (·.out)
  let out ← match ← uniformResult? v ctors outs with
    | some F => pure (F.beta #[x])
    | none =>
      -- The fields of a structure need no `match`, except that a recursive call has to be on a part of the constructor.
      match outs, getStructureInfo? (← getEnv) v.typeName with
      | [out], some fields =>
        if out.containsFVar g.self.fvarId! then matchE v o.type x #[out] else
          let parts := fields.fieldNames.map fun field =>
            mkAppN (mkConst ((fields.getProjFn? (fields.fieldNames.idxOf field)).getD (v.typeName ++ field)) v.type.getAppFn.constLevels!) (v.type.getAppArgs.push x)
          pure (out.beta parts)
      | _, _ => matchE v o.type x outs.toArray
  let motive ← mkLambdaFVars #[x] (← mkForallFVars deps (← g.claim s out))
  let proof := mkAppN (v.eliminator `casesOn 0) (#[motive, x] ++ results.toArray.map (·.proof) ++ deps)
  return { out, proof }

/-- Split on the constructor of the Lean value that `v` stands for, and go on from `s`. -/
partial def splitTree (g : Run) (c : Point) (s : Expr) (v : Viewed) : X Res := do
  if v.tree.isFVar then return ← splitVariable g c s v.tree
  -- The result of a call: split on any value in its place.
  withLocalDeclD `x v.view.type fun x => do
    withLocalDeclD `h (mkApp3 (mkConst v.view.at_) c.heap v.val x) fun h => do
      let views := c.views.map fun w =>
        if w.val == v.val && w.view == v.view then { heap := c.heap, val := w.val, tree := x, proof := h, view := w.view } else w
      let r ← splitVariable g { c with views } s x
      let put (e : Expr) := e.replaceFVars #[x, h] #[v.tree, c.viewNow v]
      return { out := put r.out, proof := put r.proof }

/-- Look at `v`: use what the view says about its form and the object it refers to, and go on from `s`. -/
partial def look (g : Run) (c : Point) (s : Expr) (v : Viewed) : X Res := do
  let isCtor := (← isCtorApp? (← whnf v.tree)).isSome
  unless isCtor || v.view.isObject && v.own.isNone do return ← splitTree g c s v
  let views ← allViews
  let proof := c.viewNow v
  let proof := if isCtor then (v.own.map (·.2)).getD proof else mkAppN (mkConst v.view.object) #[c.heap, v.val, v.tree, proof]
  let out ← IO.mkRef (none : Option Expr)
  let outside ← getLCtx
  let goal : X Expr := do
    let some out ← out.get | throwError "no result"
    g.claim s out
  let proof ← takeApart views (← inferType proof) proof goal {} fun f => do
    let reads ← f.reads.mapM fun r => do
      let obj ← (nf objectTy r.obj).run' none
      return { r with obj, heap := c.heap, proof := mkApp2 (mkConst ``id [0]) (← isRead c.heap r.addr obj) r.proof }
    let sizes ← reads.mapM fun r => mkAppM ``lt_size #[r.proof]
    let c := { c with parts := c.parts ++ f.others }
    let r ← identify g { c with reads := c.reads ++ reads, views := c.views ++ f.views, sizes := c.sizes ++ sizes } s f.values.toList
    let r ← decodedResult g s r f.others
    if r.out.hasAnyFVar fun x => !outside.contains x then
      let identity (x : Expr) : Bool := x.isFVar && !outside.contains x.fvarId! && r.out.containsFVar x.fvarId!
      if f.views.any (identity ·.val) || reads.any (identity ·.addr) then throwError identityReason
      throwError "its result depends on something that the view leaves open"
    out.set (some r.out)
    return r.proof
  let some out ← out.get | throwError "no result"
  return { out, proof }

/-- Use the equations between values that the proofs `hs` state, and go on from `s`. -/
partial def identify (g : Run) (c : Point) (s : Expr) : List Expr → X Res
  | [] => go g c s
  | h :: hs => do
    let some (_, lhs, rhs) := (← inferType h).eq? | throwError "not an equation"
    if lhs == rhs then return ← identify g c s hs
    let next (g : Run) (c : Point) (s : Expr) (subst : Expr → Expr) : X Res := identify g c s (hs.map subst)
    if lhs.isFVar then
      let rhs' ← (nf valTy rhs).run' none
      return ← substitute g c s lhs rhs' (mkApp2 (mkConst ``id [0]) (← mkEq lhs rhs') h) next
    match lhs.getAppFnArgs, rhs.getAppFnArgs with
    | (``Val.obj, #[a]), (``Val.obj, #[b]) =>
      unless b.isFVar do throwError "two addresses of one object"
      substitute g c s b a (← mkEqSymm (← mkAppM ``Val.obj.inj #[h])) next
    | _, _ => throwError "two forms of one value"

/-- Put `value` for the variable `x` everywhere, by `h : x = value`, and go on from `s` with `k`. -/
partial def substitute (g : Run) (c : Point) (s x value h : Expr) (k : Run → Point → Expr → (Expr → Expr) → X Res) : X Res := do
  let deps := (← collectForwardDeps #[x] false).filter (· != x)
  let rec copies (i : Nat) (new : Array Expr) : X Res := do
    if h : i < deps.size then
      let ty := (← inferType deps[i]).replaceFVars (#[x] ++ deps[:i].toArray) (#[value] ++ new)
      withLocalDeclD (← deps[i].fvarId!.getUserName) ty fun d => copies (i + 1) (new.push d)
    else
      let subst (e : Expr) : Expr := e.replaceFVars (#[x] ++ deps) (#[value] ++ new)
      let r ← k { g with own := g.own.map fun (v, parts) => (subst v, parts) } (c.map subst) (subst s) subst
      if new.any fun d => r.out.containsFVar d.fvarId! then throwError "the result mentions a hypothesis"
      return { r with proof := ← mkLambdaFVars new r.proof }
  let r ← copies 0 #[]
  let motive ← mkLambdaFVars #[x] (← mkForallFVars deps (← g.claim s r.out))
  return { r with proof := mkAppN (← mkEqMPR (← mkCongrArg motive h) r.proof) deps }

/-- One step from `s` to `t`, with its proof. -/
partial def next (g : Run) (c : Point) (s t pf : Expr) : X Res := do
  if (← get).now.steps ≥ stepsPerMethod then refuse s m!"it takes more than {stepsPerMethod} interpreter steps"
  modify fun s => { s with now.steps := s.now.steps + 1 }
  let c := { c with steps := c.steps + 1 }
  let h ← if g.outcomes.isSome then lemma_ (eqE stateTy (runE 1 s) t) pf else pure pf
  let r ← arrive g c s t
  let states := #[← mkLambdaFVars g.around s, ← mkLambdaFVars g.around t]
  return { r with proof := mkAppN (mkConst ``Ends.step) (#[g.world, g.config] ++ states ++ #[← g.post r.out, ← mkLambdaFVars g.around h, r.proof]) }

/-- At `t`, reached from `s`. Forget how a new heap was built. -/
partial def arrive (g : Run) (c : Point) (s t : Expr) : X Res := do
  checkGlobals s t
  if ← skipsCheck s fun name => return (← simpWith c.known name).expr then refuse s skippedCheck
  let heap := t.getAppArgs[2]!
  if heap == c.heap then return ← number g c s t
  match heap.getAppFnArgs with
  | (``Array.push, #[_, old, obj]) =>
    unless old == c.heap do throwError "two allocations in one step"
    let size ← mkAppM ``Array.size #[old]
    withLocalDeclD `heap heapTy fun new => withLocalDeclD `b (mkConst ``Nat) fun b => do
      let subst (e : Expr) : Expr := e.replace fun e => if e == heap then some new else if e == size then some b else none
      withLocalDeclD `hb (← isRead new b obj) fun hb => withLocalDeclD `he (grownE g.world old new) fun he => do
        withLocalDeclD `hs (← mkEq size b) fun hs => do
          withLocalDeclD `hn (← mkEq (heapSize new) (natAdd size (mkNatLit 1))) fun hn => do
            let c' := c.onto new he (some 1) #[hs, hn, ← mkAppM ``lt_size #[hb]]
            let t' := subst t
            let r ← number g { c' with reads := c.reads.push { heap := new, addr := b, obj, proof := hb } } s t'
            if r.out.hasAnyFVar fun x => x == new.fvarId! || x == b.fvarId! then throwError "the result mentions an address"
            let C ← mkLambdaFVars #[new, b] (← g.claim t' r.out)
            let ordinary := rflE (mkConst ``Bool) (mkConst ``true)
            let proof ← mkLambdaFVars #[new, b, hb, he, hs, hn] r.proof
            return { r with proof := mkAppN (mkConst ``allocated) #[g.world, old, obj, C, ordinary, proof] }
  | (``Array.set!, #[_, old, b, obj]) =>
    unless old == c.heap do throwError "two writes in one step"
    let some r₀ := c.reads.find? (·.addr == b) | throwError "it writes to an unknown object"
    withLocalDeclD `heap heapTy fun new => do
      let others ← withLocalDeclD `a (mkConst ``Nat) fun a => do
        mkForallFVars #[a] (← mkArrow (← mkAppM ``Ne #[a, b]) (← mkEq (← readE new a) (← readE old a)))
      withLocalDeclD `hb (← isRead new b obj) fun hb => withLocalDeclD `ho others fun ho => do
        withLocalDeclD `ht (← mkArrow (tidyE g.world old) (tidyE g.world new)) fun ht => do
          withLocalDeclD `hs (← mkEq (heapSize new) (heapSize old)) fun hs => do
            let c' ← c.written new b obj hb ho ht hs
            let t' := t.replace fun e => if e == heap then some new else none
            let r ← number g c' s t'
            if r.out.containsFVar new.fvarId! then throwError "the result mentions a heap"
            let C ← mkLambdaFVars #[new] (← g.claim t' r.out)
            let ordinary := rflE (mkConst ``Bool) (mkConst ``true)
            let proof ← mkLambdaFVars #[new, hb, ho, ht, hs] r.proof
            return { r with proof := mkAppN (mkConst ``written) #[g.world, old, b, r₀.obj, obj, C, c.readNow r₀, ordinary, proof] }
  | _ => throwError "unsupported change to the heap"

/-- At `t`. If it returns a computed number, put that in readable form, and go on for every
number in its place. -/
partial def number (g : Run) (c : Point) (s t : Expr) : X Res := do
  let control := t.getAppArgs[6]!
  let (``Control.returning, #[v]) := control.getAppFnArgs | go g c t
  let (``Val.bits, #[type, _, b]) := v.getAppFnArgs | go g c t
  if closed b || b.isFVar then return ← go g c t
  let returning (b : Expr) := mkAppN t.getAppFn (t.getAppArgs.set! 6 (mkApp control.appFn! (mkApp v.appFn! b)))
  let ty? ← tyFor? g.world type
  if (ty?.bind encoding?).isSome then return ← go g c t
  let known := c.known.map (·.2.2)
  let (b₁, h₁) ← continue_.readable? s type b
  let (x, b', h) ← match ty? with
    | none => pure (b₁, b₁, h₁)
    | some ty =>
      let (x, h₂) ← lift ty known b₁
      pure (x, ty.stored x, ← mkEqTrans h₁ h₂)
  let simple := x.isFVar || !x.hasFVar || (ty? matches some .bool) || (x.isApp && x.getAppArgs.all (·.isFVar))
  let r ← if simple then go g c (returning b') else
    withLocalDeclD `v (← inferType x) fun y => do
      let stored := match ty? with | some ty => ty.stored y | none => y
      let r ← go g c (returning stored)
      return { out := r.out.replaceFVar y x, proof := (← mkLambdaFVars #[y] r.proof).beta #[x] }
  if b == b' then return r
  let G ← withLocalDeclD `b (← inferType b) fun y => do mkLambdaFVars (#[y] ++ g.around) (returning y)
  let same ← withLocalDeclD `b (← inferType b) fun y => do
    let F ← mkLambdaFVars #[y] (returning y)
    mkLambdaFVars g.around (mkAppN (mkConst ``congrArg [1, 1]) #[← inferType b, stateTy, b, b', F, h])
  return { r with proof := mkAppN (mkConst ``Ends.at_) #[g.world, g.config, G.beta #[b], G.beta #[b'], ← g.post r.out, same, r.proof] }

/-- `x || y` returns `x` where `x` is true: say `true` there. `h` is a proof of `stored = ty.stored x`. -/
partial def decided (c : Point) (x h : Expr) : X (Expr × Expr) := do
  let (``Decidable.decide, #[q, _]) := x.getAppFnArgs | return (x, h)
  let some (_, sign, hq) := c.known.find? (·.1 == q) | return (x, h)
  let value := mkConst (if sign then ``Bool.true else ``Bool.false)
  let eq ← mkAppM (if sign then ``decide_eq_true else ``decide_eq_false) #[hq]
  let stored ← withLocalDeclD `b (mkConst ``Bool) fun b => mkLambdaFVars #[b] (Ty.stored .bool b)
  return (value, ← mkEqTrans h (← mkCongrArg stored eq))

/-- The call returned `v`. -/
partial def returned (g : Run) (c : Point) (s v : Expr) : X Res := do
  let allocates := c.heap != g.start
  let count := c.count
  let viewed (w : Viewed) : Outcomes × Expr × Expr := ({ returned := .object w.view, allocates, count }, w.tree, w.proof)
  -- The view of the result, from Julia's inference or from another path.
  let wanted := match g.outcomes with
    | some { returned := .object view, .. } | some { returned := .change _ (some (.object view)), .. } => some view
    | some _ => none
    | none => g.expected
  if let some view := wanted then
    if v.isFVar && (← viewed? c v view).isNone then
      -- A constructor of another view can say what `v` is.
      if let some w := c.views.find? (·.val == v) then
        if (← isCtorApp? (← whnf w.tree)).isSome then return ← look g c s w
  let nothing := mkApp (mkConst ``nothingVal) g.world
  let isNothing ← if v.isAppOf ``Val.struct_ then sameE v nothing else pure false
  if let (some (a, s), true, false) := (g.own, isNothing, (← get).now.grows) then
    let view := g.pattern.values[0]!.1
    let hole ← mkFreshExprMVar view.type
    if c.changed.isSome then
      if let some proof ← assemble (← allViews) c.found (nfWithHoles (← readThe Cfg)) (mkAppN (mkConst view.owns) #[c.heap, a, hole, s]) then
        let h ← mkAppM ``And.intro #[rflE (mkConst ``Val) v, ← instantiateMVars proof]
        return ← finish { returned := .update view } (← instantiateMVars hole) h
  if g.own.isSome && !(← get).now.grows then
    modify fun s => { s with now.grows := true }
    throwError "it returns something, or its argument can have other parts then"
  let described : X (Option (Outcomes × Expr × Expr)) := do
    match v.getAppFnArgs with
    | (``Val.bits, #[type, _, b]) =>
      let w? ← match wanted with
        | some view => viewed? c v view
        | none => pure none
      if let some w := w? then pure (some (viewed w))
      else if let some ty ← tyFor? g.world type then
        let (x, h) ← lift ty (c.known.map (·.2.2)) b
        let (x, h) ← if ty matches .bool then decided c x h else pure (x, h)
        let represents ← if (encoding? ty).isSome then mkAppM ``And.intro #[← mkEqRefl type, h]
          else mkCongrArg v.appFn! h
        pure (some ({ returned := .number ty, allocates, count }, x, represents))
      else pure none
    | (``Val.struct_, _) =>
      if let some view := wanted then
        let some w ← viewed? c v view
          | throwError "it returns a `{← typeName g.world v.getAppArgs[0]!}` on one path, which is not a value of `{view.key}`, the type of the other paths. Return values of one type, or `nothing` and values of one type"
        pure (some (viewed w))
      else if isNothing then
        pure (some ({ returned := .nothing, allocates, count }, mkConst ``Unit.unit, rflE valTy v))
      else if g.outcomes matches some { returned := .raw, .. } then pure none
      else pure ((← viewed? c v).map viewed)
    | (``Val.obj, _) =>
      let some w ← viewed? c v wanted | do
        if c.forgot && g.own.isNone then
          modify fun s => { s with now.changes := true }
          throwError "it changes an object that existed before the call"
        let name ← match c.reads.find? (·.addr == v.appArg!) with
          | some r => pure s!"a `{← typeName g.world (← whnf (← mkAppM ``HeapObject.ty #[r.obj]))}`"
          | none => pure "a mutable object"
        throwError "it returns {name}, which has no Lean type next to a type that contains itself. Return numbers, `nothing`, structs, pairs or values of a type that contains itself"
      pure (some (viewed w))
    | _ => match wanted with
      | some view => pure ((← viewed? c v view).map viewed)
      | none => pure ((c.views.find? (·.val == v)).map fun w => viewed { w with proof := c.viewNow w })
  let some (a, _) := g.own | do
    let (o, x, h) := (← described).getD ({ returned := .raw, allocates, count }, v, rflE (mkConst ``Val) v)
    finish o x h
  let view := g.pattern.values[0]!.1
  let itself := v == a && !(g.outcomes matches some { returned := .change _ (some _), .. })
  let result ← if itself then pure none else do
    let some (o, x, h) ← described | throwError "it changes its argument and returns something that no Lean type describes"
    pure (some (o.returned, x, h))
  let o : Outcomes := { returned := .change view (result.map (·.1)), allocates := true, count := none }
  -- Without the outcomes nothing is proved.
  if g.outcomes.isNone then
    let _ ← expect g o
  let hole ← mkFreshExprMVar view.type
  let parts ← mkFreshExprMVar listNat
  let some owns ← assemble (← allViews) c.found (nfWithHoles (← readThe Cfg)) (mkAppN (mkConst view.owns) #[c.heap, a, hole, parts])
    | throwError "it stores something in its argument that its Lean type does not describe, or the same object twice"
  let (tree, parts) := (← instantiateMVars hole, ← instantiateMVars parts)
  let some changed := c.changed | throwError "it changes an object that is not a part of its argument"
  let some newer ← c.address? (← allOf parts changed.allows) | throwError "it stores an object in its argument that existed before the call and is not a part of it"
  let stands ← withLocalDeclD `parts listNat fun s' => do
    let body := mkAnd (← allOf s' changed.allows) (mkAppN (mkConst view.owns) #[c.heap, a, tree, s'])
    mkLambdaFVars #[s'] body
  let stands := mkApp4 (mkConst ``Exists.intro [1]) listNat stands parts (← mkAppM ``And.intro #[newer, ← instantiateMVars owns])
  let (x, same) := match result with
    | none | some (.nothing, _, _) => (tree, rflE valTy v)
    | some (r, x, h) => (mkApp4 (mkConst ``Prod.mk [0, 0]) r.type view.type x tree, h)
  finish o x (← mkAppM ``And.intro #[same, stands])
where finish (o : Outcomes) (x h : Expr) : X Res := do
  let e ← expect g o
  let E ← e.returned.relation g.world g.start g.own
  let H := e.leaves g.world g.start g.own
  let hh ← leafHeap g c e
  let h := mkApp2 (mkConst ``id [0]) (mkApp3 E c.heap v x).headBeta h
  let ok := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``Val) (mkConst ``Val) v
  let α := e.returned.type
  let post := if e.throws then mkAppN (mkConst ``Gives.ok') #[α, g.world, H, E, x, c.heap, v, hh, h]
    else mkAppN (mkConst ``Gives.ok) #[α, H, E, x, c.heap, v, hh, h]
  let out := if e.throws then mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``JuliaError) α x else x
  return { out, proof := mkAppN (mkConst ``Ends.done) #[g.world, g.config, ← g.post out, ok, c.heap, post] }

/-- The call threw `v`. -/
partial def threw (g : Run) (c : Point) (s v : Expr) : X Res := do
  let a := s.getAppArgs
  unless a[4]!.appArg! == g.around[1]! do throwError "it leaves old exceptions behind"
  let typeName := mkApp2 (mkConst ``typeNameOf) g.world v
  let named ← if v.isFVar then simpWith c.known typeName else pure { expr := typeName }
  let error ← match named.expr.getAppFnArgs with
    -- What a call threw.
    | (``Option.some, #[_, .app (.const ``JuliaError.typeName _) (.fvar e)]) => pure (.fvar e)
    | _ => do
      let some name ← evalString? named.expr | throwError "it throws a mutable object"
      pure <| match errorNames.find? (·.2 == name) with
        | some (c, _) => mkConst c
        | none => mkApp (mkConst ``JuliaError.other) (mkStrLit name)
  let some e := g.outcomes | do
    -- The other paths say what it returns.
    modify fun s => { s with now.recursion := true }
    throwError "it always throws"
  unless e.throws do
    let allocates := e.allocates || c.heap != g.start
    let count := do return max (← e.count) (← c.count)
    modify fun s => { s with now.wanted := some { e with throws := true, allocates, count } }
    throwError "outcomes found"
  let α := e.returned.type
  let E ← e.returned.relation g.world g.start g.own
  let hh ← leafHeap g c e
  let h ← named.getProof' typeName
  let post := mkAppN (mkConst ``Gives.error) #[α, g.world, e.leaves g.world g.start g.own, E, c.heap, error, v, hh, h]
  let out := mkApp3 (mkConst ``Except.error [0, 0]) (mkConst ``JuliaError) α error
  let r := mkApp3 (mkConst ``Except.error [0, 0]) (mkConst ``Val) (mkConst ``Val) v
  return { out, proof := mkAppN (mkConst ``Ends.done) #[g.world, g.config, ← g.post out, r, c.heap, post] }

/-- The machine is about to call a Julia function. -/
partial def call (g : Run) (c : Point) (s : Expr) : X Res := do
  let a := s.getAppArgs
  let aroundIsPlain := a[5]! == g.around[2]! && a[7]! == g.around[3]! && a[8]! == g.around[4]! && a[9]! == g.around[5]!
  unless aroundIsPlain do return ← enter g c s
  let (shape, items) := (callShape (fun e => c.views.any (·.val == e)) a[6]!).run #[]
  if let some fit ← g.pattern.fit? c shape items then return ← recur g c s fit
  if let some p := (← get).active.find? (·.shape == shape) then
    if (← p.fit? c shape items).isSome then
      modify fun s => { s with mutual_ := true }
      throwError "it is part of a mutual recursion"
  let use (m : Summary) (fit : Fit) : X Res := do
    let more ← match m.outcomes.memory with
      | none => pure #[]
      | some k => memory c k
    let fit ← owned c m.outcomes fit
    let more := more ++ fit.parts m.outcomes
    let callee := mkAppN (mkConst m.thm) (g.choices ++ fit.params ++ #[c.heap] ++ fit.values.map (·.val) ++ fit.floats ++ fit.values.map c.viewNow ++ more)
    after g c s fit m.outcomes callee (m.value.beta fit.params)
  for m in (← get).summaries ++ summariesExt.getState (← getEnv) do
    if let some fit ← m.pattern.fit? c shape items then return ← use m fit
  let mut reason := none
  for general in [true, false] do
    let some p ← Pattern.of? g.world c general shape items | break
    let key := p.key
    if let some why := (← get).failed[key]? then
      reason := why
      continue
    match ← summarize? g.world p with
    | .ok m =>
      let some fit ← p.fit? c shape items | throwError "a call does not fit its own pattern"
      return ← use m fit
    | .error why =>
      if (← get).mutual_ then
        modify fun s => { s with mutual_ := false }
        reason := none
        break
      reason := why
      modify fun s => { s with failed := s.failed.insert key why }
      trace[julia.summary] "no theorem for{indentExpr a[6]!}"
  if let some why := reason then throwError why
  enter g c s

/-- A call of the method itself, or for a theorem about a loop its next pass (`pass`, see `finishLoop`):
use the induction hypothesis. -/
partial def recur (g : Run) (c : Point) (s : Expr) (fit : Fit) (pass : Option (Expr × Expr) := none) : X Res := do
  let some o := g.outcomes | do
    modify fun s => { s with now.recursion := true }
    throwError "it always calls itself"
  if o.count.any (· > 0) then
    modify fun s => { s with now.wanted := some { o with count := none } }
    throwError "each level allocates"
  if o.memory.isSome then throwError "each level needs room on the heap"
  let some ih := c.ih | do
    modify fun s => { s with now.recursive := true }
    throwError "it needs the induction hypothesis"
  let some small ← measure g.pattern fit.params | throwError "it calls itself, and none of its arguments is an object with a view"
  let some large ← measure g.pattern c.params | throwError "no measure"
  let less ← mkAppM ``LT.lt #[small, large]
  let equations := (← (c.params ++ fit.params).mapM fun x => (sizeEquations x : MetaM _)).flatten
  let some h ← bySizes? { c with sizes := equations } less | throwError "it calls itself with arguments that are not smaller:{indentExpr less}"
  let fit ← owned c o fit
  let callee := mkAppN ih (fit.params ++ #[c.heap] ++ fit.values.map (·.val) ++ fit.floats ++ fit.values.map c.viewNow ++ fit.parts o ++ #[h])
  let z := g.self.beta fit.params
  match pass with
  | none => after g c s fit o callee z
  | some (s', le) => finishLoop g c s fit s' le o callee z

/-- Go on after a call that gives `z`, by the theorem `callee` about it. -/
partial def after (g : Run) (c : Point) (s : Expr) (fit : Fit) (o : Outcomes) (callee z : Expr) (loop : Option Expr := none) : X Res := do
  if let some same := fit.same then
    -- The call with its payloads in the form that the theorem uses.
    let s' := mkAppN s.getAppFn (s.getAppArgs.set! 6 fit.call)
    let r ← after g c s' { fit with same := none } o callee z
    let F ← withLocalDeclD `call (mkConst ``Control) fun x => mkLambdaFVars #[x] (mkAppN s.getAppFn (s.getAppArgs.set! 6 x))
    let h ← mkLambdaFVars g.around (← mkCongrArg F same)
    let (S, S') := (← mkLambdaFVars g.around s, ← mkLambdaFVars g.around s')
    return { r with proof := mkAppN (mkConst ``Ends.at_) #[g.world, g.config, S, S', ← g.post r.out, h, r.proof] }
  -- A loop can't split on its result: what it returned is what the method returns.
  let (z, form) ← if loop.isSome then pure (z, .plain) else headForm z
  let own := if o.returned.changes then fit.values[0]?.bind fun v => v.own.map fun (s, _) => (v.val, s) else none
  match form with
  | .splits x => return ← splitVariable g c s x
  | .cond q => if o.throws then
      let b ← simpWith c.known q
      let same ← b.getProof' q
      let decided (c : Point) (sign : Bool) (h : Expr) : X Res := do
        let h ← mkAppM ``Eq.mpr #[← if sign then pure same else mkCongrArg (mkConst ``Not) same, h]
        let #[_, _, inst, x, y] := z.getAppArgs | throwError "not a condition"
        let eq ← mkAppOptM (if sign then ``ite_eq_left else ``ite_eq_right) #[some q, some inst, some h, none, some x, some y]
        let z' := if sign then x else y
        let P ← withLocalDeclD `z o.type fun z => do
          mkLambdaFVars #[z] (← endsE g.world g.config g.around (startE g.world g.config c.heap fit.call g.around) (← o.post g.world c.heap z own))
        after g c s fit o (← mkEqMP (← mkCongrArg P eq) callee) z'
      if b.expr.isConstOf ``True then return ← decided c true (mkConst ``True.intro)
      if b.expr.isConstOf ``False then return ← decided c false (mkConst ``not_false)
      if let some (_, sign, h) := c.known.find? (·.1 == b.expr) then return ← decided c sign h
      return ← splitOn g c s b.expr decided
  | .plain => pure ()
  if o.throws && !z.isAppOf ``Except.ok && !z.isAppOf ``Except.error then return ← splitResult g c s fit o callee z
  let a := s.getAppArgs
  let around := g.around
  let F ← mkLambdaFVars around a[3]!
  let exceptions ← mkLambdaFVars around a[4]!
  let E ← o.returned.relation g.world c.heap own
  let α := o.returned.type
  let H := o.leaves g.world c.heap own
  let withHeap (heap control : Expr) (e : Option Expr := none) : Expr :=
    let a := (a.set! 2 heap).set! 6 control
    mkAppN s.getAppFn (match e with | none => a | some e => a.set! 4 (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Val) e a[4]!))
  let returning (v : Expr) := mkApp (mkConst ``Control.returning) v
  -- `k c heap` proves the claim about the state after the call, for the heap it leaves.
  let onHeap (body : Expr → MetaM Expr) (k : Point → Expr → X (Expr × Expr)) : X (Expr × Expr) := do
    if let some (_, s) := own then
      return ← withLocalDeclD `heap heapTy fun heap => withLocalDeclD `he (H.beta #[heap]) fun he => do
        let c ← if !(o.returned matches .update _) then c.touched heap s he
          else if c.changed.any (!·.grows) then c.called heap s he
          else c.touched heap s (mkAppN (mkConst ``Heap.Touched.of_changed) #[g.world, c.heap, heap, s, he])
        let (out, pf) ← k c heap
        if out.containsFVar heap.fvarId! then throwError "the result mentions a heap"
        return (out, ← mkLambdaFVars #[heap, he] pf)
    if o.allocates then
      return ← withLocalDeclD `heap heapTy fun heap => withLocalDeclD `he (H.beta #[heap]) fun he => do
        let c' := if o.count.isNone then c.onto heap he none #[] else
          c.onto heap (.proj ``And 0 he) o.count #[.proj ``And 1 he]
        let (out, pf) ← k c' heap
        if out.containsFVar heap.fvarId! then throwError "the result mentions a heap"
        return (out, ← mkLambdaFVars #[heap, he] pf)
    let (out, pf) ← k c c.heap
    let C ← withLocalDeclD `heap heapTy fun heap => do mkLambdaFVars #[heap] (← instantiateMVars (← body heap))
    return (out, mkAppN (mkConst ``same_heap) #[c.heap, C.replace fun e => if e.isConstOf `J2L.Import.outHere then some out else none, pf])
  let outHere := mkConst `J2L.Import.outHere
  -- The claim about the state after the call, before `out` is known.
  let claim (heap control : Expr) (e : Option Expr := none) : MetaM Expr := g.claim (withHeap heap control e) outHere
  let fix (out e : Expr) : Expr := e.replace fun e => if e == outHere then some out else none
  let c₀ := c
  let finish (x : Expr) (wrap : Expr → Expr) : X Res := do
    let forAll (heap : Expr) : MetaM Expr := withLocalDeclD `v (mkConst ``Val) fun v => do
      mkForallFVars #[v] (← mkArrow (mkApp3 E heap v x) (← claim heap (returning v)))
    let (out, pf) ← onHeap forAll fun c heap => do
      let valueClaim : MetaM Expr := withLocalDeclD `v (mkConst ``Val) fun v => do mkLambdaFVars #[v] (← claim heap (returning v))
      let exactly (v : Expr) (k : Expr → X Res) : X (Expr × Expr) := do
        let v' ← (nf (mkConst ``Val) v).run' none
        let r ← k (withHeap heap (returning v'))
        return (r.out, mkAppN (mkConst ``same_val) #[v, fix r.out (← valueClaim), r.proof])
      let plain (returned : Returned) (x : Expr) (c : Point) : X (Expr × Expr) := match returned with
      | .number ty => do
        let v ← mkAppOptM ``JuliaPrim.val #[some ty.E, none, some g.world, some x]
        let some e := encoding? ty | exactly v (number g c s)
        withLocalDeclD `bits e.bits fun bits => do
          let eq ← mkEq (mkApp (mkConst e.read) bits) x
          withLocalDeclD `decoded eq fun h => do
            let v ← (nf (mkConst ``Val) (mkApp (← kw v).appFn! bits)).run' none
            let t := withHeap heap (returning v)
            let r ← decodedResult g t (← go g c t) #[h]
            if r.out.containsFVar bits.fvarId! then throwError nanReason
            return (r.out, mkApp4 (mkConst e.cover) g.world x (fix r.out (← valueClaim)) (← mkLambdaFVars #[bits, h] r.proof))
      | .raw => exactly x (number g c s)
      | .nothing => exactly (mkApp (mkConst ``nothingVal) g.world) (go g c)
      | .object view =>
        withLocalDeclD `v valTy fun v => withLocalDeclD `h (mkApp3 (mkConst view.at_) heap v x) fun h => do
          let c := { c with views := c.views.push { heap, val := v, tree := x, proof := h, view } }
          let r ← go g c (withHeap heap (returning v))
          if r.out.containsFVar v.fvarId! then throwError identityReason
          return (r.out, ← mkLambdaFVars #[v, h] r.proof)
      | .update _ | .change .. => throwError "a change in a change"
      match o.returned with
      | .change view result =>
        let some (a, s) := own | throwError "it changes an unknown object"
        let pair := result.filter (!· matches .nothing)
        let (first, tree) := match pair, x.getAppFnArgs with
          | none, _ => (x, x)
          | some _, (``Prod.mk, #[_, _, x, y]) => (x, y)
          | some r, _ => (mkApp3 (mkConst ``Prod.fst [0, 0]) r.type view.type x, mkApp3 (mkConst ``Prod.snd [0, 0]) r.type view.type x)
        withLocalDeclD `parts listNat fun s' => do
          let allows : Changes := { start := c₀.heap, parts := s, grows := true, proof := s }
          withLocalDeclD `newer (← allOf s' allows.allows) fun newer => withLocalDeclD `h (mkAppN (mkConst view.owns) #[heap, a, tree, s']) fun h => do
            let proof := mkAppN (mkConst view.forget) #[heap, a, tree, s', h]
            let c := { c with parts := c.parts.push newer, views := c.views.push { heap, val := a, tree, proof, view, own := some (s', h) } }
            let size := heapSize c₀.heap
            match pair with
            | none =>
              let v := if result.isNone then a else mkApp (mkConst ``nothingVal) g.world
              let v' ← (nf (mkConst ``Val) v).run' none
              let r ← go g c (withHeap heap (returning v'))
              return (r.out, mkAppN (mkConst ``same_changed) #[view.type, mkConst view.owns, v, a, s, size, heap, x, fix r.out (← valueClaim), ← mkLambdaFVars #[s', newer, h] r.proof])
            | some result =>
              let (out, pf) ← plain result first c
              return (out, mkAppN (mkConst ``same_change) #[result.type, view.type, ← result.relation g.world c₀.heap none, mkConst view.owns, a, s, size, heap, x,
                fix out (← valueClaim), ← mkLambdaFVars #[s', newer, h] pf])
      | .update view =>
        let some (a, s) := own | throwError "it changes an unknown object"
        withLocalDeclD `h (mkAppN (mkConst view.owns) #[heap, a, x, s]) fun h => do
          let proof := mkAppN (mkConst view.forget) #[heap, a, x, s, h]
          let c := { c with views := c.views.push { heap, val := a, tree := x, proof, view, own := some (s, h) } }
          let v ← (nf (mkConst ``Val) (mkApp (mkConst ``nothingVal) g.world)).run' none
          let r ← go g c (withHeap heap (returning v))
          let C := fix r.out (← valueClaim)
          return (r.out, mkAppN (mkConst ``same_update) #[g.world, α, mkConst view.owns, a, s, heap, x, C, ← mkLambdaFVars #[h] r.proof])
      | returned => plain returned x c
    return { out, proof := mkAppN (wrap out) #[callee, pf] }
  if let some S := loop then
    let r ← finish z fun _ => mkConst ``loop_ok
    let #[callee, pf] := r.proof.getAppArgs | throwError "proof"
    return { r with proof := mkAppN (mkConst ``loop_ok) #[g.world, g.config, S, ← g.post r.out, α, H, E, z, callee, pf] }
  let #[f, args] := a[6]!.getAppArgs | throwError "not a call"
  let common (out : Expr) : MetaM (Array Expr) := do
    return #[g.world, g.config, ← g.post out, α, H, E, c.heap, f, args, F, exceptions]
  if !o.throws then
    let r ← finish z fun _ => mkConst ``call_ok
    let #[callee, pf] := r.proof.getAppArgs | throwError "proof"
    return { r with proof := mkAppN (mkConst ``call_ok) ((← common r.out) ++ #[z, callee, pf]) }
  match z.getAppFnArgs with
  | (``Except.ok, #[_, _, x]) =>
    let r ← finish x fun _ => mkConst ``call_ok'
    let #[callee, pf] := r.proof.getAppArgs | throwError "proof"
    return { r with proof := mkAppN (mkConst ``call_ok') ((← common r.out) ++ #[z, x, ← mkEqRefl z, callee, pf]) }
  | (``Except.error, #[_, _, e]) =>
    let ex := mkConst ``Val
    let named (v : Expr) : MetaM Expr := do
      mkEq (mkApp2 (mkConst ``typeNameOf) g.world v) (← mkAppM ``Option.some #[mkApp (mkConst ``JuliaError.typeName) e])
    let unwinding (v : Expr) := mkApp (mkConst ``Control.unwinding) v
    let forAll (heap : Expr) : MetaM Expr := withLocalDeclD `v ex fun v => do
      mkForallFVars #[v] (← mkArrow (← named v) (← claim heap (unwinding v) (some v)))
    let (out, pf) ← onHeap forAll fun c heap => withLocalDeclD `v ex fun v => do
      let q ← named v
      withLocalDeclD `hv q fun hv => do
        let r ← go g { c with known := (q, true, hv) :: c.known } (withHeap heap (unwinding v) (some v))
        return (r.out, ← mkLambdaFVars #[v, hv] r.proof)
    return { out, proof := mkAppN (mkConst ``call_error) ((← common out) ++ #[z, e, ← mkEqRefl z, callee, pf]) }
  | _ => throwError "a result that is neither a value nor an exception"

/-- Go on after a call that gives `z`, for each way in which it can end. -/
partial def splitResult (g : Run) (c : Point) (s : Expr) (fit : Fit) (o : Outcomes) (callee z : Expr) : X Res := do
  let (error, α) := (mkConst ``JuliaError, o.returned.type)
  let own := if o.returned.changes then fit.values[0]?.bind fun v => v.own.map fun (s, _) => (v.val, s) else none
  let claim (z : Expr) : MetaM Expr := do
    endsE g.world g.config g.around (startE g.world g.config c.heap fit.call g.around) (← o.post g.world c.heap z own)
  let end_ (name : Name) (ty : Expr) (ctor : Name) : X Res := withLocalDeclD name ty fun x => do
    let z := mkApp3 (mkConst ctor [0, 0]) error α x
    withLocalDeclD `h (← claim z) fun h => do
      let r ← after g c s fit o h z
      if r.out.containsFVar h.fvarId! then throwError "the result mentions a hypothesis"
      return { out := ← mkLambdaFVars #[x] r.out, proof := ← mkLambdaFVars #[x, h] r.proof }
  let names := g.pattern.params.map (·.1)
  let result := (#[`x, `y, `z, `w].find? (!names.contains ·)).getD `result
  let [ok, failed] ← ways g [end_ result α ``Except.ok, end_ `e error ``Except.error] | throwError "two ends"
  let some e := g.outcomes | throwError "outcomes unknown"
  let β := e.returned.type
  -- An exception that nothing catches is the result.
  let passes := e.throws && failed.out == .lam `e error (mkApp3 (mkConst ``Except.error [0, 0]) error β (.bvar 0)) .default
  let out ← if !passes then
      pure (mkAppN (mkConst ``Except.casesOn [1, 0, 0]) #[error, α, .lam `z o.type e.type .default, z, failed.out, ok.out])
    else if α == β && ok.out == .lam `x α (mkApp3 (mkConst ``Except.ok [0, 0]) error α (.bvar 0)) .default then pure z
    else mkAppM ``Bind.bind #[z, ok.out]
  let motive ← withLocalDeclD `z o.type fun z' => do
    mkLambdaFVars #[z'] (← mkArrow (← claim z') (← g.claim s (out.replace fun e => if e == z then some z' else none)))
  return { out, proof := mkAppN (mkConst ``Except.casesOn [0, 0, 0]) #[error, α, motive, z, failed.proof, ok.proof, callee] }

/-- Go into the method that is called. -/
partial def enter (g : Run) (c : Point) (s : Expr) : X Res := do
  let a := s.getAppArgs
  let (w, heap) := (a[0]!, a[2]!)
  let #[f, args] := a[6]!.getAppArgs | throwError "not a call"
  let resultTy (α : Expr) := mkApp (mkConst ``Result) α
  let typesTy := resultTy (listTy (mkConst ``JType))
  let all := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Val) f args
  let types ← mkAppM ``List.mapM #[mkApp2 (mkConst ``dispatchType) w heap, all]
  resolve g c s typesTy types fun c ts h₁ => do
    unless ts.isAppOf ``Result.ok && closed ts do throwError "the types of the arguments are not known"
    let ts := ts.appArg!
    let idsTy := resultTy (listTy (mkConst ``Nat))
    resolve g c s idsTy (mkApp3 (mkConst ``candidateMethods) w heap f) fun c ids h₂ => do
      unless ids.isAppOf ``Result.ok do refuse s "a method table is missing"
      let ids := ids.appArg!
      let some (r, h₃) ← (mostSpecificLemma s ids ts : M _) | refuse s "no method matches the call"
      let pair := r.getAppArgs
      let (id, params) := (pair[2]!, pair[3]!)
      if ← isReturnTypeMethod w id then return ← resolve g c s stateTy (runE 1 s) fun c t pf => next g c s t pf
      let hd := mkAppN (mkConst ``dispatch_of) #[w, heap, f, args, ts, ids, r, h₁, h₂, h₃]
      let frameTy := resultTy (mkConst ``Frame)
      resolve g c s frameTy (mkAppN (mkConst ``makeFrame) #[w, heap, id, f, args, params]) fun c fr hf => do
        unless fr.isAppOf ``Result.ok do
          let (``Result.gap, #[_, why]) := fr.getAppFnArgs | throwError "no frame"
          refuseGap s why (some (heap, f, args))
        let frame := fr.appArg!
        let frames := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Frame) frame a[3]!
        let t := mkAppN (mkConst ``State.mk) ((a.set! 3 frames).set! 6 (mkConst ``Control.running))
        let true_ := rflE (mkConst ``Bool) (mkConst ``true)
        let false_ := rflE (mkConst ``Bool) (mkConst ``false)
        next g c s t <| mkAppN (mkConst ``step_call) (a[:6].toArray ++ #[f, args] ++ a[7:].toArray ++
          #[id, params, frame, true_, hd, false_, mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) (mkConst ``Val)) (mkApp (mkConst ``Option.none [0]) (mkConst ``Val)), hf])

/-- Prove a theorem for the calls of `p`, if that is possible. Otherwise say what to put in `RunState.failed`. -/
partial def summarize? (world : Expr) (p : Pattern) : X (Except (Option MessageData) Summary) := do
  let before ← get
  try
    let m ← summarize world p none
    modify fun s => { s with summaries := s.summaries.push m }
    return .ok m
  catch e =>
    trace[julia.summary] "{e.toMessageData}"
    if e.isRuntime then throw e
    return .error (if (← get).now.recursive && !p.values.isEmpty then some e.toMessageData else none)
  finally modify fun s => { s with active := before.active, now := before.now }

/-- Prove a theorem for the calls of `p`. The function in it is called `name` if there is one. -/
partial def summarize (world : Expr) (p : Pattern) (name : Option Name) (expected : Option View := none) : X Summary :=
  withLCtx {} {} <| withLocalDeclsDND nanDecls fun choices => do
    let config := mkAppN (mkConst ``withNaNs) (#[world] ++ choices)
    withTheReader Cfg (fun cfg => { cfg with config }) (summarizeWith world config choices p name expected)

partial def summarizeWith (world config : Expr) (choices : Array Expr) (p : Pattern) (name : Option Name) (expected : Option View) : X Summary := do
  let n := (← get).tried + 1
  modify fun s => { s with active := p :: s.active, now := {}, tried := n }
  let run (o : Option Outcomes) (recursive : Bool) : X (Expr × Expr) := do
    let selfTy ← withLocalDeclsDND p.params fun ps => mkForallFVars ps (match o with | some o => o.type | none => mkConst ``Unit)
    withLocalDeclD `self selfTy fun self => withLocalDeclsDND p.params fun ps => withLocalDeclD `heap heapTy fun heap => do
      withLocalDeclsDND (p.values.map fun _ => (`v, valTy)) fun vals => p.withFloats ps fun raw decoded => do
        withLocalDeclsDND ((p.values.zip vals).map fun ((v, tree), a) => (`h, mkApp3 (mkConst v.at_) heap a (tree.beta ps))) fun hs => do
          let views := (p.values.zip (vals.zip hs)).map fun ((view, tree), val, proof) =>
            { heap, val, tree := tree.beta ps, proof, view : Viewed }
          let m ← measure p ps
          let ihTy ← match (if recursive then o else none), m with
            | some o, some m => p.theorem_ world config o (fun ps => return mkAppN self ps) (less := some m)
            | _, _ => pure (mkConst ``True)
          let more ← match (← get).now.memory with
            | none => pure #[]
            | some k => pure #[(`tidy, tidyE world heap), (`room, ← roomE heap k)]
          let changes := (← get).now.changes
          let withParts (k : Option (Expr × Expr) → X (Expr × Expr)) : X (Expr × Expr) :=
            if changes then p.withParts heap vals ps fun s h => k (some (s, h)) else k none
          withLocalDeclsDND more fun more => withParts fun own => withLocalDeclD `ih ihTy fun ih => withLocalDeclsDND aroundDecls fun around => do
            let views := match own with
              | some own => views.map fun v => { v with own := some own }
              | none => views
            let g : Run := { world, config, choices, pattern := p, around, start := heap, outcomes := o, expected, self, own := own.map fun (s, _) => (vals[0]!, s) }
            let grows := (← get).now.grows
            let changed := own.map fun (s, _) =>
              Changes.mk heap s grows (mkApp3 (mkConst (if grows then ``Heap.Touched.refl else ``Heap.Changed.refl)) world heap s)
            let c : Point := {
              world, heap, views, changed
              older := #[(heap, mkApp2 (mkConst ``Heap.Grown.refl) world heap)]
              params := ps, tidy := more[0]?, sizes := more[1:].toArray
              ih := if recursive then some ih else none }
            let s := p.state world config heap ps vals raw around
            let r ← decodedResult g s (← if p.loop.isSome then go g c s else enter g c s) decoded
            let used (x : Expr) := r.out.containsFVar x.fvarId!
            if vals.any used then throwError identityReason
            if raw.any used || choices.any used then throwError nanReason
            let value ← mkLambdaFVars (#[self] ++ ps) r.out
            let parts := match own with
              | some (s, h) => #[s, h]
              | none => #[]
            let proof ← mkLambdaFVars (#[self] ++ ps ++ #[heap] ++ vals ++ raw ++ decoded ++ hs ++ more ++ parts ++ #[ih]) r.proof
            return (value, proof)
  let rec attempt (o : Option Outcomes) (n : Nat) : X (Outcomes × Expr × Expr) := do
    let state ← getThe St
    let recursive := (← get).now.recursive
    let memory := (← get).now.memory
    let changes := ((← get).now.changes, (← get).now.grows)
    let loops := (← get).now.loops
    let r ← try some <$> run o recursive catch e => do
      if (← get).now.loops == loops && (← get).now.wanted.isNone && (← get).now.recursive == recursive && (← get).now.memory == memory && ((← get).now.changes, (← get).now.grows) == changes then throw e
      pure none
    if let (some o, some r) := (o, r) then return ({ o with memory := (← get).now.memory }, r)
    if n > 0 && (← get).now.loops != loops then
      modify fun s => { s with now.recursion := false, now.steps := 0 }
      return ← attempt o (n - 1)
    if n > 0 && (((← get).now.changes, (← get).now.grows) != changes || (← get).now.wanted.isNone && o.isNone && (← get).now.memory != memory) then
      modify fun s => { s with now.recursion := false, now.steps := 0 }
      return ← attempt none (n - 1)
    let some o := (← get).now.wanted <|> o | throwError "it never returns"
    if n == 0 then throwError "its outcomes are unclear"
    modifyThe St fun s => { s with count := max s.count state.count }
    modify fun s => { s with now.wanted := none, now.recursion := false, now.steps := 0 }
    attempt (some o) (n - 1)
  let (o, value, proof) ← attempt none 40
  let recursive := (← get).now.recursive
  -- The caller may go on to fill in a new object, and a view does not say everything about it. But when dispatch
  -- splits on the arguments of an immutable type's constructor, a theorem saves the caller all the combinations.
  let constructs := (← get).now.splits && !o.allocates && isConstructorApp (← getEnv) value.getLambdaBody
  if name.isNone && !recursive && !constructs && o.returned matches .object _ then throwError "it returns an object"
  -- The caller sees more of the object than its view says, for example which fields are as before.
  if name.isNone && !recursive && o.returned matches .change .. then throwError "it changes an object once"
  let selfName ← match name with
    | some name => pure name
    | none => do
      let base := (← readThe Cfg).base ++ Name.mkSimple (← if p.loop.isSome then pure "loop" else calleeName world p.shape)
      let taken := (← getEnv).contains (base ++ `_run) || (← getEnv).contains base
      pure (if taken then base.appendAfter s!"_{n}" else base)
  let thm := selfName ++ `_run
  let add (type value : Expr) : X Unit := withOptions (Elab.async.set · false) do
    addDecl (.thmDecl { name := thm, levelParams := [], type := ← mkForallFVars choices (← instantiateMVars type),
                        value := ← mkLambdaFVars choices (← instantiateMVars value) })
  -- The frame in a loop also has numbers and values that no later statement reads.
  let live ← if p.loop.isSome then liveParams p.params.size value else pure (Array.range p.params.size)
  if live.any fun i => p.params[i]!.2.isConstOf ``Val then throwError identityReason
  let ofLive (f : Array Expr → Array Expr → MetaM Expr) : MetaM Expr := withLocalDeclsDND p.params fun ps => f (live.map (ps[·]!)) ps
  let selfTy ← ofLive fun live _ => mkForallFVars live o.type
  -- The same function, applied to all parameters.
  let f ← if live.size == p.params.size then pure (mkConst selfName) else
    ofLive fun live ps => mkLambdaFVars ps (mkAppN (mkConst selfName) live)
  let unused := mkApp (mkConst ``Inhabited.default [1]) (← ofLive fun _ ps => mkForallFVars ps o.type)
  let done : X Summary := do
    let defined := recursive || name.isSome
    let value ← if defined then pure f else instantiateMVars (value.beta #[f])
    return { pattern := p, outcomes := o, value, function := if defined then some selfName else none, thm }
  if !recursive then
    -- The variable for the function does not occur.
    let value := value.bindingBody!.lowerLooseBVars 1 1
    if name.isSome then
      addDef selfName selfTy value
      enableRealizationsForConst selfName
    let result (ps : Array Expr) : MetaM Expr := return if name.isSome then mkAppN (mkConst selfName) ps else value.beta ps
    let type ← p.theorem_ world config o fun ps => result ps
    let pf ← withLocalDeclD `self selfTy fun self => do
      forallBoundedTelescope type (p.arity o) fun xs _ => do
        let body ← instantiateMVars (proof.beta (#[self] ++ xs ++ #[mkConst ``True.intro]))
        let body := if body.containsFVar self.fvarId! then body.replaceFVar self unused else body
        mkLambdaFVars xs body
    add type pf
    return ← done
  defineRecursive selfName selfTy (← if live.size == p.params.size then pure (value.beta #[f]) else
    ofLive fun live ps => do mkLambdaFVars live (← Core.betaReduce (value.beta (#[f] ++ ps))))
  let type ← p.theorem_ world config o fun ps => return f.beta ps
  let k := p.arity o
  let pf ← forallBoundedTelescope type k fun xs _ => do
    let some m ← (measure p xs[:p.params.size].toArray : MetaM _) | throwError "no measure"
    let nat := mkConst ``Nat
    let motive ← withLocalDeclD `n nat fun n => forallBoundedTelescope type k fun ys claim => do
      let some m' ← measure p ys[:p.params.size].toArray | throwError "no measure"
      mkLambdaFVars #[n] (← mkForallFVars ys (← mkArrow (← mkEq m' n) claim))
    let step ← withLocalDeclD `n nat fun n => do
      let ihnTy ← withLocalDeclD `m nat fun m => do mkForallFVars #[m] (← mkArrow (← mkAppM ``LT.lt #[m, n]) (motive.beta #[m]))
      withLocalDeclD `ih ihnTy fun ihn => forallBoundedTelescope type k fun ys claim => do
        let ps := ys[:p.params.size].toArray
        let some mys ← measure p ps | throwError "no measure"
        withLocalDeclD `hm (← mkEq mys n) fun hm => do
          let ihTy ← p.theorem_ world config o (fun ps => return f.beta ps) (less := some mys)
          let ih ← forallBoundedTelescope ihTy (some (k + 1)) fun zs _ => do
            let less := zs[k]!
            let some mzs ← measure p zs[:p.params.size].toArray | throwError "no measure"
            let less ← mkAppM ``Nat.lt_of_lt_of_eq #[less, hm]
            mkLambdaFVars zs (mkAppN ihn (#[mzs, less] ++ zs[:k].toArray ++ #[← mkEqRefl mzs]))
          let raw := proof.beta (#[f] ++ ys ++ #[ih])
          let out := value.beta (#[f] ++ ps)
          let P ← withLocalDeclD `z o.type fun z => do
            let around := claim.getAppArgs
            let own := if o.returned.changes then some (ys[p.params.size + 1]!, ys[k - 2]!) else none
            mkLambdaFVars #[z] (mkAppN claim.getAppFn (around.set! 3 (← o.post world ys[p.params.size]! z own)))
          let some unfold ← getUnfoldEqnFor? selfName (nonRec := true) | throwError "no equation for {selfName}"
          let eq := mkApp2 (mkConst ``id [0]) (← mkEq (f.beta ps) out) (mkAppN (mkConst unfold) (live.map (ps[·]!)))
          mkLambdaFVars (#[n, ihn] ++ ys ++ #[hm]) (← mkEqMPR (← mkCongrArg P eq) raw)
    let whole := mkAppN (mkConst ``Nat.strongRecOn [0]) #[motive, m, step]
    mkLambdaFVars xs (mkAppN whole (xs ++ #[← mkEqRefl m]))
  add type pf
  done

end

/-! ## The command -/

/-- `julia_function f (t : Tree) (n : Int64) := world v` defines the readable function `f` for
the Julia function `v` of `world`, and proves `f.agrees`. Write `v [x, y]` to say how the
arguments are stored, for types that have no standard form; the Julia values of arguments with a
view are `v`, or `v1`, `v2` and so on if there are several. `returns T` says which Lean type stands for the result,
where a value can have several. -/
syntax (name := juliaFunction) "julia_function " ident bracketedBinder* (&" returns " term:max)? " := " ident term:max (term:max)? : command

/-- The variables of `julia_function` name the parameters of a theorem, so none is unused. -/
@[unused_variables_ignore_fn] def ignoreVariables : Lean.Linter.IgnoreFunction := fun _ stack _ =>
  stack.any fun (s, _) => s.isOfKind ``juliaFunction

/-- A call returns a value representing `x`, or unwinds with an exception of the given Julia type. -/
def _root_.J2L.CallReturnsOrThrows {α : Type} [JuliaPrim α] (w : World) (f : Val) (args : List Val)
    (heap : Heap) (z : Except JuliaError α) (heap' : Heap) (cfg : J2L.Config := J2L.Config.forWorld w) : Prop :=
  match z with
  | .ok x => ∃ v, CallReturns w f args heap v heap' cfg ∧ JuliaPrim.represents w x v
  | .error e => ∃ v, typeNameOf w v = some e.typeName ∧ ∀ k : Around, ∃ n, run n (k.calling w heap f args cfg) =
      { k.returning w heap' v cfg with exceptions := v :: k.exceptions, control := .unwinding v }

theorem returns_or_throws_of {w : World} {cfg : J2L.Config} {f : Val} {args : List Val} {heap : Heap}
    {α : Type} [JuliaPrim α] {z : Except JuliaError α} {H : Heap → Prop}
    (h : Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, a, b, c, .call f args, d, e, g⟩) (GivesOrThrows w H (IsPrim w) z)) :
    ∃ heap', CallReturnsOrThrows w f args heap z heap' cfg ∧ H heap' := by
  obtain ⟨_, heap', ⟨hh, hv⟩, hr⟩ := h
  refine ⟨heap', ?_, hh⟩
  cases z <;> obtain ⟨v, rfl, he⟩ := hv
  · exact ⟨v, he, fun k => hr k.rest k.exceptions k.scope k.muladds k.nextTVar k.bindings⟩
  · exact ⟨v, fun k => hr k.rest k.exceptions k.scope k.muladds k.nextTVar k.bindings, he⟩

theorem _root_.J2L.CallReturnsOrThrows.closed {w : World} {f : Val} {args : List Val} {heap : Heap}
    {α : Type} [JuliaPrim α] {z : Except JuliaError α} {H : Heap → Prop}
    (h : ∃ heap', CallReturnsOrThrows w f args heap z heap' ∧ H heap') :
    ∃ enough, ∀ fuel, enough ≤ fuel → J2L.Ends w z ⟨(runOn w heap fuel f args).outcome, (runOn w heap fuel f args).heap, True⟩ ∧ H (runOn w heap fuel f args).heap := by
  obtain ⟨heap', hr, hh⟩ := h
  cases z with
  | ok x =>
    obtain ⟨v, h, hv⟩ := hr
    obtain ⟨n, hn⟩ := h.closed
    refine ⟨n, fun fuel hf => ?_⟩
    obtain ⟨ho, he⟩ := hn fuel hf
    rw [ho, he, observedReturn, JuliaPrim.concrete w x v hv]
    exact ⟨hv, hh⟩
  | error e =>
    obtain ⟨v, hv, h⟩ := hr
    obtain ⟨n, hn⟩ := h (.none w)
    refine ⟨n + 1, fun fuel hf => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.le.dest hf
    have h₁ : run (n + 1) ((Around.none w).calling w heap f args) =
        { (Around.none w).returning w heap' v with exceptions := [v], control := .finished (.threw v) } := by
      rw [run_add, hn]; rfl
    unfold runOn
    rw [run_add, h₁, run_finished m _ (.threw v) rfl]
    exact ⟨⟨v, rfl, hv⟩, hh⟩

/-- A call returns a value that stands for `x` by `At`, or unwinds with an exception of the given Julia type. -/
def _root_.J2L.CallGivesOrThrows {α : Type} (w : World) (At : Heap → Val → α → Prop) (f : Val) (args : List Val)
    (heap : Heap) (z : Except JuliaError α) (heap' : Heap) (cfg : J2L.Config := J2L.Config.forWorld w) : Prop :=
  match z with
  | .ok x => ∃ v, CallReturns w f args heap v heap' cfg ∧ At heap' v x
  | .error e => ∃ v, typeNameOf w v = some e.typeName ∧ ∀ k : Around, ∃ n, run n (k.calling w heap f args cfg) =
      { k.returning w heap' v cfg with exceptions := v :: k.exceptions, control := .unwinding v }

theorem gives_or_throws_of {w : World} {cfg : J2L.Config} {f : Val} {args : List Val} {heap : Heap}
    {α : Type} {At : Heap → Val → α → Prop} {z : Except JuliaError α} {H : Heap → Prop}
    (h : Ends w cfg (fun a b c d e g => ⟨w, cfg, heap, a, b, c, .call f args, d, e, g⟩) (GivesOrThrows w H At z)) :
    ∃ heap', CallGivesOrThrows w At f args heap z heap' cfg ∧ H heap' := by
  obtain ⟨_, heap', ⟨hh, hv⟩, hr⟩ := h
  refine ⟨heap', ?_, hh⟩
  cases z <;> obtain ⟨v, rfl, he⟩ := hv
  · exact ⟨v, he, fun k => hr k.rest k.exceptions k.scope k.muladds k.nextTVar k.bindings⟩
  · exact ⟨v, fun k => hr k.rest k.exceptions k.scope k.muladds k.nextTVar k.bindings, he⟩

theorem _root_.J2L.CallGivesOrThrows.closed {w : World} {f : Val} {args : List Val} {heap : Heap}
    {α : Type} {At : Heap → Val → α → Prop} {z : Except JuliaError α} {H : Heap → Prop}
    (h : ∃ heap', CallGivesOrThrows w At f args heap z heap' ∧ H heap') :
    ∃ enough, ∀ fuel, enough ≤ fuel → (match z with
      | .ok x => ∃ v, (runOn w heap fuel f args).outcome = observedReturn v ∧ At (runOn w heap fuel f args).heap v x
      | .error e => ∃ v, (runOn w heap fuel f args).outcome = .threw v ∧ typeNameOf w v = some e.typeName) ∧
      H (runOn w heap fuel f args).heap := by
  obtain ⟨heap', hr, hh⟩ := h
  cases z with
  | ok x =>
    obtain ⟨v, h, hv⟩ := hr
    obtain ⟨n, hn⟩ := h.closed
    refine ⟨n, fun fuel hf => ?_⟩
    obtain ⟨ho, he⟩ := hn fuel hf
    exact ⟨⟨v, ho, he ▸ hv⟩, he ▸ hh⟩
  | error e =>
    obtain ⟨v, hv, h⟩ := hr
    obtain ⟨n, hn⟩ := h (.none w)
    refine ⟨n + 1, fun fuel hf => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.le.dest hf
    have h₁ : run (n + 1) ((Around.none w).calling w heap f args) =
        { (Around.none w).returning w heap' v with exceptions := [v], control := .finished (.threw v) } := by
      rw [run_add, hn]; rfl
    unfold runOn
    rw [run_add, h₁, run_finished m _ (.threw v) rfl]
    exact ⟨⟨v, rfl, hv⟩, hh⟩

/-- Statement and proof about the interpreter's call `f args`, from the summary `m`. -/
def agreement (m : Summary) (world f : Expr) (args : Array Expr → Array Expr → Expr) : MetaM (Expr × Expr) := do
  let k := m.pattern.arity m.outcomes
  forallBoundedTelescope (← getConstInfo m.thm).type (nanDecls.size + k) fun all _ => do
    let choices := all[:nanDecls.size].toArray
    let config := mkAppN (mkConst ``withNaNs) (#[world] ++ choices)
    let xs := all[nanDecls.size:].toArray
    let ps := xs[:m.pattern.params.size].toArray
    let heap := xs[ps.size]!
    let start := ps.size + 1 + m.pattern.values.size
    let vals := xs[ps.size + 1 : start].toArray
    let floats := m.pattern.floats
    let raw := xs[start : start + floats.size].toArray
    let decoded := xs[start + floats.size : start + 2 * floats.size].toArray
    let binders := choices ++ xs[:start].toArray ++ xs[start + 2 * floats.size:].toArray
    let ran := mkAppN (mkConst m.thm) all
    let x := m.value.beta ps
    let α := m.outcomes.returned.type
    let mut args := args ps vals
    for ((_, i), b) in floats.zip raw do
      let x := ps[i]!
      let v ← mkAppOptM ``JuliaPrim.val #[none, none, some world, some x]
      let actual := mkApp (← kw v).appFn! b
      args := args.replace fun t => if t == v then some actual else none
    let own := if m.outcomes.returned.changes then some (vals[0]!, xs[k - 2]!) else none
    -- That the object has these parts says more than its view.
    let view := xs[start + 2 * floats.size]!
    let (binders, ran) := match own with
      | none => (binders, ran)
      | some (_, s) => (binders.erase view, ran.replaceFVar view
          (mkAppN (mkConst m.pattern.values[0]!.1.forget) #[heap, vals[0]!, m.pattern.values[0]!.2.beta ps, s, xs[k - 1]!]))
    let H := m.outcomes.leaves world heap own
    if m.outcomes.throws && m.outcomes.returned matches .raw then
      throwError "a method that can throw must return a value that a Lean type describes"
    let (binders, proof) ← if m.outcomes.throws && !(m.outcomes.returned matches .number _) then do
        let At ← m.outcomes.returned.relation world heap own
        pure (binders, mkAppN (mkConst ``gives_or_throws_of) #[world, config, f, args, heap, α, At, x, H, ran])
      else match m.outcomes.returned, m.outcomes.allocates with
      | .number _, _ => do
        let inst ← synthInstance (mkApp (mkConst ``JuliaPrim) α)
        let thm := if m.outcomes.throws then ``returns_or_throws_of else ``returns_represented_of
        pure (binders, mkAppN (mkConst thm) #[world, config, f, args, heap, α, inst, x, H, ran])
      | .nothing, false => pure (binders, mkAppN (mkConst ``returns_nothing_of) #[world, config, f, args, heap, x, ran])
      | .object _, _ | .change .., _ =>
        let At ← m.outcomes.returned.relation world heap own
        pure (binders, mkAppN (mkConst ``returns_object_of) #[world, config, f, args, heap, α, At, x, H, ran])
      | .update v, _ =>
        pure (binders, mkAppN (mkConst ``returns_update_of) #[world, config, f, args, heap, α, mkConst v.owns, vals[0]!, xs[k - 2]!, x, H, ran])
      | _, _ => throwError "a result of this kind has no readable statement yet"
    let mut proof := proof
    for ((e, i), (b, h)) in (floats.zip (raw.zip decoded)).reverse do
      let C ← withLocalDeclD `v (mkConst ``Val) fun v => do
        let p := (← inferType proof).replace fun t =>
          if t.isAppOfArity ``Val.bits 3 && t.appArg! == b then some v else none
        mkLambdaFVars #[v] p
      proof := mkApp4 (mkConst e.cover) world ps[i]! C (← mkLambdaFVars #[b, h] proof)
    let type ← deltaExpand (← inferType proof) [``IsUpdate, ``IsChanged, ``IsChange, ``Stands].contains
    return (← mkForallFVars binders (← Core.betaReduce type), ← mkLambdaFVars binders proof)

/-- If `name` only calls a recursive helper: its equation with `name` in place of the helper, so
that the reader sees the recursion. The equation is proved by cases on the value it splits on. -/
partial def recursionEquation? (name : Name) : MetaM (Option (Expr × Expr)) := do
  if ← isRecursiveDefinition name then return none
  let some value := (← getConstInfo name).value? | return none
  lambdaTelescope value fun ps body => do
    let .const helper _ := body.getAppFn | return none
    unless ← isRecursiveDefinition helper do return none
    let args := body.getAppArgs
    let some unfold ← getUnfoldEqnFor? helper (nonRec := true) | return none
    let some (_, _, rhs) := (← instantiateForall (← inferType (mkConst unfold)) args).eq? | return none
    -- `helper args'` is `name ps'` if `args'` is `args` for other parameters.
    let fold (e : Expr) : MetaM (Option Expr) := do
      if !e.isAppOfArity helper args.size then return none
      let (xs, _, _) ← forallMetaTelescope (← inferType (mkConst name))
      let pattern := args.map (·.replaceFVars ps xs)
      unless ← (pattern.zip e.getAppArgs).allM fun (p, a) => isDefEq p a do return none
      let e' ← instantiateMVars (mkAppN (mkConst name) xs)
      return if e'.hasExprMVar then none else some e'
    let failed ← IO.mkRef false
    let rhs ← Meta.transform rhs (pre := fun e => do
      if e.getAppFn.isConstOf helper && e.getAppNumArgs == args.size then
        if let some e' ← fold e then return .continue e'
        failed.set true
      return .continue)
    if ← failed.get then return none
    let claim ← mkEq (mkAppN (mkConst name) ps) rhs
    return some (← mkForallFVars ps claim, ← mkLambdaFVars ps (← prove claim))
where
  /-- By `rfl` once every value that is split on is a constructor. -/
  prove (claim : Expr) : MetaM Expr := do
    let g ← mkFreshExprSyntheticOpaqueMVar claim
    close g.mvarId!
    instantiateMVars g
  close (g : MVarId) : MetaM Unit := g.withContext do
    let some (_, lhs, rhs) := (← g.getType).eq? | throwError "not an equation"
    let rhs ← whnfCore rhs
    if let some m ← matchMatcherApp? rhs then
      if let some x := m.discrs.find? (·.isFVar) then
        for s in ← g.cases x.fvarId! do close s.mvarId
        return
    g.assign (← mkEqRefl lhs)

@[command_elab juliaFunction] def elabJuliaFunction : Command.CommandElab := fun stx => do
  let `(julia_function $name $bs* $[returns $result]? := $world $f $[$stored]?) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ name.getId
  if (← getEnv).contains name then throwError "`{name}` is already declared"
  let ms ← Command.runTermElabM fun _ => withOptions (Elab.async.set · false) <| Term.elabBinders bs fun ps => do
    let world := mkConst (← realizeGlobalConstNoOverload world)
    let f ← instantiateMVars (← Term.elabTermEnsuringType f (mkConst ``Val))
    let .lit (.natVal globals) ← kw (mkApp (mkConst ``globalObjects) world) | throwError "Julia's global objects cannot be counted"
    let views ← ps.mapM fun x => do viewOf? (← inferType x)
    let expected ← match result with
      | some result => do viewOf? (← instantiateMVars (← Term.elabType result))
      | none => pure none
    let viewed := (ps.zip views).filterMap fun (x, v) => v.map (x, ·)
    withLocalDeclsDND (viewed.mapIdx fun i _ => (valueName viewed.size i, valTy)) fun vals => do
      let args ← match stored with
        | some stored => instantiateMVars (← Term.elabTermEnsuringType stored (mkApp (mkConst ``List [0]) (mkConst ``Val)))
        | none => mkListLit (mkConst ``Val) (← ps.toList.mapM fun x => do
            if let some i := viewed.findIdx? (·.1 == x) then return vals[i]!
            mkAppOptM ``JuliaPrim.val #[none, none, some world, some x])
      let args ← Term.levelMVarToParam args
      let call := mkApp2 (mkConst ``Control.call) f args
      let run : X (Array Summary × Expr × Expr) := do
        let call ← (nf (mkConst ``Control) call).run' none
        let (shape, items) := (callShape vals.contains call).run #[]
        let slots ← items.mapM fun
          | .value v => do
            let some i := vals.idxOf? v | throwError "an object that is not an argument"
            return .viewed viewed[i]!.2 (← mkLambdaFVars ps viewed[i]!.1)
          | .payload type _ b => do
            if closed b then return .fixed b
            if let some i := ps.idxOf? b then return .bits i
            let some ty ← tyFor? world type | throwError "cannot read{indentExpr b}"
            let some i := ps.findIdx? fun x => ty.stored x == b | throwError "cannot read{indentExpr b}"
            return .number ty i
        let params ← ps.mapM fun x => return (← x.fvarId!.getUserName, ← inferType x)
        let m ← summarize world { shape, slots, params } (some name) expected
        let argsOf ← mkLambdaFVars (ps ++ vals) args
        let (type, value) ← withLCtx {} {} <| agreement m world f fun ps vals => argsOf.beta (ps ++ vals)
        return ((← get).summaries.push m, type, value)
      let start : M (Array Summary × Expr × Expr) := do
        run.run' {}
      let ((ms, type, value), _) ← (start.run { world, base := name, globals, maxSteps := stepsPerMethod, unknownParts := true }).run {}
      let general := name ++ `agreesWithNaNs
      addDecl (.thmDecl { name := general, levelParams := [], type, value })
      let cfg := mkApp (mkConst ``Config.forWorld) world
      let defaults := #[mkApp (mkConst ``Config.nanChoice) cfg, mkApp (mkConst ``Config.negativeDefaultNaN) cfg]
      let type := (← instantiateForall type defaults).replace fun t =>
        if t.isAppOfArity ``withNaNs 3 then some cfg else none
      addDecl (.thmDecl { name := name ++ `agrees, levelParams := [], type, value := mkAppN (mkConst general) defaults })
      let bound := match ms.back?.bind (·.outcomes.memory) with
        | none => ""
        | some k => s!"\n\n`heap.size + {k} < 2 ^ 21` leaves room for {k} more objects below the interpreter's limit of about \
            two million objects. `heap.Tidy` requires each shared empty memory on the heap to have the form the runtime allocates."
      let action := if ms.back!.outcomes.throws then "returns the value or throws the type of exception" else "returns what"
      addDocStringCore (name ++ `agrees) s!"On any heap that holds the arguments, and whatever frames wait for it, the unmodified \
        interpreter's call {action} `{name}` says.{bound}"
      -- The same for a call that starts the machine.
      let (type, value) ← forallTelescope type fun xs claim => do
        let h := mkAppN (mkConst (name ++ `agrees)) xs
        let o := ms.back!.outcomes
        let pf ← match o.returned with
          | .number ty =>
            if o.throws then mkAppM ``CallReturnsOrThrows.closed #[h]
            else if (encoding? ty).isSome then mkAppM ``CallReturns.closed_represented #[h]
            else if o.allocates then mkAppM ``CallReturns.closed_grown #[← mkAppM ``returns_grown_of #[h]]
            else mkAppM ``CallReturns.closed #[← mkAppM ``returns_of #[h]]
          | _ => if o.throws then mkAppM ``CallGivesOrThrows.closed #[h] else mkAppM (if claim.isAppOf ``CallReturns then ``CallReturns.closed else
              if claim.appArg!.bindingBody!.isAppOf ``And then ``CallReturns.closed_grown else ``CallReturns.closed_represented) #[h]
        return (← mkForallFVars xs (← Core.betaReduce (← inferType pf)), ← mkLambdaFVars xs pf)
      addDecl (.thmDecl { name := name ++ `runs, levelParams := [], type, value })
      let axioms ← collectAxioms (name ++ `agrees)
      unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
        throwError "`{name}.agrees` depends on the axioms {axioms}"
      let addEquation (n : Name) (eq? : Option (Expr × Expr)) : TermElabM Expr := do
        let (type, value) ← match eq? with
          | some equation => pure equation
          | none => do
            let some unfold ← getUnfoldEqnFor? n (nonRec := true) | throwError "no equation for {n}"
            pure ((← getConstInfo unfold).type, mkConst unfold)
        addDecl (.thmDecl { name := n ++ `eq, levelParams := [], type, value })
        return type
      let type ← addEquation name (← recursionEquation? name)
      let mut hints := ""
      for helper in type.getUsedConstants do
        if helper != name && name.isPrefixOf helper && (← isRecursiveDefinition helper) then
          discard <| addEquation helper none
          hints := hints ++ s!"\nUse `#check @{helper}.eq` to see the recursive cases of `{helper}`."
      -- Constructors as in the view: `Ex.add l r`, not `l.add r`.
      let equation ← withOptions (pp.fieldNotation.set · false) <| forallTelescope type fun _ e => return (← ppExpr e).pretty
      if !hints.isEmpty then addDocStringCore (name ++ `eq) hints.trimAscii.toString
      addDocStringCore name s!"What the Julia function computes (`{name}.eq`):\n```\n{equation}\n```{hints}\n`{name}.agrees` ties it to the interpreter."
      logInfo m!"{equation}{hints}"
      return ms
  for m in ms do modifyEnv (summariesExt.addEntry · m)

end J2L.Import.Summarize
