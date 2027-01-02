import Lean.Elab.Tactic.Monotonicity
import Julia2Lean.Import.Arith
import Julia2Lean.Import.Does
import Julia2Lean.Import.Native
import Julia2Lean.Import.Payloads
import Julia2Lean.Import.Bits
import Julia2Lean.Import.FloatExtrema
import Julia2Lean.Import.FloatSigns
import Julia2Lean.Import.FloatCompare
import Julia2Lean.Import.FloatConvert
import Julia2Lean.Import.Result
import Julia2Lean.Import.FloatMuladd
import Julia2Lean.Import.VectorCopyRefs
import Julia2Lean.Import.StringAllocate
import Julia2Lean.Import.StringCompare
import Julia2Lean.Import.PointerLoad
import Julia2Lean.Import.VectorData
import Julia2Lean.Import.PlaceVector
import Julia2Lean.Import.InnerRun
import Julia2Lean.Import.MemoryRefs
import Julia2Lean.Import.UnionData

/-!
# Running the machine on unknown arguments

An untrusted program (in `MetaM`) runs `J2L.step` on states whose payloads are variables,
using the kernel's own evaluator. Every claim it makes becomes a theorem the kernel
checks: each machine step `run 1 s = s'` is proved by evaluation, and the lemmas of
`Does.lean` join the steps, the branches, the loops and the calls.

A method theorem describes a call in the heap reachable from its arguments. Callers use
the theorem by placing that heap in their own. Short calculations run in the caller.
-/

namespace J2L.Import

open Lean Meta

register_option julia.stepLimit : Nat := {
  defValue := 10000
  descr := "new interpreter steps per imported method before unfinished paths return `undefined`"
}
/-- The number of objects on the heap before a call: Julia's global state. -/
def globalObjects (w : World) : Nat := w.heap.length

/-- An empty memory has nothing to change, and no Julia code can change a `String`. -/
def neverChanges (w : World) : Option HeapObject → Bool
  | some { memory := some m, ty, .. } => m.length == 0 || typeEgal [] ty (stringType w)
  | _ => false

/-- The lowered statement where a path became undefined. -/
structure UndefinedAt where
  id : Nat
  method : String
  line : Nat
  reason : String
  deriving BEq, Inhabited

/-- A zero stage denotes the ordinary method body; generated bodies are numbered from one. -/
structure SimdBody where
  id : Nat
  stage : Nat
  first : Nat
  last : Nat
  reason : String

/-- An object of `home` that a run knows. `good` proves that `home` holds the vector or the mutable struct that it belongs to.
`memory` says that it is the memory of a vector. -/
structure Opened where
  /-- Its address in `home`. -/
  place : Expr
  good : Expr
  memory : Bool := false
  deriving Inhabited

/-- Which objects a state of the run knows, if the elements of an argument have objects (`Inner.lean`). -/
structure InnerView where
  home : Expr
  /-- How many objects are in front of `home`'s own ones, and how many of the arguments follow these. -/
  session : Nat
  own : Nat
  /-- The known objects behind those of the arguments: one of `home`, or one that the run made. -/
  opened : Array (Option Opened)
  keys : Expr
  /-- Variables for the tail of the heap and the addresses of the objects of `home`, and their equations. -/
  tail : Expr
  address : Expr
  tailEq : Expr
  addressEq : Expr
  /-- `View home keys` -/
  view : Expr
  deriving Inhabited

structure Cfg where
  world : Expr
  /-- The views that the states so far have had. -/
  views : List InnerView := []
  /-- Arrays of `home`, each with the claim about its elements and a proof of it. -/
  innerFacts : List (Expr × Expr × Expr) := []
  /-- The own objects of the arguments at the start, as functions of `InnerView.address`. -/
  innerObjects : Array Expr := #[]
  /-- The machine's type for an object of an element. -/
  rawType : Expr → MetaM (Option Expr) := fun _ => pure none
  /-- Do the arguments have objects? -/
  ownObjects : Bool := false
  config : Expr := mkApp (mkConst ``Config.forWorld) world
  /-- A variable in `config`, and the value it gets once the run depends on it. -/
  later : Option (Expr × Expr) := none
  /-- The theorems about single steps are named `base.1`, `base.2`, ... -/
  base : Name
  /-- Objects on the heap before the call: Julia's global state. -/
  globals : Nat
  /-- Those that are numeric tables of Base or a standard library. Runs may read them. -/
  tables : List Nat := []
  simdBodies : List SimdBody := []
  floatingArithmetic : NameSet := {}
  /-- A caller inside `@simd` may lie below the abstract stack of a method theorem. -/
  simdCaller : Option UndefinedAt := none
  /-- An exception handler in a caller below the method's own frames. -/
  catching : Bool := false
  numberRules : Option NumberRules := none
  /-- The Lean type for a Julia type, if there is one. -/
  leanType : Expr → MetaM (Option Expr) := fun _ => pure none
  /-- States may contain variables for whole parts of the machine, such as the heap. -/
  unknownParts : Bool := false
  /-- Proofs of Config.Plain and World.Closed for runs that can move objects. -/
  placement : Option (Expr × Expr) := none
  /-- Stop describing this call here so the caller can finish its other paths. -/
  stepEnd : Option Nat := none

/-- How a payload holds a loop variable: a number is itself, a Boolean is a byte, a string and a symbol are known by what
the machine has for them. -/
inductive Held where
  | number | bool | text | symbol
  deriving BEq, Inhabited

/-- What the readable version of a loop needs to know about one shape of its state. -/
structure LoopShape where
  /-- For each variable: its Julia type, its slot's name if it has one, and its payload
  one pass earlier, if that pass was explored on its own. -/
  types : Array Expr
  names : Array (Option Name)
  init : Array (Option Expr)
  deriving Inhabited

structure LoopInfo extends LoopShape where
  /-- For a sum of states, all shapes in order, including the initial one. -/
  variants : Array LoopShape := #[]

/-- One way in which a call can be over. -/
structure Ret where
  /-- The state, with every payload replaced by its position. -/
  shape : Expr
  /-- Those outside `vary` are functions of the arguments and of the positions in `vary`. -/
  payloads : Array Expr
  claims : Array Expr := #[]
  /-- The positions of the payloads that are not the same function of the arguments on every path, and of the
  numbers that Julia does not promise: how much memory a vector has, and where in it the elements start. -/
  vary : Array Nat
  /-- Which of these hold a `Bool`. -/
  held : Array Held
  /-- Is it unwinding, because of an exception? -/
  isError : Bool
  deriving Inhabited

/-- What the readable version of a call needs to know: the Julia types and the names of the arguments, and for each way
in which the call can be over the types of the payloads and the exception, if any. -/
structure CallInfo where
  name : String
  types : Array Expr
  names : Array (Option Name)
  rets : Array (Array Expr × Option Expr)
  deriving Inhabited

/-- A theorem about a method in its own heap. `pattern` gives the dependent payloads
as functions of the independent positions in `vary`; `I` records the storage assumptions. -/
structure Callee where
  id : Nat
  simdCaller : Option UndefinedAt := none
  catching : Bool := false
  shape : Expr
  pattern : Array Expr
  vary : Array Nat
  held : Array Held
  tys : List Expr
  E : Expr
  I : Expr
  claims : Array Expr
  rets : Array Ret
  neverOver : Bool := false
  /-- Steps available for a description that ran out of them, including in a nested call. -/
  cutAt : Option Nat := none
  T : Expr
  S : Expr
  R : Expr
  run : Expr
  prove : Expr
  info : Nat
  deriving Inhabited

/-- How the interpreter stores a value with a given layout: the machine's type for it, its `Coding`, the value `val x` of the
interpreter, and a proof of `Coding.StoresAt`. -/
structure Part where
  type : Expr
  coding : Expr
  val : Expr
  stores : Expr
  /-- The fields of a struct. -/
  fields : Option (List Part) := none
  alternatives : Option (Part × Part) := none
  deriving Inhabited

/-- The elements of a vector in memory. -/
structure Elements where
  type : Expr
  coding : Expr
  layout : Expr
  val : Expr
  stores : Expr
  part : Part
  /-- `Inhabited type` -/
  inhabited : Expr

/-- What the description of a call lacked. -/
inductive News where
  /-- Another way in which the call can be over, or a more general form of number `i`. -/
  | ret (i : Option Nat) (r : Ret)
  /-- Arguments that are different in a call inside. -/
  | arguments (vary : Array Nat)
  /-- A call of itself, before anything is known about how it can be over. -/
  | unknown

/-- One shape at a loop head. Positions in a group vary together. Other payloads
are fixed in the context outside the loop. -/
structure LoopVariant where
  shape : Expr
  payloads : Array Expr
  vary : Array (Array Nat) := #[]
  held : Array Held := #[]
  tys : List Expr := []
  /-- Claims about the payloads, written with `atPosition i`. -/
  invariants : Array Expr := #[]
  deriving Inhabited

/-- The theorem about a loop, for every state that its `variants` describe. -/
structure SolvedLoop where
  site : Expr
  ssa : Expr
  variants : Array LoopVariant
  invariant : Expr
  /-- `loop body` and its proof, both without the variables at the start. -/
  run : Expr
  proof : Expr

structure St where
  /-- The start state in normal form. -/
  start : Expr := default
  /-- Object roots that the caller can recognize in a returned heap. -/
  fixed : Array Nat := #[]
  nfs : Std.HashMap Expr Expr := {}
  /-- The method that Julia chooses, and its lemma, by the choice to make. -/
  dispatches : Std.HashMap Expr (Expr × Expr) := {}
  /-- For each method table used so far: the constant with the names in its signatures, and a proof. -/
  tables : Std.HashMap Expr (Expr × Expr) := {}
  /-- What `getglobal` does with its arguments, and a proof, both as functions of the heap and the configuration. -/
  globalReads : Std.HashMap Expr (Option (Expr × Expr)) := {}
  /-- What compiled code needs to choose methods. -/
  native : Option NativeWorld := none
  /-- `relationFuel world` and the proof of its value, shared by every choice. -/
  fuel : Option (Expr × Expr) := none
  count : Nat := 0
  explored : Nat := 0
  /-- Paths that ran out of steps, including those in a reused call theorem. -/
  cuts : Nat := 0
  /-- Step lemmas by the step they prove. -/
  steps : Std.HashMap Expr Expr := {}
  /-- The state after a state, and the lemma, for steps that did not split the run. -/
  next : Std.HashMap Expr (Expr × Expr) := {}
  /-- By the place of a run without its numbers and callers: the state after it, as a function of these, and the lemma. -/
  general : Std.HashMap Expr (Option (Expr × Expr)) := {}
  /-- Whether a method's code mentions a call of its own function at the same arity. -/
  selfCalls : Std.HashMap Expr Bool := {}
  /-- How many statements each method has. -/
  statements : Std.HashMap Expr Nat := {}
  /-- Is the method that runs for this function a short calculation on values? -/
  scalars : Std.HashMap Expr Bool := {}
  /-- For each heap the proof that it does not change when the objects of a call are put behind it. -/
  closedHeaps : Std.HashMap Expr Expr := {}
  /-- The statements and calls whose steps depend on the heap. -/
  onHeap : Std.HashSet Expr := {}
  /-- Comparisons on a path that were decided or found undecided. -/
  decided : Std.HashMap Expr (Option (Bool × Expr)) := {}
  /-- For a method body: its numbers of slots and statements, the slots that are dead at each statement, and a proof. -/
  deadSlots : Std.HashMap Expr (Option (Nat × Nat × Nat × Expr)) := {}
  /-- Claims about numbers and lengths that `prove?` proved or gave up on. -/
  proved : Std.HashMap Expr (Option Expr) := {}
  /-- Shapes, variables and invariants learned at a loop entry, for another run from the same state and facts. -/
  learnt : Std.HashMap Expr (Array LoopVariant) := {}
  elements : Std.HashMap Expr (Option Elements) := {}
  /-- `numbersIn` and `natural?`, and the numbers and facts for which the latter found nothing. -/
  numbers : Std.HashMap Expr (Array Expr) := {}
  naturals : Std.HashMap Expr (Expr × Expr × Expr) := {}
  unnatural : Std.HashSet Expr := {}
  /-- Bounds of numbers that are made with powers of two. -/
  bounds : Array Expr := #[]
  /-- Foreign calls on memory in the code so far, by their places. -/
  copies : Std.HashMap Expr (Option Expr) := {}
  /-- The variables of `withVariable`. -/
  variables : Std.HashMap Expr FVarId := {}
  found : Array LoopInfo := #[]
  /-- The loop to retry and its new shapes, groups of positions and invariants. -/
  widen : Option (Nat × Array LoopVariant) := none
  /-- Loop heads found so far, by their place: code after them ran again after an undecided branch. -/
  heads : Array (Nat × Expr × Expr) := #[]
  /-- Passes to run before describing a loop: one per time its first visit lacked a local
  variable that later passes have. -/
  peeled : Array (Nat × Expr × Expr) := #[]
  /-- Loops that are run pass by pass. -/
  unrolled : Array (Nat × Expr × Expr) := #[]
  /-- Calls that get a theorem of their own, with their payloads abstracted, and those of them that cannot do without. -/
  described : Array Expr := #[]
  /-- Calls that cannot have one. -/
  inlined : Array Expr := #[]
  /-- Calls that the current description, or the run outside of all descriptions, and those around it follow step by step. -/
  followed : Std.HashSet Expr := {}
  /-- How often each call returned: the run goes on once for each path through it. -/
  returns : Std.HashMap Nat Nat := {}
  /-- The calls that returned more than once, one entry for each time. -/
  repeated : Array Expr := #[]
  recursive : Array Expr := #[]
  callees : Array Callee := #[]
  called : Array CallInfo := #[]
  undefined : Array UndefinedAt := #[]
  /-- News about the call with this number. -/
  news : Option (Nat × News) := none
  ids : Nat := 0
  /-- Did the state of a loop change shape between two passes? -/
  reshaped : Bool := false
  /-- Is every way into a loop a loop of its own, without the SSA values that it computes again? Loops inside each other can
  need this. A run starts without it, because it changes the variables of a loop, which laws speak about. -/
  separate : Bool := false
  /-- The `Head.id` of each loop that has a second pass. -/
  repeating : Std.HashSet Nat := {}
  solved : Array SolvedLoop := #[]
  /-- How often something was found out that every run has to know from its start. -/
  revision : Nat := 0
  /-- Does the run depend on `Cfg.later`? -/
  needsLater : Bool := false

/-- What was found out, with `v` in the place of the variable `x`. -/
def St.instantiate (s : St) (x v : Expr) : St :=
  let r (e : Expr) := e.replaceFVar x v
  { s with
    nfs := {}, steps := {}, decided := {}, proved := {}, learnt := {}, naturals := {}, unnatural := {}, bounds := #[], found := #[], callees := #[], called := #[], solved := #[]
    next := s.next.fold (init := {}) fun m k (t, h) => m.insert (r k) (r t, r h)
    general := s.general.fold (init := {}) fun m k found => m.insert (r k) (found.map fun (t, h) => (r t, r h))
    variables := s.variables.fold (init := {}) fun m k x => m.insert (r k) x }

/-- How many normal forms a run remembers before it starts to collect them anew. -/
def mostForms : Nat := 100000

/-- What a run found out that holds for other arguments too: the methods that Julia chooses, and the steps for every number.
It speaks about the variables of `scope` only. -/
def St.forOthers (s : St) (scope : LocalContext) : St :=
  let within (e : Expr) := !e.hasAnyFVar (!scope.contains ·)
  let both (p : Expr × Expr) := within p.1 && within p.2
  { native := s.native, fuel := s.fuel, tables := s.tables, deadSlots := s.deadSlots, explored := s.explored
    dispatches := s.dispatches.filter fun k p => within k && both p
    globalReads := s.globalReads.filter fun k p => within k && p.all both
    general := s.general.filter fun k p => within k && p.all both
    onHeap := s.onHeap.filter within }

/-- After how many repetitions of what follows a call the calls get theorems, so that every path through them leads to one place. -/
def mostRepetitions : Nat := 32

abbrev M := ReaderT Cfg (StateRefT St MetaM)

private initialize pathFailure : InternalExceptionId ← registerInternalExceptionId `J2L.pathFailure
private initialize runFailure : InternalExceptionId ← registerInternalExceptionId `J2L.runFailure

/-- A failure of the interpreter on this path, as opposed to a failed attempt at a proof. -/
private def pathError (reason : String) : M α := do
  throw (.internal pathFailure (({} : KVMap).setString `reason reason))

/-- At the boundary of a run, an unhandled failure is a refusal with its original reason.
In particular, a proof about a linked structure has no undefined branch. -/
def runError (e : Exception) : Exception :=
  match e with
  | .internal id data =>
    if id == runFailure || id == pathFailure then .error .missing (data.getString `reason) else e
  | _ => e

/-- Reusing a step after a restart does not spend the budget again. -/
private def countStep : M Unit := do
  let limit := julia.stepLimit.get (← getOptions)
  if (← get).explored ≥ limit then
    pathError s!"following this path takes more than {limit} interpreter steps. Raise the limit with `set_option julia.stepLimit`"
  if (← read).stepEnd.any ((← get).explored ≥ ·) then
    modify fun st => { st with cuts := st.cuts + 1 }
    pathError "following this call would use the steps left for its caller. Raise the limit with `set_option julia.stepLimit`"
  modify fun st => { st with explored := st.explored + 1, nfs := if st.nfs.size > mostForms then {} else st.nfs }

private initialize nonlocalOp : InternalExceptionId ← registerInternalExceptionId `J2L.nonlocalOp

private def fatal (e : Exception) : Bool :=
  e.isRuntime || e.isInterrupt || match e with
    | .internal id _ => id == runFailure || id == nonlocalOp
    | _ => false

/-- Something was found out that the run has to know from its start. -/
def startAgain (why : String) (change : St → St) : M α := do
  modify fun s => let s := change s; { s with revision := s.revision + 1 }
  throwError why

initialize registerTraceClass `julia.run
initialize registerTraceClass `julia.calls

/-- Run `k`. With `trace.julia.run`, print its time and heartbeats, also when it fails. -/
def timed (part : String) (k : MetaM α) : MetaM α := do
  unless ← isTracingEnabledFor `julia.run do return ← k
  let time ← IO.monoMsNow
  let work ← IO.getNumHeartbeats
  try k finally
    trace[julia.run] "TIME {part}: {(← IO.monoMsNow) - time} ms, {((← IO.getNumHeartbeats) - work) / 1000000} M heartbeats"

/-- The string a closed term evaluates to. -/
partial def evalString (e : Expr) : MetaM String := do
  if let .lit (.strVal s) ← kw e then return s
  let rec chars (e : Expr) (s : String) : MetaM String := do
    match (← kw e).getAppFnArgs with
    | (``List.cons, #[_, c, rest]) =>
      let .lit (.natVal c) ← kw (mkApp (mkConst ``Char.toNat) c) | throwError "not a character"
      chars rest (s.push (Char.ofNat c))
    | _ => return s
  chars (mkApp (mkConst ``String.toList) e) ""

def evalString? (e : Expr) : MetaM (Option String) := do
  let (``Option.some, #[_, s]) := (← kw e).getAppFnArgs | return none
  some <$> evalString s

/-- Declare the variable that `key` and its type name. A run that starts again gets the same one, so that it can use what
was proved about it. -/
def withVariable [Inhabited α] (key : Expr) (name : Name) (ty : Expr) (k : Expr → M α) : M α := do
  let key := .app key ty
  let id ← match (← get).variables[key]? with
    | some id => if (← getLCtx).contains id then mkFreshFVarId else pure id
    | none => do
      let id ← mkFreshFVarId
      modify fun s => { s with variables := s.variables.insert key id }
      pure id
  withExistingLocalDecls [.cdecl 0 id name ty .default .default] (k (.fvar id))

def withVariables [Inhabited α] (key : Expr) (decls : Array (Name × Expr)) (k : Array Expr → M α) : M α :=
  go decls.toList #[]
where go : List (Name × Expr) → Array Expr → M α
  | [], xs => k xs
  | (name, ty) :: decls, xs => withVariable (.app key (mkNatLit xs.size)) name ty fun x => go decls (xs.push x)

def inScope (e : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  return !e.hasAnyFVar (!lctx.contains ·)

def isCtorApp? (e : Expr) : MetaM (Option (ConstructorVal × Array Expr)) := do
  let .const c _ := e.getAppFn | return none
  let some (.ctorInfo v) := (← getEnv).find? c | return none
  return some (v, e.getAppArgs)

/-- Marks the one occurrence of a comparison that blocks evaluation. -/
def mark (e : Expr) : Expr := .mdata (.insert {} `julia_atom true) e
def marked? : Expr → Option Expr
  | .mdata d e => if d.contains `julia_atom then some e else none
  | _ => none

/-- Is `e` a variable, or the machine's side of an unknown string or symbol? -/
def isUnknown : Expr → Bool
  | .fvar _ | .proj ``SomeString 0 (.fvar _) | .proj ``SomeSymbol 0 (.fvar _) => true
  | _ => false

/-- Is `e` what the machine has for a string or a symbol that is not known? -/
def isUnknownText : Expr → Bool
  | .proj ``SomeString 0 s | .proj ``SomeSymbol 0 s => s.hasFVar
  | _ => false

def isHeapRead (e : Expr) : Bool :=
  e.isAppOfArity ``GetElem?.getElem? 7 && e.getAppArgs[2]!.isConstOf ``HeapObject

/-- Marks the smallest part of a state that is stuck. -/
def markStuck (e : Expr) : Expr := .mdata (.insert {} `julia_stuck true) e
def stuck? : Expr → Option Expr
  | .mdata d e => if d.contains `julia_stuck then some e else none
  | _ => none

/-- Mark what blocks evaluation of `e`: a comparison, an unknown number, a read from an unknown heap or the variable `choice`. -/
partial def expose (e : Expr) (unknownParts := false) (choice : Option Expr := none) : MetaM (Expr × Option Expr) := do
  let e ← kw e
  let fn := e.getAppFn
  match fn with
  | .proj n i s => do
    let (s, a) ← expose s unknownParts choice
    return (mkAppN (.proj n i s) e.getAppArgs, a)
  | .const c _ => do
    let some (.recInfo r) := (← getEnv).find? c | return (e, none)
    let args := e.getAppArgs
    let i := r.getMajorIdx
    if h : i < args.size then
      let major := args[i]
      let ty ← whnfR (← inferType major)
      if ty.isAppOf ``Decidable || ty.isConstOf ``Bool || (unknownParts && isHeapRead major) then
        return (mkAppN fn (args.set i (mark major)), some major)
      let (major', a) ← expose major unknownParts choice
      if a.isNone && ty.isConstOf ``Nat then return (mkAppN fn (args.set i (mark major)), some major)
      if choice == some major' then return (mkAppN fn (args.set i (mark major')), some major')
      return (mkAppN fn (args.set i major'), a)
    else return (e, none)
  | _ => return (e, none)

inductive Kind | world | config | code | bitvec | nat | keep | data

def kindOf (ty : Expr) : Kind :=
  match ty.getAppFn with
  | .const ``World _ => .world
  | .const ``Config _ => .config
  | .const ``CodeInfo _ => .code
  | .const ``BitVec _ => .bitvec
  | .const ``Nat _ => .nat
  | .const ``Int _ | .const ``String _ | .const ``UInt8 _ => .keep
  | _ => .data

def closed (e : Expr) : Bool := !e.hasFVar

/-- The machine's byte `k`, in normal form. -/
def byte (k : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit k)

/-- The byte that stores the Boolean `b`. -/
def storedBool (b : Expr) : Expr :=
  let t := mkConst ``Bool.true
  mkAppN (mkConst ``ite [1]) #[mkApp (mkConst ``BitVec) (mkNatLit 8), mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b t,
    mkApp2 (mkConst ``instDecidableEqBool) b t, byte 1, byte 0]

/-- The Boolean stored as the payload `e`; the payload is `storedBool` of it once evaluated. -/
def loadedBool? (e : Expr) : Option Expr :=
  if e == byte 1 then some (mkConst ``Bool.true)
  else if e == byte 0 then some (mkConst ``Bool.false)
  else match e.getAppFnArgs with
    | (``ite, #[_, q, _, _, _]) => if q.isAppOfArity ``Eq 3 && q.appArg!.isConstOf ``Bool.true then some q.appFn!.appArg! else none
    | _ => none

/-- Is the Julia type `tag` `Bool`? -/
def isBoolType (tag : Expr) : M Bool := do
  let (``JType.dt, #[k, _]) := tag.getAppFnArgs | return false
  return (Kernel.isDefEq (← evaluationEnv) (← getLCtx) k (mkApp (mkConst ``WellKnown.bool) (mkApp (mkConst ``World.wk) (← read).world))) matches .ok true

/-- If `b` is a number read from bytes that are all known: the region, the first byte's offset and the bytes. -/
def bytesRead? (b : Expr) : MetaM (Option (Expr × Nat × Array Nat)) := do
  let (``BitVec.ofNat, #[_, e]) := b.getAppFnArgs | return none
  let (``readLE, #[r, base, k]) := e.getAppFnArgs | return none
  let some base := (← kw base).rawNatLit? | return none
  let some k := (← kw k).rawNatLit? | return none
  let mut bytes := #[]
  for i in [0:k] do
    let some byte := (← kw (mkApp2 (mkConst ``Region.byte) r (mkRawNatLit (base + i)))).rawNatLit? | return none
    bytes := bytes.push byte
  return some (r, base, bytes)

/-- Loops carry their number in `St.found` as metadata on their body. -/
def tagLoop (k : Nat) (body : Expr) : Expr := .mdata (.insert {} `julia_loop k) body
def loopTag? : Expr → Option Nat
  | .mdata d _ => d.get? `julia_loop
  | _ => none

mutual

/-- `egal a b` for normal forms `a` and `b`, as a comparison of their payloads. -/
partial def egalNf (a b : Expr) : M (Option Expr) := do
  let same ← kw (mkApp2 (mkConst ``egal) a b)
  if same.isConstOf ``Bool.true || same.isConstOf ``Bool.false then return some same
  match a.getAppFnArgs, b.getAppFnArgs with
  | (``Val.sym, #[x]), (``Val.sym, #[y]) => return some (← mkAppM ``BEq.beq #[x, y])
  | (``Val.str, #[x]), (``Val.str, #[y]) => return some (← mkAppM ``BEq.beq #[x, y])
  | (``Val.bits, #[_, n, x]), (``Val.bits, #[_, m, y]) =>
    let toNat (n x : Expr) := mkApp2 (mkConst ``BitVec.toNat) n x
    return some (mkApp4 (mkConst ``BEq.beq [0]) (mkConst ``Nat)
      (mkApp2 (mkConst ``instBEqOfDecidableEq [0]) (mkConst ``Nat) (mkConst ``instDecidableEqNat)) (toNat n x) (toNat m y))
  | (``Val.struct_, #[_, xs]), (``Val.struct_, #[_, ys]) =>
    let some (_, xs) := xs.listLit? | return none
    let some (_, ys) := ys.listLit? | return none
    let mut r := mkConst ``Bool.true
    for (x, y) in (xs.zip ys).reverse do
      let some c ← egalNf x y | return none
      r := mkApp2 (mkConst ``and) c r
    return some r
  | _, _ => return none

/-- A Boolean the machine stored: evaluated if possible, `===` as a comparison of payloads. -/
partial def boolNf (b : Expr) : M Expr := do
  let v ← kw b
  if v.isConstOf ``Bool.true || v.isConstOf ``Bool.false then return v
  -- Are these two places in memory the same?
  if v.isApp && v.getAppFn.isFVar && v.getAppNumArgs == 2 then
    return mkAppN v.getAppFn (← v.getAppArgs.mapM locationNf)
  if b.isAppOfArity ``egal 2 then
    let val (e : Expr) := (nf (mkConst ``Val) e).run' none
    return (← egalNf (← val b.appFn!.appArg!) (← val b.appArg!)).getD b
  return b

/-- A place in memory as a literal, if it is known. -/
partial def locationNf (e : Expr) : M Expr := do
  let (``Prod.mk, #[_, _, a, x]) := (← kw e).getAppFnArgs | return e
  let a ← kw a
  unless closed a && closed x && a.isApp do return e
  return mkApp4 (mkConst ``Prod.mk [0,0]) (mkConst ``Allocation) (mkConst ``Int) (mkApp a.appFn! (← payload a.appArg!)) (← payload x)

/-- Tidy an open payload: literals for its closed parts, nothing else changed. -/
partial def payload (e : Expr) : M Expr := do
  if let some r := (← get).nfs[e]? then return r
  let r ← go e
  modify fun s => { s with nfs := s.nfs.insert e r }
  return r
where
  /-- A number read from memory mentions the configuration and everything else there, but may not depend on them.
  Next to unknown numbers, the kernel takes `n` steps to see that it is `n`, so `loaded?` proves it for a large one. -/
  go (e : Expr) : M Expr := do
    let config := (← read).config
    if !closed e then
      if let some (_, _, bytes) ← bytesRead? e then
        let n := bytes.foldr (fun b n => b + 256 * n) 0
        if n ≥ 1000 then return e
        return mkApp2 (mkConst ``BitVec.ofNat) (← payload (e.getArg! 0)) (mkNatLit n)
    if closed e || !config.hasFVar || e.hasAnyFVar (fun x => !config.containsFVar x) then return ← go' e
    let ty ← whnfR (← inferType e)
    let (``BitVec, #[w]) := ty.getAppFnArgs | go' e
    let .lit (.natVal n) ← kw (mkApp2 (mkConst ``BitVec.toNat) w e) | go' e
    return mkApp2 (mkConst ``BitVec.ofNat) (← payload w) (mkNatLit n)
  go' (e : Expr) : M Expr := do
    let ty ← whnfR (← inferType e)
    match kindOf ty with
    | .nat =>
      if closed e then
        let v ← kw e
        match v with
        | .lit (.natVal n) => return mkNatLit n
        | _ => return if v.isConstOf ``Nat.zero then mkNatLit 0 else v
      else sub e
    | .bitvec =>
      if closed e then
        let w ← payload ty.appArg!
        match ← kw (mkApp2 (mkConst ``BitVec.toNat) ty.appArg! e) with
        | .lit (.natVal n) => return mkApp2 (mkConst ``BitVec.ofNat) w (mkNatLit n)
        | v => if v.isConstOf ``Nat.zero then return mkApp2 (mkConst ``BitVec.ofNat) w (mkNatLit 0) else return e
      else sub e
    | _ =>
      if closed e then
        if ty.isConstOf ``Int then
          let v ← kw e
          match v.getAppFnArgs with
          | (``Int.ofNat, #[n]) => return mkApp (mkConst ``Int.ofNat) (← payload n)
          | (``Int.negSucc, #[n]) => return mkApp (mkConst ``Int.negSucc) (← payload n)
          | _ => return e
        else return e
      else sub e
  sub (e : Expr) : M Expr := do
    let e := e.headBeta
    match e with
    | mkApp5 (.const ``ite us) ty (mkApp3 (.const ``Eq vs) (.const ``Bool _) b (.const ``Bool.true _)) _ x y =>
      let b' ← boolNf b
      if b'.isConstOf ``Bool.true then return ← payload x
      if b'.isConstOf ``Bool.false then return ← payload y
      let t := mkConst ``Bool.true
      return mkAppN (.const ``ite us) #[ty, mkApp3 (.const ``Eq vs) (mkConst ``Bool) b' t, mkApp2 (mkConst ``instDecidableEqBool) b' t, ← payload x, ← payload y]
    | .app .. =>
      let fn := e.getAppFn
      let args ← e.getAppArgs.mapM fun a => do
        if a.hasLooseBVars || a.isLambda then return a
        let ty ← whnfR (← inferType a)
        if ty.isSort || (← isProp ty) then return a
        match kindOf ty with
        | .nat | .bitvec => payload a
        | .keep => if ty.isConstOf ``Int then payload a else return a
        | _ => if closed a then return a else payload a
      return mkAppN fn args
    | _ => return e

/-- `e` without projections of constructors around it: a step leaves them on the fields that it does not change. -/
partial def projected (e : Expr) : M Expr := do
  let (field, s) ← match e with
    | .proj _ i s => pure (i, s)
    | _ => do
      let .const c _ := e.getAppFn | return e
      let some info ← getProjectionFnInfo? c | return e
      unless e.getAppNumArgs == info.numParams + 1 do return e
      pure (info.i, e.appArg!)
  let some (c, args) ← isCtorApp? s | return e
  projected (args[c.numParams + field]!)

/-- Normal form of machine data: constructors all the way down to payloads. Sets
`stuck` to the first comparison that blocks a constructor. -/
partial def nf (ty e : Expr) : StateRefT (Option Expr) M Expr := do
  if (← getThe (Option Expr)).isSome then return e
  if let some r := (← getThe St).nfs[e]? then return r
  let r ← go
  if (← getThe (Option Expr)).isNone then modifyThe St fun s => { s with nfs := s.nfs.insert e r }
  return r
where
  go : StateRefT (Option Expr) M Expr := do
    -- What is not known about a vector stays as it is.
    if ty.isConstOf ``Cells || ty.isConstOf ``Nat && (!closed e || e.isAppOf ``count) then
      let e ← projected e.headBeta
      if e.isAppOf ``count || e.isAppOf ``Coding.fill || e.isAppOf ``Packing.fill || e.isAppOf ``refCells then return e
    match kindOf ty with
    | .world => return (← read).world
    | .config => return (← read).config
    | .code => return e
    | .bitvec => payload e
    | .nat =>
      let e ← projected e
      if closed e then payload e else
        let unknownParts := (← read).unknownParts
        if unknownParts then
          if let (``Array.size, #[α, h]) := e.headBeta.getAppFnArgs then
            if α.isConstOf ``HeapObject then return mkApp2 e.headBeta.getAppFn α (← heapNf h)
        let v ← kw e
        if let some n := v.rawNatLit? then return mkNatLit n
        if isUnknown v then return v
        if isUnknownText e then return e
        let (v, a) ← expose v unknownParts ((← read).later.map (·.1))
        let a ← a.filterM fun a => return !(← whnfR (← inferType a)).isConstOf ``Nat
        if a.isNone then payload e else set a; return if unknownParts then markStuck v else v
    | .keep => if ty.isConstOf ``Int then payload e else return e
    | .data =>
      let unknownParts := (← read).unknownParts
      if unknownParts && ty.isConstOf ``Heap then return ← heapNf e
      let v ← kw e
      -- What is around a call.
      if v.isFVar && unknownParts || v.getAppFn.isFVar && ty.isAppOf ``List || isUnknown v || isUnknownText v then return v
      let some (c, args) ← isCtorApp? v | do
        if isUnknownText e then return e
        let (v, a) ← expose v unknownParts ((← read).later.map (·.1))
        set (some (a.getD v))
        return if unknownParts then markStuck v else v
      let fn := v.getAppFn
      if c.name == ``Offset.mk then return mkApp2 fn (← nf (mkConst ``Nat) args[0]!) (← payload args[1]!)
      let mut fty ← instantiateForall (← inferType fn) args[:c.numParams]
      let mut out := args[:c.numParams].toArray
      for a in args[c.numParams:] do
        let .forallE _ d b _ ← whnfR fty | throwError "constructor type"
        let a' ← if ← isProp d then pure a else nf d a
        out := out.push a'
        fty := b.instantiate1 a'
      if c.name == ``Frame.mk then
        -- `body` is `methodBody world method code`.
        out := out.set! 1 (mkApp3 (mkConst ``methodBody) (← read).world out[0]! out[2]!)
      return mkAppN fn out
  /-- An unknown heap, or one made from it by an allocation or a write. -/
  heapNf (e : Expr) : StateRefT (Option Expr) M Expr := do
    let e ← whnfR e
    let object := nf (mkConst ``HeapObject)
    match e.getAppFnArgs with
    | (``Array.push, #[α, h, o]) => return mkApp3 e.getAppFn α (← heapNf h) (← object o)
    | (``Array.set!, #[α, h, a, o]) => return mkApp4 e.getAppFn α (← heapNf h) (← payload a) (← object o)
    | _ =>
      if e.isFVar then return e
      if let (``Array.mk, #[_, objects]) := e.getAppFnArgs then return mkApp e.appFn! (← nf (mkApp (mkConst ``List [0]) (mkConst ``HeapObject)) objects)
      let some e' ← unfoldDefinition? e | throwError "unsupported change to the heap:{indentExpr e}"
      heapNf e'

end

/-- `e : ty` in normal form, for data that no unknown number decides about. -/
def normalForm (world ty e : Expr) : MetaM Expr := do
  let ((r, stuck), _) ← (((nf ty e).run none).run { world, base := .anonymous, globals := 0 }).run {}
  if let some atom := stuck then
    trace[julia.run] "stuck at {atom}"
    throwError "not a constant:{indentExpr e}"
  return r

def stateTy := mkConst ``State
def nfState (e : Expr) : M (Expr × Option Expr) := (nf stateTy e).run none
def runE (k : Nat) (s : Expr) : Expr := mkApp2 (mkConst ``run) (mkNatLit k) s

def mkNatLT (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) a b

/-- `h`, seen as a proof of `p`, which is the same once evaluated. -/
def asProof (p h : Expr) : Expr := mkApp2 (mkConst ``id [0]) p h

def eqE (ty a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) ty a b
def rflE (ty a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty a
def transE (ty a b c p q : Expr) : Expr := mkAppN (mkConst ``Eq.trans [1]) #[ty, a, b, c, p, q]

/-! ## Branch conditions -/

/-- Comparisons already decided on this path, with their proofs: `q` or `¬q`. -/
abbrev Known := List (Expr × Bool × Expr)

theorem only_true {q p : Prop} (h₁ : q → p) (h₂ : ¬q → False) : p := h₁ (Classical.byContradiction h₂)
theorem only_false {q p : Prop} (h₁ : q → False) (h₂ : ¬q → p) : p := h₂ h₁
theorem either_way {q p : Prop} (h₁ : q → p) (h₂ : ¬q → p) : p := Classical.byCases h₁ h₂

structure Branch where
  p : Expr
  d : Expr
  /-- `F d` is the stuck term. -/
  F : Expr
  /-- A readable form of `p`, and a proof of `p = q`. -/
  q : Expr
  hq : Expr

def neg (p : Expr) : Expr := mkApp (mkConst ``Not) p

private theorem abs_nonnegative64 (x : BitVec 64) :
    ((BitVec.ofNat 64 (x.toNat % 9223372036854775808)).toInt < 0) = False := by
  simp only [BitVec.toInt, BitVec.toNat_ofNat]
  apply eq_false
  split <;> omega

private theorem abs_nonnegative32 (x : BitVec 32) :
    ((BitVec.ofNat 32 (x.toNat % 2147483648)).toInt < 0) = False := by
  simp only [BitVec.toInt, BitVec.toNat_ofNat]
  apply eq_false
  split <;> omega

/-- Lemmas that turn machine payloads into readable ones. -/
def readable : List Name := [``read64_binary, ``read32_binary, ``read64_sqrt, ``read32_sqrt,
  ``read64_extreme, ``read32_extreme, ``read64_abs, ``read32_abs, ``read64_neg, ``read32_neg,
  ``read64_round, ``read32_round, ``read64_fpext, ``read32_fptrunc, ``read64_fma, ``read32_fma, ``read64_muladd, ``read32_muladd,
  ``float_lt_false_of_le, ``float_lt_false_of_le32,
  ``read64_xor_sign, ``read32_xor_sign, ``float_lt_or_eq, ``float_lt_or_eq32,
  ``read64_copy, ``read32_copy, ``read64_copy_self, ``read32_copy_self,
  ``abs_read64_copy, ``abs_read32_copy, ``isNaN_read64_copy, ``isNaN_read32_copy,
  ``read64_copy_abs_rhs, ``read32_copy_abs_rhs, ``read64_copy_int, ``read32_copy_int,
  ``read64_copy_nan, ``read32_copy_nan, ``read64_elem, ``read32_elem, ``Array.map_push, ``Array.map_setIfInBounds,
  ``float_ne_self, ``float_ne_self32, ``float_finite, ``float_finite32, ``abs_nonnegative64, ``abs_nonnegative32,
  ``read64_toBits, ``read32_toBits, ``read64_int, ``read32_int,
  ``ofInt_add_toInt, ``ofInt_sub_toInt, ``ofInt_mul_toInt, ``ofInt_tdiv_toInt,
  ``ofInt_add_int, ``ofInt_int_add, ``ofInt_sub_int, ``ofInt_mul_int, ``ofInt_int_mul, ``ofInt_tdiv_int, ``toNat_beq,
  ``ofInt_tmod_toInt, ``ofInt_tmod_int, ``boolBits_eq_zero', ``not_bits',
  ``ofInt_ite, ``toInt_signExtend, ``toNat_setWidth, ``toInt_setWidth, ``boolBits_eq_zero, ``not_bits, ``and_bits, ``or_bits, ``xor_bits, ``boolBits_eq_boolBits, ``boolBits_toNat_eq]
/-- Default simp lemmas that would unfold wrapping arithmetic into integer remainders. -/
def unreadable : List Name := [``BitVec.toNat_add, ``BitVec.toNat_sub, ``BitVec.toNat_mul, ``BitVec.toNat_neg,
  ``BitVec.toNat_and, ``BitVec.toNat_or, ``BitVec.toNat_xor, ``BitVec.toNat_not, ``BitVec.toNat_udiv, ``BitVec.toNat_umod,
  ``BitVec.toNat_shiftLeft, ``BitVec.toNat_ushiftRight, ``BitVec.toInt_neg, ``BitVec.toInt_not, ``BitVec.toInt_srem,
  ``BitVec.toInt_sshiftRight, ``BitVec.toInt_and, ``BitVec.toInt_or, ``BitVec.toInt_xor, ``BitVec.toInt_shiftLeft,
  ``BitVec.toInt_ushiftRight, ``BitVec.toNat_setWidth, ``BitVec.toInt_setWidth, ``BitVec.toInt_add, ``BitVec.toInt_sub, ``BitVec.toInt_mul, ``BitVec.toInt_ofInt,
  ``BitVec.ofInt_add, ``BitVec.ofInt_mul, ``BitVec.toNat_ofInt, ``Int.not_lt, ``Int.not_le, ``BitVec.toInt_sdiv,
  ``Int8.toInt_toBitVec, ``Int16.toInt_toBitVec, ``Int32.toInt_toBitVec, ``Int64.toInt_toBitVec,
  ``UInt8.toNat_toBitVec, ``UInt16.toNat_toBitVec, ``UInt32.toNat_toBitVec, ``UInt64.toNat_toBitVec]

def simpWith (known : Known) (e : Expr) : MetaM Simp.Result := do
  let mut thms ← (← (← getSimpTheorems).addDeclToUnfold ``signedMin).addDeclToUnfold ``signedMax
  thms ← thms.addDeclToUnfold ``FPOp.eval
  for n in readable do thms ← thms.addConst n
  for n in unreadable do thms := thms.eraseCore (.decl n)
  let mut extra : SimpTheoremsArray := #[thms]
  for (q, sign, h) in known do
    -- From `1 = x`, put 1 for `x`, and not `x` for every 1.
    let toConstant := sign && q.eq?.any fun (_, a, b) => closed a && !closed b
    let origin := if h.isFVar then .fvar h.fvarId! else .other (.num `known extra.size)
    extra ← extra.addTheorem origin (← if toConstant then mkEqSymm h else pure h)
  let ctx ← Simp.mkContext (simpTheorems := extra) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp e ctx (simprocs := #[← Simp.getSimprocs])
  return r

/-- The thousands of heartbeats that the kernel may spend on one step. The costliest steps of `sort` and `push!` need 7,000.
If a proof does not fit its statement, the kernel can unfold both for hours and fill the memory. -/
def stepHeartbeats : Nat := 100000

/-- Add `d`. While `execute` explores a run, the kernel checks `d` in the background, and `execute` fails in the end if
the kernel refuses it. -/
def addChecked (d : Declaration) : MetaM Unit := do
  let settled? := settledEnv.getState (← getEnv)
  withOptions (fun o => maxHeartbeats.set (Elab.async.set o settled?.isSome) stepHeartbeats) (addDecl d)
  let some settled := settled? | return
  if d matches .defnDecl _ then
    -- Evaluation has to unfold it.
    let settled ← ofExceptKernelException (settled.addDeclCore 0 (maxRecDepth.get (← getOptions)).toUSize d none)
    modifyEnv (settledEnv.setState · (some settled))

/-- Add `∀ xs, type`, with `xs` the variables it needs, as a separate theorem, so the
kernel checks it on its own and frees its memory; returns the theorem applied to `xs`. -/
def lemma_ (type value : Expr) : M Expr := do
  let mut found := collectFVars (collectFVars {} type) value
  let mut i := 0
  while h : i < found.fvarIds.size do
    found := collectFVars found (← inferType (mkFVar found.fvarIds[i]))
    i := i + 1
  let lctx ← getLCtx
  let xs := (found.fvarIds.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index).map mkFVar
  let type ← mkForallFVars xs type
  let value ← mkLambdaFVars xs value
  let n := (← get).count
  modify fun s => { s with count := n + 1 }
  let name := .num (← read).base (n + 1)
  addChecked (.thmDecl { name, levelParams := [], type, value })
  return mkAppN (mkConst name) xs

/-- The result of `run`, which names its lemmas after `base`. The kernel checks them in the background while `run` goes on.
This fails unless it accepts every one. -/
def checkedInBackground (base : Name) (run : MetaM (α × St)) : MetaM (α × St) := do
  modifyEnv fun env => settledEnv.setState env (some env)
  let (a, st) ← try run finally modifyEnv (settledEnv.setState · none)
  let checked := (← getEnv).toKernelEnv
  for i in [1:st.count + 1] do
    unless (checked.find? (.num base i)) matches some (.thmInfo _) do throwError "the kernel refuses the proof of a step"
  return (a, st)

/-! ## Numbers and lengths -/

/-- The theorem or structure `name` for the arguments `given`, by their names, up to the argument `last`. The kernel evaluates
its other hypotheses. -/
def applyTo (name : Name) (given : List (Name × Expr)) (last : Name := .anonymous) : MetaM Expr := do
  let mut e := mkConst name
  let mut type := (← getConstInfo name).type
  repeat
    let .forallE x d b _ := type | break
    let prop ← isProp d
    let a ← match given.lookup x.eraseMacroScopes with
      | some a => pure (if prop then asProof d a else a)
      | none =>
        if !prop then
          unless (← isClass? d).isSome do throwError "`{name}` needs a value for `{x}`"
          synthInstance d
        else match d.eq? with
          | some (α, _, v) => pure (asProof d (rflE α v))
          | none => mkDecideProof d
    e := mkApp e a
    type := b.instantiate1 a
    if x.eraseMacroScopes == last then break
  return e

/-- The hypotheses that hold for the variables of a run, whatever its path. -/
def holdsFor : Name := `holds

/-- What a byte with a Boolean says about the numbers that it was computed from: if it stores `v`, then `c`. -/
def OnlyIf (b : BitVec 8) (v : Bool) (c : Prop) : Prop := decide (b = 1#8) = v → c

theorem OnlyIf.intro_true {q c : Prop} [Decidable q] (h : q → c) : OnlyIf (if q then 1#8 else 0#8) true c := by
  intro hq
  by_cases hq' : q
  · exact h hq'
  · rw [if_neg hq'] at hq; exact absurd hq (by decide)

theorem OnlyIf.intro_false {q c : Prop} [Decidable q] (h : ¬q → c) : OnlyIf (if q then 1#8 else 0#8) false c := by
  intro hq
  by_cases hq' : q
  · rw [if_pos hq'] at hq; exact absurd hq (by decide)
  · exact h hq'

theorem OnlyIf.always {b : BitVec 8} {v : Bool} {c : Prop} (h : c) : OnlyIf b v c := fun _ => h

theorem OnlyIf.never {b : BitVec 8} {v : Bool} {c : Prop} (h : ¬decide (b = 1#8) = v) : OnlyIf b v c := fun h' => (h h').elim

theorem not_of_decide {p : Prop} [Decidable p] (h : ¬decide p = true) : ¬p := fun hp => h (decide_eq_true hp)

theorem OnlyIf.of_true {b : Bool} {c : Prop} (h : OnlyIf (if b = true then 1#8 else 0#8) true c) (hb : b = true) : c :=
  h (by subst hb; decide)

theorem OnlyIf.of_false {b : Bool} {c : Prop} (h : OnlyIf (if b = true then 1#8 else 0#8) false c) (hb : ¬b = true) : c :=
  h (by cases b <;> first | decide | exact absurd rfl hb)

def standing : MetaM (List Expr) := return (← getLCtx).foldl (init := []) fun hs d =>
  if d.userName == holdsFor && !d.type.isAppOf ``OnlyIf then d.toExpr :: hs else hs

/-- The condition `q` of a byte `if q then 1 else 0`, and how to decide it. -/
def storedCondition? (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFnArgs with
  | (``ite, #[_, q, d, x, y]) => if x == byte 1 && y == byte 0 then some (q, d) else none
  | _ => none

/-- `q` without `decide`, and a proof of it from one of `q`, or of its negation from one of `¬q`. -/
def decided (q : Expr) (sign : Bool) (h : Expr) : Expr × Expr :=
  match q.eq? with
  | some (_, b, value) =>
    if value.isConstOf ``Bool.true && b.isAppOfArity ``Decidable.decide 2 then
      let (p, d) := (b.appFn!.appArg!, b.appArg!)
      (p, mkApp3 (mkConst (if sign then ``of_decide_eq_true else ``not_of_decide)) p d h)
    else (q, h)
  | none => (q, h)

/-- The path goes on where `q` holds, or where it does not. If a Boolean was true only under some conditions, they are known now too. -/
def Known.assume (known : Known) (q : Expr) (sign : Bool) (h : Expr) : MetaM Known := do
  let known := (q, sign, h) :: known
  let some (_, b, value) := q.eq? | return known
  unless value.isConstOf ``Bool.true do return known
  return (← getLCtx).foldl (init := known) fun known d => Id.run do
    let (``OnlyIf, #[byte, v, c]) := d.type.getAppFnArgs | return known
    unless d.userName == holdsFor && loadedBool? byte == some b && v.isConstOf (if sign then ``Bool.true else ``Bool.false) do return known
    let proof := mkApp4 (mkConst (if sign then ``OnlyIf.of_true else ``OnlyIf.of_false)) b c d.toExpr h
    return if c.isAppOfArity ``Not 1 then (c.appArg!, false, proof) :: known else (c, true, proof) :: known

/-- The machine numbers in the claim `p`, without the interpreter's own functions. -/
def numbersIn (p : Expr) : M (Array Expr) := do
  if let some r := (← get).numbers[p]? then return r
  let r ← machineNumbers (← unfoldNumbers p)
  modify fun s => { s with numbers := s.numbers.insert p r }
  return r

/-- What `natural?` found about `b`, as equations. -/
def valueOf? (b : Expr) : M (Option (Expr × Array Expr)) := do
  let some (n, h, hn) := (← get).naturals[b]? | return none
  unless (← inScope h) && (← inScope hn) do return none
  let int := mkApp4 (mkConst ``natural_int) b n h hn
  return some (b, if n.isAppOf ``BitVec.toNat && n.appArg! == b then #[int] else #[int, h])

/-- `bounds`, for the variables that there are now. -/
def boundsHere : M (List Expr) := do (← get).bounds.toList.filterM fun h => inScope h

/-- `b : BitVec 64`, a number that is not negative when read as signed: the natural number `n` that it stores, and proofs of
`b.toNat = n` and `n < 2 ^ 63`. -/
partial def natural? (facts : List Expr) (b : Expr) : M (Option (Expr × Expr × Expr)) := do
  -- What a function of the interpreter computes.
  if b.getAppFn.constName?.any (`J2L).isPrefixOf then
    let b' ← unfoldNumbers b
    if b' != b then return ← natural? facts b'
  let small (n : Expr) := mkNatLT n (mkNatLit (2 ^ 63))
  let toNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) b
  let same := rflE (mkConst ``Nat) toNat
  if let some ⟨_, v⟩ ← getBitVecValue? b then
    let n := mkNatLit v.toNat
    if v.toNat ≥ 2 ^ 63 then return none
    return some (n, asProof (eqE (mkConst ``Nat) toNat n) same, ← mkDecideProof (small n))
  if let some (n, h, hn) := (← get).naturals[b]? then
    if (← inScope h) && (← inScope hn) then return some (n, h, hn)
  let failed := mkAppN b facts.toArray
  if (← get).unnatural.contains failed then return none
  let prove? (goal : Expr) (parts : Array Expr) : M (Option Expr) := do
    let equations ← parts.filterMapM valueOf?
    (← arithmetic? (facts ++ (← boundsHere)) goal (products := false) (rules := (← read).numberRules) (equations := equations)).mapM (lemma_ goal)
  let r : Option (Expr × Expr × Expr) ← match b.getAppFnArgs with
    | (``BitVec.ofNat, #[_, n]) => pure <| (← prove? (small n) #[]).map fun h => (n, mkApp2 (mkConst ``natural_ofNat) n h, h)
    | (``BitVec.ofInt, #[_, i]) => do
      let (``Nat.cast, #[_, _, n]) := i.getAppFnArgs | pure none
      pure <| (← prove? (small n) #[]).map fun h => (n, mkApp2 (mkConst ``natural_ofInt) n h, h)
    | (``HAdd.hAdd, #[_, _, _, _, x, y]) => do
      let some (m, hm, _) ← natural? facts x | pure none
      let some (n, hn, _) ← natural? facts y | pure none
      let sum := mkNatAdd m n
      let some h ← prove? (small sum) #[x, y] | pure none
      let value := mkAppN (mkConst ``natural_add) #[x, y, m, n, hm, hn, h]
      -- `a - n + n`
      let short? ← match m.getAppFnArgs with
        | (``HSub.hSub, #[_, _, _, _, a, k]) => if k != n then pure none else
          pure <| (← prove? (mkNatLE n a) #[x, y]).map fun hk => shorter sum a value h (mkApp3 (mkConst ``Nat.sub_add_cancel) a n hk)
        | _ => pure none
      pure (some (short?.getD (sum, value, h)))
    | (``HSub.hSub, #[_, _, _, _, x, y]) => do
      let some (m, hm, hm') ← natural? facts x | pure none
      let some (n, hn, _) ← natural? facts y | pure none
      let some h ← prove? (mkNatLE n m) #[x, y] | pure none
      -- The difference of natural numbers does not say so.
      modify fun s => { s with bounds := s.bounds.push h }
      let difference := mkNatSub m n
      let h' := smaller difference m (mkApp2 (mkConst ``Nat.sub_le) m n) hm'
      let value := mkAppN (mkConst ``natural_sub) #[x, y, m, n, hm, hn, h]
      -- `a + n - n` and `m - (m - k)`
      let short? ← match m.getAppFnArgs, n.getAppFnArgs with
        | (``HAdd.hAdd, #[_, _, _, _, a, k]), _ =>
          pure (if k == n then some (shorter difference a value h' (mkApp2 (mkConst ``Nat.add_sub_cancel) a n)) else none)
        | _, (``HSub.hSub, #[_, _, _, _, m', k]) => if m' != m then pure none else
          pure <| (← prove? (mkNatLE k m) #[x, y]).map fun hk => shorter difference k value h' (mkApp3 (mkConst ``Nat.sub_sub_self) m k hk)
        | _, _ => pure none
      pure (some (short?.getD (difference, value, h')))
    | (``HMul.hMul, #[_, _, _, _, x, y]) => do
      unless closed x || closed y || x.isAppOf ``BitVec.ofNat && y.isAppOf ``BitVec.ofNat do return none
      let some (m, hm, _) ← natural? facts x | pure none
      let some (n, hn, _) ← natural? facts y | pure none
      let product := mkNatMul m n
      pure <| (← prove? (small product) #[x, y]).map fun h => (product, mkAppN (mkConst ``natural_mul) #[x, y, m, n, hm, hn, h], h)
    | (``HShiftRight.hShiftRight, #[_, _, _, _, x, k]) => do
      let some k ← getNatValue? k | pure none
      if k ≥ 64 then return none
      let some (m, hm, hm') ← natural? facts x | pure none
      if k == 63 then
        return some (mkNatLit 0, mkApp4 (mkConst ``natural_sign) x m hm hm', ← mkDecideProof (small (mkNatLit 0)))
      let value := mkApp6 (mkConst ``HDiv.hDiv [0,0,0]) nat nat nat div m (mkNatLit (2 ^ k))
      let hk := asProof (eqE nat (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]) (mkNatLit (2 ^ k))) (rflE nat (mkNatLit (2 ^ k)))
      let h := smaller value m (mkApp2 (mkConst ``Nat.div_le_self) m (mkNatLit (2 ^ k))) hm'
      pure (some (value, mkAppN (mkConst ``natural_shiftRight) #[x, m, mkNatLit k, mkNatLit (2 ^ k), hm, hk], h))
    | (``BitVec.sdiv, #[_, x, y]) => do
      unless closed y do return none
      let some (m, hm, hm') ← natural? facts x | pure none
      let some (n, hn, hn') ← natural? facts y | pure none
      let value := mkApp6 (mkConst ``HDiv.hDiv [0,0,0]) nat nat nat div m n
      let h := smaller value m (mkApp2 (mkConst ``Nat.div_le_self) m n) hm'
      pure (some (value, mkAppN (mkConst ``natural_sdiv) #[x, y, m, n, hm, hn, hm', hn'], h))
    | (``ite, #[_, c, inst, x, y]) => do
      let some (m, hm, _) ← natural? facts x | pure none
      let some (n, hn, _) ← natural? facts y | pure none
      let value := mkAppN (mkConst ``ite [1]) #[nat, c, inst, m, n]
      pure <| (← prove? (small value) #[x, y]).map fun h => (value, mkAppN (mkConst ``natural_ite) #[c, inst, x, y, m, n, hm, hn], h)
    | (``BitVec.clz, #[_, x]) => do
      let some (m, hm, _) ← natural? facts x | pure none
      bound (fun k => mkNatLT m (mkNatLit (2 ^ k))) (fun k h => do
        applyTo ``clz_ge [(`b, x), (`m, m), (`k, mkNatLit k), (`hm, hm), (`h, h)])
      modify fun s => { s with bounds := s.bounds.push (mkApp (mkConst ``toNat_clz_le) x) }
      pure <| (← prove? (small toNat) #[]).map fun h => (toNat, same, h)
    | (``HShiftLeft.hShiftLeft, #[_, _, _, _, one, y]) => do
      let some ⟨_, v⟩ ← getBitVecValue? one | pure none
      let (``BitVec.toNat, #[_, y']) := y.getAppFnArgs | pure none
      unless v.toNat == 1 do return none
      let some (n, hn, _) ← natural? facts y' | pure none
      let some h ← prove? (mkNatLE n (mkNatLit 62)) #[y'] | pure none
      bound (fun k => mkNatLE n (mkNatLit k)) (fun k h => do applyTo ``twoPow_le [(`n, n), (`k, mkNatLit k), (`h, h)])
      let value ← mkAppM ``HPow.hPow #[mkNatLit 2, n]
      let same ← applyTo ``natural_shiftLeft [(`y, y), (`n, n), (`hy, hn), (`h, h)]
      pure <| (← prove? (small value) #[]).map fun h => (value, same, h)
    | _ => do
      let named? ← match (← namedNumbers).find? (·.1 == b) with
        | none => pure none
        | some (_, value, hx) => pure <| (← natural? facts value).map fun (n, h, hn) => (n, mkAppN (mkConst ``natural_named) #[b, value, n, hx, h], hn)
      match named? with
      | some r => pure (some r)
      | none => pure <| (← prove? (small toNat) #[]).map fun h => (toNat, same, h)
  match r with
  | some r => modify fun s => { s with naturals := s.naturals.insert b r }
  | none => modify fun s => { s with unnatural := s.unnatural.insert failed }
  return r
where
  smaller (n m le hm : Expr) : Expr :=
    mkApp5 (mkConst ``Nat.lt_of_le_of_lt) n m (mkNatLit (2 ^ 63)) le hm
  /-- `b.toNat = n` and `n < 2 ^ 63` for the shorter form `n'` of `n`. -/
  shorter (n n' h hn same : Expr) : Expr × Expr × Expr :=
    let less := Expr.lam `n nat (mkNatLT (.bvar 0) (mkNatLit (2 ^ 63))) .default
    (n', transE nat (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) b) n n' h same,
      mkAppN (mkConst ``Eq.mp [0]) #[less.beta #[n], less.beta #[n'], mkAppN (mkConst ``congrArg [1,1]) #[nat, .sort 0, n, n', less, same], hn])
  nat := mkConst ``Nat
  div := mkApp2 (mkConst ``instHDiv [0]) nat (mkConst ``Nat.instDiv)
  /-- Keep the `fact` that follows from `goal k` for the least `k` below 64 with that. -/
  bound (goal : Nat → Expr) (fact : Nat → Expr → M Expr) : M Unit := do
    let holds (k : Nat) : M (Option Expr) := do arithmetic? (facts ++ (← boundsHere)) (goal k) (products := false) (rules := (← read).numberRules)
    let mut (no, yes) := (-1, 63)
    let some first ← holds 63 | return
    let mut proof := first
    while yes - no > 1 do
      let k := (yes + no) / 2
      match ← holds k.toNat with
      | some h => yes := k; proof := h
      | none => no := k
    let known ← fact yes.toNat (← lemma_ (goal yes.toNat) proof)
    modify fun s => { s with bounds := s.bounds.push known }

/-- `arithmetic?` with the values of the machine numbers in `facts` and `goal`. -/
def decideNumbers? (facts : List Expr) (goal : Expr) (includeStanding := false) : M (Option Expr) := do
  let key := (← getLCtx).foldl (init := facts.foldl mkApp goal) fun key d =>
    if d.userName == standsFor || includeStanding && d.userName == holdsFor then mkApp key d.toExpr else key
  match (← get).proved[key]? with
  | some none => return none
  | some (some h) => if ← inScope h then return some h
  | none => pure ()
  let facts ← if includeStanding then (facts ++ ·) <$> standing else pure facts
  for h in facts do
    if (← inferType h) == goal then return some h
  let mut numbers := ← numbersIn goal
  for h in facts ++ (← namedNumbers).toList.map (·.2.2) do
    for b in ← numbersIn (← inferType h) do unless numbers.contains b do numbers := numbers.push b
  let equations ← numbers.filterMapM fun b => do
    discard <| natural? facts b
    valueOf? b
  let proof ← arithmetic? (facts ++ (← boundsHere)) goal (products := false) (rules := (← read).numberRules) (equations := equations)
  let h ← if includeStanding then proof.mapM (lemma_ goal) else pure proof
  modify fun s => { s with proved := s.proved.insert key h }
  return h

/-- The sizes that a path knows to be equal: the longer term `xs`, `ys` and a proof of `xs.size = ys.size`. -/
def equalSizes (known : Known) : MetaM (List (Expr × Expr × Expr)) := do
  let holding ← (← standing).mapM fun h => return (← inferType h, true, h)
  return (known ++ holding).filterMap fun (q, sign, h) => do
    let (_, a, b) ← q.eq?
    guard (sign && a.isAppOfArity ``Array.size 2 && b.isAppOfArity ``Array.size 2 && a.appArg!.isAppOf ``HAppend.hAppend)
    return (a.appArg!, b.appArg!, h)

/-- Prove `goal`, about numbers and lengths, from the path and the invariants of the enclosing loops. -/
partial def prove? (known : Known) (goal : Expr) : M (Option Expr) := do
  for (xs, ys, h) in ← equalSizes known do
    let E := (← inferType xs).appArg!
    let size (xs : Expr) := mkApp2 (mkConst ``Array.size [0]) E xs
    let bits := mkApp (mkConst ``sizeBits) E
    let withSize (n bits' : Expr) := goal.replace fun e =>
      if e == size xs then some n else if e == mkApp bits xs then some bits' else none
    let next := withSize (size ys) (mkApp bits ys)
    if next == goal then continue
    let some p ← prove? known next | break
    let F ← withLocalDeclD `n (mkConst ``Nat) fun n => mkLambdaFVars #[n] (withSize n (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) n))
    return some (← mkEqMPR (asProof (← mkEq goal next) (← mkCongrArg F h)) p)
  decideNumbers? (known.map (·.2.2)) goal (includeStanding := true)

def branchOn (known : Known) (t d : Expr) (unsupported : String → M Branch := pathError) : M Branch := do
  let ty ← whnfR (← inferType d)
  unless ty.isConstOf ``Bool || ty.isAppOfArity ``Decidable 1 do
    if (← read).unknownParts then throwError "the step depends on the heap"
    return ← unsupported "the next step depends on the arguments in a way that cannot be split into cases. A common reason is an \
      array whose length depends on an argument"
  let F ← withLocalDeclD `d ty fun x => do
    mkLambdaFVars #[x] (t.replace fun e => if (marked? e).isSome then some x else none)
  -- A Boolean `b` is handled as the comparison `b = true`.
  let (p, d, F) ← if ty.isAppOfArity ``Decidable 1 then pure (ty.appArg!, d, F) else do
    let p := eqE ty d (mkConst ``true)
    let inst := mkApp2 (mkConst ``instDecidableEqBool) d (mkConst ``true)
    let F' ← withLocalDeclD `d (mkApp (mkConst ``Decidable) p) fun x => do
      mkLambdaFVars #[x] (F.beta #[mkApp2 (mkConst ``Decidable.decide) p x])
    pure (p, inst, F')
  let r ← simpWith known p
  let hq ← r.getProof' p
  -- Test the actual element count, not its machine encoding: the equality
  -- to zero must still characterize an empty vector outside the machine.
  if let some (ty, a, z) := r.expr.eq? then
    if ty.isConstOf ``Nat && a.isAppOfArity ``BitVec.toNat 2 && (z.nat? <|> z.rawNatLit?) == some 0 then
      let b := a.appArg!
      let named := (← namedNumbers).find? (·.1 == b)
      if let (``sizeBits, #[E, xs]) := ((named.map (·.2.1)).getD b).getAppFnArgs then
        let size := mkApp2 (mkConst ``Array.size [0]) E xs
        if let some h ← prove? known (mkNatEq a size) then
          let test ← withLocalDeclD `n ty fun n => mkLambdaFVars #[n] (mkNatEq n z)
          return { p, d, F, q := mkNatEq size z, hq := ← mkEqTrans hq (← mkCongrArg test h) }
  -- Branch on `q`, never on `¬q`.
  if let some (q, h) ← indexCheck? known r.expr then return { p, d, F, q, hq := ← mkEqTrans hq h }
  return { p, d, F, q := r.expr, hq }
where
  /-- Julia tests an index `i` of an array of size `n` by `i - 1 < n` on unsigned numbers. That is `1 ≤ i ∧ i ≤ n`, or
  `i ≤ n` if the path says that `i` is positive. -/
  indexCheck? (known : Known) (q : Expr) : M (Option (Expr × Expr)) := do
    let toNat? (e : Expr) : Option Expr := if e.isAppOfArity ``BitVec.toNat 2 then some e.appArg! else none
    let sides : Option (Expr × Expr) := do
      let (``LT.lt, #[ty, _, a, b]) := q.getAppFnArgs | none
      if ty.isConstOf ``Nat then return (← toNat? a, ← toNat? b)
      guard (ty.isAppOf ``BitVec)
      return (a, b)
    let some (a, n) := sides | return none
    unless (n.find? (·.isAppOf ``sizeBits)).isSome || (← namedNumbers).any (fun (x, v, _) => x == n && v.isAppOf ``sizeBits) do return none
    let named := (← namedNumbers).find? (·.1 == a)
    let (``HSub.hSub, #[_, _, _, _, i, one]) := ((named.map (·.2.1)).getD a).getAppFnArgs | return none
    let some ⟨width, k⟩ ← getBitVecValue? one | return none
    unless width == 64 && k.toNat == 1 do return none
    let int (b : Expr) := mkApp2 (mkConst ``BitVec.toInt) (mkNatLit 64) b
    let some h ← prove? known (mkIntLE (mkIntLit 0) (int n)) | return none
    let h ← match ← prove? known (mkIntLE (mkIntLit 1) (int i)) with
      | some hi => mkAppM ``inRange_from #[h, hi]
      | none => mkAppOptM ``inRange #[some i, some n, some h]
    let some (_, _, q') := (← inferType h).eq? | return none
    let some (_, _, hx) := named | return some (q', ← castEqProp q q' h)
    let less ← withLocalDeclD `a (← inferType a) fun x => do mkLambdaFVars #[x] (q.replace fun e => if e == a then some x else none)
    return some (q', ← castEqProp q q' (← mkEqTrans (← mkCongrArg less hx) h))
  castEqProp (q q' h : Expr) : MetaM Expr := return mkApp2 (mkConst ``id [0]) (← mkEq q q') h

/-- `F d` with the comparison decided by `h : q` (or `h : ¬q`), and a proof that they are equal. -/
def Branch.decide (b : Branch) (resTy : Expr) (sign : Bool) (h : Expr) : M (Expr × Expr) := do
  let hp ← if sign then mkAppM ``Eq.mpr #[b.hq, h]
    else mkAppM ``Eq.mpr #[← mkCongrArg (mkConst ``Not) b.hq, h]
  let e := b.F.beta #[mkApp2 (mkConst (if sign then ``Decidable.isTrue else ``Decidable.isFalse)) b.p hp]
  let pf := mkAppN (mkConst (if sign then ``decided_true else ``decided_false)) #[resTy, b.p, b.q, b.d, b.F, b.hq, h]
  return (e, pf)

/-- Try to prove `goal` from the decided comparisons by linear arithmetic. -/
def arith (known : Known) (goal : Expr) : MetaM (Option Expr) := do
  let g ← mkFreshExprMVar goal
  try
    let some g' ← g.mvarId!.falseOrByContra | return ← instantiateMVars g
    g'.withContext do
      let facts := (known.map (·.2.2)) ++ ((← getLCtx).foldl (init := []) fun fs d => if d.isImplementationDetail || d.userName == standsFor then fs else d.toExpr :: fs)
      omegaWithin (← facts.filterM fun f => do isProp (← inferType f)) g'
    return some (← instantiateMVars g)
  catch _ => return none

/-- Is the comparison already decided on this path? -/
partial def Branch.known? (b : Branch) (known : Known) : M (Option (Bool × Expr)) := do
  let key := mkAppN b.q (known.map (·.2.2)).toArray
  match (← get).decided[key]? with
  | some none => return none
  | some (some (sign, h)) => if ← inScope h then return some (sign, h)
  | none => pure ()
  let r ← find
  modify fun s => { s with decided := s.decided.insert key r }
  return r
where find : M (Option (Bool × Expr)) := do
  if b.q.isConstOf ``True then return some (true, mkConst ``True.intro)
  if b.q.isConstOf ``False then return some (false, mkConst ``not_false)
  if let some (_, sign, h) := known.find? (·.1 == b.q) then return some (sign, h)
  if let some h ← arith known b.q then return some (true, h)
  if let some h ← arith known (neg b.q) then return some (false, h)
  -- With what the numbers stand for.
  unless (← standing).isEmpty do
    if let some h ← prove? known b.q then return some (true, h)
    if let some h ← prove? known (neg b.q) then return some (false, h)
    return none
  let facts := known.map (·.2.2)
  if let some h ← arithmetic? facts b.q (products := false) (rules := (← read).numberRules) then return some (true, h)
  if let some h ← arithmetic? facts (neg b.q) (products := false) (rules := (← read).numberRules) then return some (false, h)
  return none

/-- `e : ty` as one normal form, if every way of deciding its comparisons gives the same
one, with a proof of `e = result`. -/
partial def settle (ty : Expr) (known : Known) (e : Expr) : M (Option (Expr × Expr)) := do
  let (t, atom) ← (nf ty e).run none
  let some d := atom | return some (t, rflE ty t)
  let dty ← whnfR (← inferType d)
  unless dty.isConstOf ``Bool || dty.isAppOfArity ``Decidable 1 do return none
  if (← read).later.any (·.1 == d) then return none
  let b ← branchOn known t d
  let side (known : Known) (sign : Bool) (h : Expr) : M (Option (Expr × Expr)) := do
    let (e', pf) ← b.decide ty sign h
    let some (s, pf') ← settle ty known e' | return none
    return some (s, transE ty e e' s pf pf')
  if let some (sign, h) ← b.known? known then return ← side known sign h
  let under (sign : Bool) : M (Option (Expr × Expr)) :=
    withVariable (mkConst `h) `h (if sign then b.q else neg b.q) fun h => do
      let some (s, pf) ← side ((b.q, sign, h) :: known) sign h | return none
      if s.containsFVar h.fvarId! then return none
      return some (s, ← mkLambdaFVars #[h] pf)
  let some (s₁, h₁) ← under true | return none
  let some (s₂, h₂) ← under false | return none
  if s₁ != s₂ then return none
  return some (s₁, mkAppN (mkConst ``join) #[ty, b.q, e, s₁, h₁, h₂])

/-- Is `b` a number read from bytes that are all known? If so, the number, and a proof that `b` is it. The
kernel cannot evaluate `b` itself, because the unknown rest of the machine occurs in it. -/
def knownBytes? (b : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (r, base, bytes) ← bytesRead? b | return none
  let #[n, e] := b.getAppArgs | return none
  let nat := mkConst ``Nat
  let mut value := 0
  let mut h := rflE nat (mkRawNatLit 0)
  for i in (List.range bytes.size).reverse do
    let byte := bytes[i]!
    h := mkAppN (mkConst ``readLE_byte) #[r, mkRawNatLit (base + i), mkRawNatLit (bytes.size - i - 1), mkRawNatLit byte, mkRawNatLit value, rflE nat (mkRawNatLit byte), h]
    value := byte + 256 * value
  let ty ← inferType b
  let x := mkApp2 (mkConst ``BitVec.ofNat) n (mkNatLit value)
  return some (x, mkApp2 (mkConst ``id [0]) (eqE ty b x) (mkAppN (mkConst ``congrArg [1, 1]) #[nat, ty, e, mkRawNatLit value, b.appFn!, h]))

/-- Is `b` a number read back from the bytes it was written as? If so, the number `x`, and
a proof of `b = x`. -/
def loaded? (b : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some known ← knownBytes? b then return known
  let (``BitVec.ofNat, #[n, e]) := b.getAppFnArgs | return none
  let (``readLE, #[r, base, k]) := e.getAppFnArgs | return none
  let first ← kw (mkApp2 (mkConst ``Region.byte) r base)
  let some x := first.find? fun e => e.isAppOfArity ``BitVec.toNat 2 | return none
  let sum := mkApp2 (mkConst ``leSum) k x
  let .ok true := Kernel.isDefEq (← evaluationEnv) (← getLCtx) e sum | return none
  unless ← isDefEq (← inferType x.appArg!) (← inferType b) do return none
  let le ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HPow.hPow #[mkNatLit 2, n], ← mkAppM ``HPow.hPow #[mkNatLit 256, k]])
  let h := mkAppN (mkConst ``load_stored) #[n, k, le, x.appArg!]
  return some (x.appArg!, mkApp2 (mkConst ``id [0]) (eqE (← inferType b) b x.appArg!) h)

/-- Is `b` the same number for every choice? The result of an operation on known floats mentions the choice of NaNs, but only
a NaN depends on it, and mostly a `muladd` gives the same number however it rounds. If so, the number, and a proof that `b`
is it. -/
partial def withoutChoice? (b : Expr) : M (Option (Expr × Expr)) := do
  let config := (← read).config
  let config := if config.isAppOf ``localConfig then config.appArg! else config
  let (``withChoices, #[_, choice, _, fused, _, _, _]) := config.getAppFnArgs | return none
  let unnumbered := b.replace fun e => if e.isAppOfArity ``Config.numbered 2 then some e.appFn!.appArg! else none
  unless choice.isFVar && b.containsFVar choice.fvarId! && !unnumbered.hasAnyFVar (!config.containsFVar ·) do return none
  let (``BitVec, #[w]) := (← whnfR (← inferType b)).getAppFnArgs | return none
  let (``Option, #[T]) := (← whnfR (← inferType choice)).getAppFnArgs | return none
  let put (a c b : Expr) : Expr := b.replace fun e => if e == a then some c else none
  let noChoice := mkApp (mkConst ``Option.none [0]) T
  let isRounding (e : Expr) : Bool := e.isApp && e.appFn! == fused && !e.appArg!.hasFVar && !e.hasLooseBVars
  let unchosen := (put choice noChoice b).replace fun e => if isRounding e then some (mkConst ``Bool.false) else none
  let some n := (← kw (mkApp2 (mkConst ``BitVec.toNat) w unchosen)).rawNatLit? | return none
  let number := mkApp2 (mkConst ``BitVec.ofNat) w (mkNatLit n)
  -- A proof of `b = number`, for both ways to round and for each choice of NaNs.
  let rec prove (b : Expr) : MetaM (Option Expr) := do
    let motive (a : Expr) : MetaM Expr := do
      withLocalDeclD `a (← inferType a) fun c => do mkLambdaFVars #[c] (← mkEq (put a c b) number)
    if let some a := b.find? isRounding then
      let some once ← prove (put a (mkConst ``Bool.true) b) | return none
      let some twice ← prove (put a (mkConst ``Bool.false) b) | return none
      return some (mkAppN (mkConst ``Bool.rec [0]) #[← motive a, twice, once, a])
    if b.containsFVar choice.fvarId! then
      let some default ← prove (put choice noChoice b) | return none
      let some chosen ← withLocalDeclD `choose T fun c => do
        (← prove (put choice (mkApp2 (mkConst ``Option.some [0]) T c) b)).mapM (mkLambdaFVars #[c] ·) | return none
      return some (mkAppN (mkConst ``Option.rec [0, 0]) #[T, ← motive choice, default, chosen, choice])
    let .ok true := Kernel.isDefEq (← evaluationEnv) (← getLCtx) b number | return none
    return some (mkApp2 (mkConst ``id [0]) (← mkEq b number) (← mkEqRefl number))
  return (← prove b).map (number, ·)

/-- Decoding identifies all NaNs and preserves every other bit pattern, including signed zero. -/
private theorem fpiseq {n : Nat} {α : Type} (read : BitVec n → α) (bits : α → BitVec n) (nan : α)
    (hn : ∀ a, isNaNBits n a.toNat = true ↔ read a = nan)
    (hb : ∀ a, isNaNBits n a.toNat ≠ true → bits (read a) = a) (a b : BitVec n) :
    ((isNaNBits n a.toNat && isNaNBits n b.toNat) || a.toNat == b.toNat) = true ↔ read a = read b := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, hn, toNat_beq]
  constructor
  · rintro (⟨ha, hb⟩ | rfl)
    · exact ha.trans hb.symm
    · rfl
  · intro h
    by_cases ha : read a = nan
    · exact .inl ⟨ha, h.symm.trans ha⟩
    · have left := hb a (by rwa [Ne, hn])
      have right := hb b (by rwa [Ne, hn, ← h])
      exact .inr (left.symm.trans ((congrArg bits h).trans right))

private theorem fpiseq64 (a b : BitVec 64) :
    (if (isNaNBits 64 a.toNat && isNaNBits 64 b.toNat) || a.toNat == b.toNat then 1#8 else 0#8) =
      if decide (read64 a = read64 b) then 1#8 else 0#8 :=
  bool_byte (fpiseq read64 (·.toBits.toBitVec) Float.nan
    (fun x => by rw [float_nan_bits]; exact float_nan_eq _) read64_bits a b)

private theorem fpiseq32 (a b : BitVec 32) :
    (if (isNaNBits 32 a.toNat && isNaNBits 32 b.toNat) || a.toNat == b.toNat then 1#8 else 0#8) =
      if decide (read32 a = read32 b) then 1#8 else 0#8 :=
  bool_byte (fpiseq read32 (·.toBits.toBitVec) Float32.nan
    (fun x => by rw [float_nan_bits32]; exact float_nan_eq32 _) read32_bits a b)

/-- A readable form of the payload that intrinsic `op` returned, and a proof.
`type` is the result's Julia type. -/
def intrinsicForm? (op : Name) (args : List Expr) (type payload : Expr) : M (Option (Expr × Expr)) := do
  let use (lemma_ : Name) (xs : Array Expr) (inst : Option Expr := none) : MetaM (Option (Expr × Expr)) := do
    let h ← match inst with
      | none => mkAppM lemma_ xs
      | some inst => mkAppOptM lemma_ ((xs.push inst).map some)
    let some (_, lhs, rhs) := (← inferType h).eq? | return none
    -- The payload is the left side once evaluated.
    let .ok true := Kernel.isDefEq (← evaluationEnv) (← getLCtx) payload lhs | return none
    return some (rhs, mkApp2 (mkConst ``id [0]) (← mkEq payload rhs) h)
  let bits? (e : Expr) : Option Expr := if e.isAppOfArity ``Val.bits 3 then some e.appArg! else none
  let isSigned : M Bool := do
    let k := type.getAppArgs[0]!
    let wk := mkApp (mkConst ``World.wk) (← read).world
    [``WellKnown.int8, ``WellKnown.int16, ``WellKnown.int32, ``WellKnown.int64].anyM fun f =>
      return (Kernel.isDefEq (← evaluationEnv) (← getLCtx) k (mkApp (mkConst f) wk)) matches .ok true
  let isBool (e : Expr) := e.isAppOf ``ite
  if ← isBoolType type then
    if op == ``Builtin.fpiseq then
      let [a, b] := args | return none
      let (``Val.bits, #[_, n, x]) := a.getAppFnArgs | return none
      let some y := bits? b | return none
      match ← getNatValue? n with
      | some 64 => return ← use ``fpiseq64 #[x, y]
      | some 32 => return ← use ``fpiseq32 #[x, y]
      | _ => return none
    -- `&`, `|`, `xor` and `!` on Booleans: arguments that store `p` and `q`.
    let condition (e : Expr) : Option (Expr × Expr) :=
      if e == byte 1 then some (mkConst ``True, mkConst ``instDecidableTrue)
      else if e == byte 0 then some (mkConst ``False, mkConst ``instDecidableFalse)
      else match e.getAppFnArgs with
        | (``ite, #[_, q, inst, a, b]) => if a == byte 1 && b == byte 0 then some (q, inst) else none
        | _ => none
    let some conditions := args.mapM fun a => (bits? a).bind condition | return none
    let lemma_ : List (Name × Name) := [(``Builtin.not_int, ``not_bool), (``Builtin.and_int, ``and_bool),
      (``Builtin.or_int, ``or_bool), (``Builtin.xor_int, ``xor_bool)]
    let some lemma_ := lemma_.lookup op | return none
    let h ← mkAppOptM lemma_ ((conditions.map (some ·.1)) ++ (conditions.map (some ·.2))).toArray
    let some (_, lhs, rhs) := (← inferType h).eq? | return none
    let .ok true := Kernel.isDefEq (← evaluationEnv) (← getLCtx) payload lhs | return none
    return some (rhs, mkApp2 (mkConst ``id [0]) (← mkEq payload rhs) h)
  match op, args with
  | ``Builtin.neg_int, [a] =>
    let some a := bits? a | return none
    use ``neg_int #[a]
  | ``Builtin.not_int, [a] =>
    let some a := bits? a | return none
    use ``not_int #[a]
  | ``Builtin.bitcast, [_, a] =>
    let some a := bits? a | return none
    use ``Import.bitcast #[a]
  | ``Builtin.ctpop_int, [a] =>
    let some a := bits? a | return none
    use ``ctpop_int #[a]
  | ``Builtin.cttz_int, [a] =>
    let some a := bits? a | return none
    use ``cttz_int #[a]
  | ``Builtin.ctlz_int, [a] =>
    let some a := bits? a | return none
    use ``ctlz_int #[a, ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, (← inferType a).appArg!])]
  | ``Builtin.bswap_int, [a] =>
    let some a := bits? a | return none
    let some lemma_ := [(some 8, ``bswap8), (some 16, ``bswap16), (some 32, ``bswap32), (some 64, ``bswap64)].lookup (← getNatValue? (← inferType a).appArg!)
      | return none
    use lemma_ #[a]
  | ``Builtin.sext_int, [_, a] =>
    let some a := bits? a | return none
    use ``sext_int #[(← inferType payload).appArg!, a]
  | ``Builtin.zext_int, [_, a] =>
    let some a := bits? a | return none
    let m := (← inferType payload).appArg!
    if isBool a then
      let args := a.getAppArgs
      return ← use ``zext_bool #[m, args[1]!] args[2]!
    use ``zext_int #[m, a]
  | ``Builtin.trunc_int, [_, a] =>
    let some a := bits? a | return none
    let m := (← inferType payload).appArg!
    if ← isSigned then
      let le ← mkDecideProof (← mkAppM ``LE.le #[m, (← inferType a).appArg!])
      use ``trunc_int_signed #[m, le, a]
    else use ``zext_int #[m, a]
  | _, [a, b] =>
    let some a := bits? a | return none
    let some b := bits? b | return none
    let some lemma_ := binary.lookup op | return none
    use lemma_ #[a, b]
  | _, _ => return none
where
  binary : List (Name × Name) := [
    (``Builtin.add_int, ``ofInt_add_toInt), (``Builtin.sub_int, ``ofInt_sub_toInt), (``Builtin.mul_int, ``ofInt_mul_toInt),
    (``Builtin.and_int, ``and_int), (``Builtin.or_int, ``or_int), (``Builtin.xor_int, ``xor_int),
    (``Builtin.shl_int, ``shl_int), (``Builtin.lshr_int, ``lshr_int), (``Builtin.ashr_int, ``ashr_int),
    (``Builtin.sdiv_int, ``ofInt_tdiv_toInt), (``Builtin.checked_sdiv_int, ``ofInt_tdiv_toInt),
    (``Builtin.srem_int, ``ofInt_tmod_toInt), (``Builtin.checked_srem_int, ``ofInt_tmod_toInt),
    (``Builtin.udiv_int, ``udiv_int), (``Builtin.checked_udiv_int, ``udiv_int),
    (``Builtin.urem_int, ``urem_int), (``Builtin.checked_urem_int, ``urem_int), (``Builtin.flipsign_int, ``flipsign_int)]

/-! ## Results -/

/-- One enclosing loop, regardless of how many shapes its state can take. -/
structure Head where
  id : Nat
  site : Expr
  place : Nat × Expr × Expr
  ssa : Expr
  variants : Array LoopVariant
  /-- Variables of the pass being explored. -/
  xs : Array Expr := #[]
  /-- Variables and facts on the path to the loop. -/
  scope : LocalContext
  known : Known

/-- The call that a run describes. -/
structure Over where
  id : Nat
  /-- Variables for the frames that wait. -/
  frames : Expr
  rets : Array Ret
  /-- A region ends at this statement. A branch keeps its incoming SSA values,
  a call also keeps the result it just computed. -/
  join : Option (Expr × Option Expr) := none

/-- What a result says: `Does q heads s out`, relative to the enclosing `loops`, innermost first. -/
structure Goal where
  E : Expr
  q : Expr
  T : Expr
  heads : Expr
  /-- No state in `heads` has finished. -/
  isOpen : Expr
  loops : List Head := []
  /-- If the run is about a call: where it is over. -/
  over : Option Over := none
  /-- The calls that are being described, innermost first. -/
  active : List Callee := []
  /-- The variables that a description may use. -/
  root : LocalContext := {}

/-- A call that is being run step by step. -/
structure OpenCall where
  /-- The number of frames that wait for it. -/
  depth : Nat
  /-- The call with its payloads abstracted. -/
  key : Expr
  id : Nat
  /-- `Path.repetitions` when it was made. -/
  repetitions : Nat
  /-- It runs a method with a few statements, such as `max`. A theorem about it would hide from the caller which
  number it chose. -/
  small : Bool

structure Path where
  splits : Nat := 0
  /-- A split on the way here has another side that is not followed yet. -/
  waiting : Bool := false
  /-- By their `site?`: the number of splits so far, and the state. -/
  visits : List (Expr × Nat × Expr) := []
  calls : List OpenCall := []
  /-- How often this path came out of a call that another path had come out of. -/
  repetitions : Nat := 0

structure Res where
  out : Expr
  proof : Expr
  /-- The conditions on this path exclude each other: `out` means nothing, and `proof` proves `False`. -/
  dead : Bool := false
  /-- The number of steps since the last part of `proof` that is a theorem of its own. -/
  steps : Nat := 0
  deriving Inhabited

/-- After so many steps a proof becomes a theorem of its own: the kernel follows a proof only up to some depth. -/
def longestProof : Nat := 100

def endTy := mkConst ``End
def sumE (a b : Expr) : Expr := mkApp2 (mkConst ``Sum [0,0]) a b

def Goal.final (g : Goal) : Expr := toExpr g.over.isNone

def Goal.outTy (g : Goal) : Expr := mkApp (mkConst ``Option [0]) (sumE g.T endTy)

/-- The run is over in the state `s` with the outcome `o`, where `claim` holds by `h`. -/
def Goal.done (g : Goal) (s o : Expr) (claim h : Expr) : Res where
  out := mkApp2 (mkConst ``Option.some [0]) (sumE g.T endTy)
    (mkApp3 (mkConst ``Sum.inr [0,0]) g.T endTy (mkApp3 (mkConst ``End.mk) o (s.getArg! 2) claim))
  proof := mkAppN (mkConst ``Does.done) #[g.T, g.E, g.q, g.heads, s, o, claim, rflE (mkConst ``Control) (mkApp (mkConst ``Control.finished) o), h, mkConst ``True.intro]

def Goal.seg (g : Goal) (k : Nat) (s t h : Expr) (r : Res) : Res := if r.dead then r else
  { r with proof := mkAppN (mkConst ``Does.seg) #[g.T, g.E, g.final, g.q, g.heads, s, t, r.out, mkNatLit k, h, r.proof], steps := r.steps + 1 }

/-- The discarded heap must not carry private variables out of a method's theorem. -/
def Goal.unknown (g : Goal) (s : Expr) : Res :=
  let heap := mkApp2 (mkConst ``Array.mk [0]) (mkConst ``HeapObject) (mkApp (mkConst ``List.nil [0]) (mkConst ``HeapObject))
  let e := mkApp3 (mkConst ``End.mk) (mkApp (mkConst ``Outcome.gap) (mkConst ``undef)) heap (mkConst ``True)
  { out := mkApp2 (mkConst ``Option.some [0]) (sumE g.T endTy) (mkApp3 (mkConst ``Sum.inr [0,0]) g.T endTy e)
    proof := mkAppN (mkConst ``Does.unknown) #[g.T, g.E, g.final, g.q, g.heads, s, heap] }

/-- A path on which the theorem makes no claim, even about the final heap. -/
def undefinedOut (out : Expr) : Bool := Id.run do
  unless out.isAppOf ``Option.some && out.appArg!.isAppOf ``Sum.inr do return false
  let e := out.appArg!.appArg!
  return e.isAppOf ``End.mk && e.getArg! 0 == mkApp (mkConst ``Outcome.gap) (mkConst ``undef)

/-- Each continuation of a call has the same undefined result. -/
partial def undefinedReturns (k : Expr) : Bool :=
  if k.isAppOf ``Sum.elim then undefinedOut (k.getArg! 3).getLambdaBody && undefinedReturns k.appArg!
  else k.isAppOf ``Empty.elim

/-- `s = t`, by `h`. -/
def Goal.at_ (g : Goal) (s t h : Expr) (r : Res) : Res := if r.dead then r else
  { r with proof := mkAppN (mkConst ``Does.at_) #[g.T, g.E, g.final, g.q, g.heads, s, t, r.out, h, r.proof] }

/-- `r₁` and `r₂` are what happens under `q` and `¬q`, each with a proof that takes that condition. -/
def Goal.split (g : Goal) (s q : Expr) (r₁ r₂ : Res) : MetaM Res := do
  if r₁.dead && r₂.dead then return { r₁ with proof := mkApp r₂.proof r₁.proof }
  if r₁.dead || r₂.dead then
    let r := if r₁.dead then r₂ else r₁
    return { r with proof := mkAppN (mkConst (if r₁.dead then ``only_false else ``only_true)) #[q, mkAppN (mkConst ``Does) #[g.T, g.E, g.final, g.q, g.heads, s, r.out], r₁.proof, r₂.proof] }
  if r₁.out == r₂.out then
    let p := mkAppN (mkConst ``Does) #[g.T, g.E, g.final, g.q, g.heads, s, r₁.out]
    return { out := r₁.out, proof := mkApp4 (mkConst ``either_way) q p r₁.proof r₂.proof, steps := max r₁.steps r₂.steps + 1 }
  let inst ← synthInstance (mkApp (mkConst ``Decidable) q)
  return { out := mkAppN (mkConst ``ite [1]) #[g.outTy, q, inst, r₁.out, r₂.out]
           proof := mkAppN (mkConst ``Does.split) #[g.T, g.E, g.final, g.q, g.heads, s, r₁.out, r₂.out, q, inst, r₁.proof, r₂.proof]
           steps := max r₁.steps r₂.steps + 1 }

/-- `depwarn(...)` for `var"#depwarn#963"(...)`, the name that Julia gives to the body of a method with keywords. -/
def withoutNumber (signature : String) : String := match signature.splitOn "\"" with
  | "var" :: internal :: rest => match (internal.splitOn "#").find? (!·.isEmpty) with
    | some n => if n.isNat then signature else n ++ "\"".intercalate rest
    | none => signature
  | _ => signature

/-- `f(x::Int64) @ Main /folder/file.jl:3` for the reader: the folder is not interesting. -/
def methodLabel (name : String) : String :=
  match name.splitOn " @ " with
  | signature :: place => s!"`{withoutNumber signature}`, {((" @ ".intercalate place).splitOn "/").getLast!}"
  | [] => name

/-- Where the machine is: the method the top frame of `s` runs. -/
def currentMethod? (s : Expr) : M (Option String) := do
  let (``List.cons, #[_, fr, _]) := s.getAppArgs[3]!.getAppFnArgs | return none
  let methods := mkApp (mkConst ``World.methods) (← read).world
  let m ← mkAppM ``GetElem?.getElem? #[methods, fr.getAppArgs[0]!]
  return (← evalString? (← mkAppM ``Option.map #[mkConst ``MethodDef.name, m])).map methodLabel

/-- Does the state `s` lie inside one of Base's functions that turn values into text? -/
partial def buildsText (s : Expr) : M Bool := do
  let methods := mkApp (mkConst ``World.methods) (← read).world
  let rec go (frames : Expr) : M Bool := do
    let (``List.cons, #[_, fr, rest]) := frames.getAppFnArgs | return false
    let m ← mkAppM ``GetElem?.getElem? #[methods, fr.getAppArgs[0]!]
    let name := (← evalString? (← mkAppM ``Option.map #[mkConst ``MethodDef.name, m])).getD ""
    let words := ((name.splitOn "(").headD "").splitOn "#"
    if (name.splitOn " @ Base").length > 1 &&
        words.any (· ∈ ["string", "print_to_string", "print", "show", "repr", "sprint"]) then return true
    go rest
  go s.getAppArgs[3]!

/-- What the runs of a method did with text that is made from unknown values. -/
inductive TextUse where
  | none
  /-- A run stopped because it needs such a text. -/
  | asked
  /-- A run depends on the text. -/
  | read
  /-- The code that makes the text runs like any other. -/
  | run
  deriving Inhabited

initialize textUse : IO.Ref TextUse ← IO.mkRef .none

/-- The bytes of a text that `Config.text` chose. -/
def isChosenText (e : Expr) : Bool := e.getAppFn.isFVar && e.getAppNumArgs == 2 && ((e.getArg! 0).nat? <|> (e.getArg! 0).rawNatLit?).isSome

def topFrame? (s : Expr) : Option (Array Expr × Expr) :=
  match s.getAppArgs[3]!.getAppFnArgs with
  | (``List.cons, #[_, fr, rest]) => some (fr.getAppArgs, rest)
  | _ => none

private def hasCatch (s : Expr) : M Bool := do
  if (← read).catching then return true
  let some (_, frames) := (s.getArg! 3).listLit? | return false
  return frames.any fun fr => (fr.getArg! 7).listLit?.any fun (_, handlers) =>
    handlers.any fun h => (h.getArg! 0).nat? != some 0

private def caughtAllocation :=
  "an allocation above 2 TiB can throw `OutOfMemoryError` and enter the `catch` block"

/-- The innermost SIMD loop, including callers hidden by a method theorem. -/
partial def simdAt? (s : Expr) : M (Option UndefinedAt) := do
  let cfg ← read
  if cfg.simdBodies.isEmpty then return none
  let some (fr, rest) := topFrame? s | return cfg.simdCaller
  let stage := match fr[2]!.getAppFnArgs with
    | (``FrameCode.method, _) => some 0
    | (``FrameCode.staged, #[k]) => (k.nat? <|> k.rawNatLit?).map (· + 1)
    | _ => none
  let number (i : Nat) := fr[i]!.nat? <|> fr[i]!.rawNatLit?
  if let (some stage, some id, some line) := (stage, number 0, number 3) then
    for b in cfg.simdBodies do
      if b.id == id && b.stage == stage && b.first ≤ line && line ≤ b.last then
        return some { id, line, method := (← currentMethod? s).getD "", reason := b.reason }
  simdAt? (mkAppN s.getAppFn (s.getAppArgs.set! 3 rest))

/-- Stop the whole attempt, including any speculative description of a call. -/
def stop (s : Expr) (reason : MessageData) : M α := do
  let msg := match ← currentMethod? s with
    | some m => m!"{reason} (in {m})"
    | none => reason
  throw (.internal runFailure (({} : KVMap).setString `reason (← msg.toString)))

/-- Only the interpreter can end a path this way. Proof failures and retry requests pass through. -/
private def onPath (m : Goal) (s : Expr) (action : M Res) : M Res := do
  try action catch e =>
    let .internal tag data := e | throw e
    unless tag == pathFailure do throw e
    let number (i : Nat) := ((topFrame? s).bind fun (fr, _) => fr[i]!.nat? <|> fr[i]!.rawNatLit?).getD 0
    let reason := data.getString `reason
    let at_ ← match (← simdAt? s).filter (·.reason == reason) with
      | some site => pure site
      | none => pure { id := number 0, method := (← currentMethod? s).getD "", line := number 3, reason }
    modify fun st => if st.undefined.contains at_ then st else { st with undefined := st.undefined.push at_ }
    trace[julia.run] "UNDEFINED {(← get).explored} steps: {at_.reason} (at {at_.method}, statement {at_.line})"
    return m.unknown s

/-- A refusal due to the Julia code on the current path. -/
def refuse (s : Expr) (reason : MessageData) : M α := do
  let here := (((topFrame? s).map (·.1)).getD #[]).push s.getAppArgs[6]!
  let chosen := here.any fun e => (e.find? isChosenText).isSome
  if chosen then textUse.set .read
  if chosen || (← buildsText s) then
    throwError "it turns values into text while it runs, which is only supported for the message of an error"
  pathError (← reason.toString)

/-- A Julia method that a run needed and that was exported without its body. -/
structure MissingBody where
  name : String
  /-- The heap, the function and its arguments. -/
  call : Option (Expr × Expr × Expr) := none

/-- What the runs in this process found missing. The import exports these bodies and tries again. -/
initialize missingBodies : IO.Ref (Array MissingBody) ← IO.mkRef #[]

/-- Stop in the state `s`: the interpreter has no rule for what comes next, because `why`. -/
def refuseGap (s why : Expr) (call : Option (Expr × Expr × Expr) := none) : M α := do
  let why ← evalString why
  if (← read).placement.isSome && (why.startsWith "nonlocal builtin: " || why.startsWith "nonlocal foreign call: " ||
      why == "nonlocal copyast" || why == objectParameterGap) then
    let st ← get
    if st.heads.isEmpty && st.unrolled.isEmpty && st.callees.isEmpty then throw (.internal nonlocalOp)
    refuse s why
  let staged (rest : String) : String := " at ".intercalate ((rest.splitOn " at ").dropLast)
  let some name := (why.dropPrefix? "untranslated method body: ").map (·.toString) <|>
      (why.dropPrefix? "no staged code for generated method ").map (staged ·.toString)
    | do
      if why.startsWith "foreign call: __gmp" then
        refuse s "it uses `BigInt`, which leaves the arithmetic to the C library GMP. Use `Int64` or another integer type of fixed size"
      if why.startsWith "foreign call: mpfr" then
        refuse s "it uses `BigFloat`, which leaves the arithmetic to the C library MPFR. Use `Float64` or `Float32`"
      if why == unwrittenGap then
        refuse s "it reads memory before anything is written there, such as an array made with `undef` or a field that `new` \
          left out, so its result can be anything"
      if why == "missing OutOfMemoryError declaration" then
        refuse s "it makes an array whose length depends on the arguments, which is not supported yet"
      if let some name := why.dropPrefix? "unexported global: " <|> why.dropPrefix? "unexported global value: " then
        refuse s m!"it reads the global `{name.toString}`, whose contents can change or are too large to export. Pass what it needs \
          as an argument or make it an immutable constant, such as a tuple"
      refuse s m!"it needs something julia2lean does not model: {why}"
  missingBodies.modify (·.push { name, call })
  -- Even if the run holds a chosen text here, it does not depend on it: the next attempt has this body.
  stop s m!"it calls {methodLabel name}, whose code was not exported"

/-- If the conditions on this path exclude each other: a result for it. -/
def impossible? (known : Known) : M (Option Res) := do
  return (← arithmetic? (known.map (·.2.2)) (mkConst ``False) (rules := (← read).numberRules)).map fun proof => { out := default, proof, dead := true }

/-- Estimate work up to the next decision. Prefer an early return or a branch
with fewer calls, so that an expensive alternative cannot hide a short one.
A comparison that was just decided can also decide a test, here or in the method that called this one. -/
private def branchWork (s : State) : Nat := Id.run do
  let fr :: rest := s.frames | return 0
  let start := match s.control with
    | .running => some fr
    | .returning v => some (fr.store v)
    | _ => none
  let some start := start | return 0
  let mut (fr, rest) := (start, rest)
  let mut calls := 0
  let mut decided := fr.pc - 1
  for _ in [:16] do
    match fr.body.code[fr.pc - 1]? with
    | some (.ret a) =>
      let (.ssa k, some v, up :: others) := (a, fr.ssa[decided - 1]?, rest) | return 2 * calls
      unless k == decided && (asBool s.world v).isSome do return 2 * calls
      (fr, rest) := (up.store v, others)
      decided := fr.pc - 1
      continue
    | some (.goto j) =>
      if j ≤ fr.pc then break
      fr := { fr with pc := j }
      continue
    | some (.gotoIfNot (.ssa k) j) =>
      unless k == decided do break
      let some yes := (fr.ssa[k - 1]?).bind (asBool s.world) | break
      if !yes && j ≤ fr.pc then break
      fr := { fr with pc := if yes then fr.pc + 1 else j }
      decided := 0
      continue
    | some (.gotoIfNot ..) | none => break
    | some (.eval (.call f _)) | some (.assign _ (.call f _)) =>
      calls := calls + 1
      let f := match f with
        | .ssa k => match fr.body.code[k - 1]? with | some (.eval (.arg g)) => g | _ => f
        | _ => f
      if evalArg s.world fr f matches .ok (.builtin .throw) then return 2 * calls
    | _ => pure ()
    fr := { fr with pc := fr.pc + 1 }
  return 2 * calls + 1

private def Branch.first (b : Branch) (ty s : Expr) : M Bool := do
  unless ty == stateTy do return true
  let cost (sign : Bool) := withLocalDeclD `cond (if sign then b.p else neg b.p) fun h => do
    let d := mkApp2 (mkConst (if sign then ``Decidable.isTrue else ``Decidable.isFalse)) b.p h
    return (← kw (mkApp (mkConst ``branchWork) (b.F.beta #[d]))).rawNatLit?
  let some yes ← cost true | return true
  let some no ← cost false | return true
  return yes ≤ no

mutual

/-- Decide the comparisons `e : ty` is stuck on, one path at a time, and go on with `k`
from each normal form. `s` is the state the results are about. -/
partial def resolve (m : Goal) (s ty e : Expr) (known : Known) (path : Path)
    (k : Known → Path → Expr → Expr → M Res) : M Res := go known path e (rflE ty e)
where
  /-- Go on with `e'`, which is `e` with some comparisons decided, by `eq : e = e'`. -/
  go (known : Known) (path : Path) (e' eq : Expr) : M Res := do
    if let some (t, pf) ← settle ty known e' then return ← k known path t (transE ty e e' t eq pf)
    let (t, atom) ← (nf ty e').run none
    let some d := atom | throwError "not stuck"
    if (← read).later.any (·.1 == d) then
      startAgain "the run depends on a choice" fun s => { s with needsLater := true }
    if (← whnfR (← inferType d)).isConstOf ``Nat then
      -- `e'` has proofs about the unknown number in it, and `e` has not.
      if let some r ← eachValue? m s ty e d known path k then return r
      refuse s "it computes an index, for example into a table, that can have too many values"
    let b ← branchOn known t d fun why => refuse s why
    let side (known : Known) (path : Path) (sign : Bool) (h : Expr) : M Res := do
      let (e'', pf) ← b.decide ty sign h
      go known path e'' (transE ty e e' e'' eq pf)
    if let some (sign, h) ← b.known? known then return ← side known path sign h
    if !((← textUse.get) matches .run) && (← buildsText s) then refuse s "it turns a number into text"
    trace[julia.run] "{(← get).explored} steps: undecided {b.q}"
    let first ← b.first ty s
    let under (sign : Bool) : M Res :=
      withVariable (mkConst `h) `h (if sign then b.q else neg b.q) fun h => do
        let r ← onPath m s <| side (← Known.assume known b.q sign h) { path with splits := path.splits + 1, waiting := path.waiting || sign == first } sign h
        if !r.dead && r.out.containsFVar h.fvarId! then throwError "the result mentions a path hypothesis"
        return { r with proof := ← mkLambdaFVars #[h] r.proof }
    let some x ← (try some <$> under first catch e => do
        let some (_, .unknown) := (← get).news | throw e
        pure none)
      | do
        -- The other path can say how the call is over.
        let news := (← get).news
        modify fun s => { s with news := none }
        discard <| under (!first)
        modify fun s => { s with news }
        throwError "it always calls itself"
    let y ← under (!first)
    if first then m.split s b.q x y else m.split s b.q y x

/-- Go on from `e`, whose evaluation needs the unknown number `d`, with one path for each value of a number that `d`
depends on, if there is one that can only have a few. -/
partial def eachValue? (m : Goal) (s ty e d : Expr) (known : Known) (path : Path)
    (k : Known → Path → Expr → Expr → M Res) : M (Option Res) := do
  let facts := known.map (·.2.2)
  let names ← namedNumbers
  -- The numbers that `d` depends on, first those that are not computed.
  let rec origins (e : Expr) (found : Array Expr) (depth : Nat) : MetaM (Array Expr) := do
    (← machineNumbers e).foldlM (init := found) fun found x => do
      if found.contains x then return found
      match depth, names.find? (·.1 == x) with
      | n+1, some (_, value, _) => return (← origins value found n).push x
      | _, _ => return found.push x
  let origins ← origins d #[] names.size
  let value (x v h : Expr) (known : Known) (path : Path) : M Res := do
    let (e', pf) ← withValue names x v h ty e
    resolve m s ty e' known path fun known path t pf' => k known path t (transE ty e e' t pf pf')
  -- Does the value `v` of `x` say more about `e`?
  let decides (x v : Expr) : M Bool := do
    withLocalDeclD `h (← mkEq x v) fun h => return (← withValue names x v h ty e).1 != e
  for x in origins do
    for (q, sign, h) in known do
      if let some (_, y, v) := q.eq? then
        if sign && y == x && closed v then if ← decides x v then return some (← value x v h known path)
  for x in origins do
    let width := (← inferType x).appArg!
    let literal (n : Int) : M Expr := payload (mkApp2 (mkConst ``BitVec.ofInt) width (toExpr n))
    unless ← decides x (← literal 0) do continue
    let some (low, high) ← range? facts x | continue
    let rec go (n : Int) (known : Known) (path : Path) (left : Nat) : M Res := do
      let q := eqE (← inferType x) x (← literal n)
      match left with
      | 0 =>
        let some h ← arithmetic? (known.map (·.2.2)) q | throwError "the last value of an unknown number is not certain"
        value x (← literal n) h known path
      | left+1 => do
        let under (sign : Bool) (next : Known → Path → Expr → M Res) : M Res :=
          withVariable (mkConst `h) `h (if sign then q else neg q) fun h => do
            let r ← onPath m s <| next (← Known.assume known q sign h) { path with splits := path.splits + 1, waiting := path.waiting || sign } h
            return { r with proof := ← mkLambdaFVars #[h] r.proof }
        m.split s q (← under true fun known path h => do value x (← literal n) h known path) (← under false fun known path _ => go (n + 1) known path left)
    trace[julia.run] "{(← get).explored} steps: {x} is one of {low} to {high}"
    return some (← go low known path (high - low).toNat)
  return none
where
  /-- The machine numbers in `e` that are variables, or the bits of one. -/
  machineNumbers (e : Expr) : MetaM (Array Expr) := do
    let bits (e : Expr) : Bool := e.isApp && e.appArg!.isFVar && e.getAppFn.constName?.any (·.getString! == "toBitVec")
    (← subterms e fun e => e.isFVar || bits e).filterM fun e => return (← whnfR (← inferType e)).isAppOf ``BitVec
  /-- `e` with the value `v` for `x`, by `h : x = v`, and for the named numbers that this decides; with a proof. -/
  withValue (names : Array (Expr × Expr × Expr)) (x v h ty e : Expr) : M (Expr × Expr) := do
    let mut values := #[(x, v, h)]
    for (y, value, hy) in names do
      let (value', pf) ← substitute values (← inferType y) value
      if value' != value && closed value' then
        let v ← payload value'
        let pf ← mkEqTrans hy pf
        values := values.push (y, v, mkApp2 (mkConst ``id [0]) (← mkEq y v) pf)
    substitute values ty e
  substitute (values : Array (Expr × Expr × Expr)) (ty e : Expr) : MetaM (Expr × Expr) := do
    let mut e' := e
    let mut pf := rflE ty e
    for (x, v, h) in values do
      let put (y : Expr) := e'.replace fun t => if t == x then some y else none
      let next := put v
      if next == e' then continue
      let F ← withLocalDeclD `y (← inferType x) fun y => mkLambdaFVars #[y] (put y)
      pf := transE ty e e' next pf (mkAppN (mkConst ``congrArg [1,1]) #[← inferType x, ty, x, v, F, h])
      e' := next
    return (e', pf)

end

/-! ## Calls -/

/-- What compiled code finds out about the world. -/
def natively (k : NativeWorld → ReadM α) : M α := do
  let w ← match (← get).native with
    | some w => pure w
    | none => readWorld (← read).world
  let (r, types) ← (k w).run w.types
  modify ({ · with native := some { w with types } })
  return r

/-- The names in the signatures of the methods `ids`, as a constant, and a proof. -/
def headTableLemma (ids : Expr) : M (Expr × Expr) := do
  if let some r := (← get).tables[ids]? then return r
  let w := (← read).world
  let e := mkApp2 (mkConst ``headTable) w ids
  let ty ← inferType e
  let value := toExpr (← natively fun w => do
    let ids ← readList readNat ids
    return headTable (← w.withMethods ids) ids)
  let name := .num ((← read).base ++ `methods) ((← get).tables.size + 1)
  addChecked (.defnDecl { name, levelParams := [], type := ty, value, hints := .abbrev, safety := .safe })
  let table := mkConst name
  let r := (table, ← lemma_ (← mkEq e table) (← mkEqRefl table))
  modify fun s => { s with tables := s.tables.insert ids r }
  return r

/-- `mostSpecific w ids ts = .ok (some r)`, proved once, for the call that `s` makes. -/
def mostSpecificLemma (s ids ts : Expr) : M (Option (Expr × Expr)) := do
  let w := (← read).world
  let e := mkApp3 (mkConst ``mostSpecific) w ids ts
  if let some r := (← get).dispatches[e]? then return r
  let (fuel, hf) ← match (← get).fuel with
    | some r => pure r
    | none => do
      let limit := mkApp (mkConst ``relationFuel) w
      let fuel ← kw limit
      let r := (fuel, ← lemma_ (← mkEq limit fuel) (← mkEqRefl fuel))
      modify fun s => { s with fuel := some r }
      pure r
  let normal (e : Expr) : M Expr := do return (← (nf (← inferType e) e).run none).1
  let (table, ht) ← headTableLemma ids
  let (chains, few, best) ← natively fun w => do
    let ids ← readList readNat ids
    let ts ← readList readType ts
    let w ← w.withMethods ids
    let chains := ts.map (headChain w)
    let few := ((headTable w ids).filter (mayMatchRow chains)).map Prod.fst
    return (toExpr chains, toExpr few, mostSpecific w few ts)
  let ok ← match best with
    | .ok (some r) => mkAppM ``Result.ok #[toExpr (some r)]
    -- The kernel's evaluation says why there is no choice.
    | _ => normal (mkApp4 (mkConst ``mostSpecificAt) w few ts fuel)
  if let (``Result.gap, #[_, why]) := ok.getAppFnArgs then
    refuse s m!"Julia's choice of a method for a call depends on {← evalString why}, which is not supported"
  let (``Result.ok, #[_, live]) := ok.getAppFnArgs | return none
  if live.isAppOf ``Option.none then
    refuse s "it makes a call that no method fits, or several fit equally well. Julia throws a `MethodError` there, which is not supported"
  let (``Option.some, #[_, r]) := live.getAppFnArgs | return none
  let h ← lemma_ (← mkEq e ok) (mkAppN (mkConst ``mostSpecific_of)
    #[w, ids, few, ts, fuel, table, chains, r, hf, ht, ← mkEqRefl chains, ← mkEqRefl few, ← mkEqRefl ok])
  modify fun s => { s with dispatches := s.dispatches.insert e (r, h) }
  return some (r, h)

/-- `dispatch world heap f args = .ok r`: the method that the call runs, with a proof. -/
def dispatchLemma (s heap f args : Expr) : M (Option (Expr × Expr)) := do
  let w := (← read).world
  let resultTy (α : Expr) := mkApp (mkConst ``Result) (mkApp (mkConst ``List [0]) α)
  let all := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Val) f args
  let types ← mkAppM ``List.mapM #[mkApp2 (mkConst ``dispatchType) w heap, all]
  let (types, stuck) ← (nf (resultTy (mkConst ``JType)) types).run none
  if stuck.isSome || !types.isAppOf ``Result.ok || types.hasFVar then return none
  let (ids, stuck) ← (nf (resultTy (mkConst ``Nat)) (mkApp3 (mkConst ``candidateMethods) w heap f)).run none
  if stuck.isSome || !ids.isAppOf ``Result.ok then return none
  let (ts, is) := (types.appArg!, ids.appArg!)
  let some (r, h) ← mostSpecificLemma s is ts | return none
  return some (r, mkAppN (mkConst ``dispatch_of) #[w, heap, f, args, ts, is, r,
    rflE (resultTy (mkConst ``JType)) types, rflE (resultTy (mkConst ``Nat)) ids, h])

/-- Is method `id` the one that asks inference for a return type? The interpreter answers for it. -/
def isReturnTypeMethod (world id : Expr) : MetaM Bool := do
  let same ← mkAppM ``BEq.beq #[mkApp (mkConst ``World.returnTypeMethod) world, ← mkAppM ``Option.some #[id]]
  return (← kw same).isConstOf ``Bool.true

/-- One machine step that calls a Julia function: the next state, and a proof. -/
def callStep (s : Expr) : M (Expr × Expr) := do
  let a := s.getAppArgs
  let #[f, args] := a[6]!.getAppArgs | throwError "not a call"
  let some (r, hd) ← dispatchLemma s a[2]! f args | throwError "dispatch depends on a payload:{indentExpr a[6]!}"
  let pair := r.getAppArgs
  let (id, params) := (pair[2]!, pair[3]!)
  if ← isReturnTypeMethod a[0]! id then
    let (t, stuck) ← nfState (runE 1 s)
    if stuck.isSome then throwError "the types that inference is asked about depend on a payload"
    return (t, rflE stateTy t)
  let before := a[:6].toArray ++ #[f, args] ++ a[7:].toArray
  let true_ := rflE (mkConst ``Bool) (mkConst ``true)
  let false_ := rflE (mkConst ``Bool) (mkConst ``false)
  let valTy := mkApp (mkConst ``Option [0]) (mkConst ``Val)
  let text ← kw (mkAppN (mkConst ``chosenText) #[a[0]!, a[1]!, id, args])
  if let (``Option.some, #[_, v]) := text.getAppFnArgs then
    return (mkAppN (mkConst ``State.mk) (a.set! 6 (mkApp (mkConst ``Control.returning) v)),
      mkAppN (mkConst ``step_text) (before ++ #[id, params, v, true_, hd, false_, rflE valTy text]))
  if args.hasFVar && !((← textUse.get) matches .run) then
    let isTrue (e : Expr) : MetaM Bool := return (← kw e).isConstOf ``Bool.true
    if ← isTrue (← mkAppM ``List.contains #[mkApp (mkConst ``World.textMethods) a[0]!, id]) then
      if ← isTrue (mkApp3 (mkConst ``turnsIntoText) a[0]! id args) then
        textUse.set .asked
        throwError "it turns an unknown value into text"
      throwError "it turns a value into text that is not a number, a character, a string or a symbol, which is not supported. \
        In an error message, leave that value out"
  let frameTy := mkApp (mkConst ``Result) (mkConst ``Frame)
  let (fr, stuck) ← (nf frameTy (mkAppN (mkConst ``makeFrame) #[a[0]!, a[2]!, id, f, args, params])).run none
  if let (``Result.gap, #[_, why]) := fr.getAppFnArgs then refuseGap s why (some (a[2]!, f, args))
  if stuck.isSome || !fr.isAppOf ``Result.ok then throwError "no frame for the called method:{indentExpr fr}"
  let frame := fr.appArg!
  let frames := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Frame) frame a[3]!
  let next := mkAppN (mkConst ``State.mk) ((a.set! 3 frames).set! 6 (mkConst ``Control.running))
  let pf := mkAppN (mkConst ``step_call) (before ++ #[id, params, frame, true_, hd, false_, rflE valTy text, rflE frameTy fr])
  return (next, pf)

def special : List Name := [``Builtin.current_scope, ``Builtin.invokelatest, ``Builtin._call_latest,
  ``Builtin.invoke_in_world, ``Builtin._call_in_world, ``Builtin._call_in_world_total,
  ``Builtin.applicable, ``Builtin._apply_iterate, ``Builtin._typevar, ``Builtin.invoke,
  ``Builtin.«modifyfield!», ``Builtin.«memoryrefmodify!», ``Builtin.«modifyglobal!»,
  ``Builtin.atomic_pointermodify, ``Builtin.«setglobal!», ``Builtin.«swapglobal!»,
  ``Builtin.«replaceglobal!», ``Builtin.«setglobalonce!», ``Builtin.«swapfield!», ``Builtin.«memoryrefswap!»]

def fastFloatOps : List Name := [
  ``Builtin.add_float_fast, ``Builtin.sub_float_fast, ``Builtin.mul_float_fast,
  ``Builtin.div_float_fast, ``Builtin.min_float_fast, ``Builtin.max_float_fast,
  ``Builtin.eq_float_fast, ``Builtin.ne_float_fast, ``Builtin.lt_float_fast,
  ``Builtin.le_float_fast, ``Builtin.neg_float_fast, ``Builtin.sqrt_llvm_fast]

/-- Which arguments of a builtin say where in memory it works. -/
def placeArguments : Name → List Bool
  | ``Builtin.memoryrefnew => [true, true, false]
  | ``Builtin.memoryrefget | ``Builtin.memoryrefset! | ``Builtin.memoryrefoffset | ``Builtin.memoryref_isassigned => [true]
  | ``Builtin.getfield => [false, true]
  | ``Builtin.add_ptr | ``Builtin.sub_ptr => [true, true]
  | ``Builtin.pointerref => [true, true, false]
  | ``Builtin.pointerset => [true, false, true, false]
  | _ => []

/-- The numbers of `muladd`s and of NaN choices so far. -/
def choices (s : Expr) : Expr × Expr := ((s.getArg! 7).getArg! 0, (s.getArg! 7).getArg! 1)

/-- `n + 1` in normal form, for a number `n` of choices. -/
def nextNumber (n : Expr) : Expr := match n.nat?, n.getAppFnArgs with
  | some k, _ => mkNatLit (k + 1)
  | none, (``HAdd.hAdd, #[_, _, _, _, x, k]) => match k.nat? with | some k => mkNatAdd x (mkNatLit (k + 1)) | none => mkNatAdd n (mkNatLit 1)
  | none, _ => mkNatAdd n (mkNatLit 1)

/-- `Builtin.choosesNaN` of the constant `op`. -/
def choosesNaN (op : Expr) : Bool := op.constName! ∈ [
  ``Builtin.add_float, ``Builtin.sub_float, ``Builtin.mul_float, ``Builtin.div_float, ``Builtin.fma_float, ``Builtin.muladd_float,
  ``Builtin.sqrt_llvm, ``Builtin.min_float, ``Builtin.max_float, ``Builtin.floor_llvm, ``Builtin.ceil_llvm, ``Builtin.trunc_llvm,
  ``Builtin.rint_llvm, ``Builtin.fpext, ``Builtin.fptrunc]

/-- The configuration with which the plain builtin `op` runs in the state `s` (`Config.forCall`). -/
def configFor (s op : Expr) : Expr :=
  if choosesNaN op then mkApp2 (mkConst ``Config.numbered) (s.getArg! 1) (choices s).2 else s.getArg! 1

/-- What the plain builtin `op` does with `args` in the state `s`. -/
def builtinE (s op args : Expr) : Expr :=
  mkAppN (mkConst ``builtin) #[s.getArg! 0, s.getArg! 2, configFor s op, op, args, mkApp (mkConst ``Option.none [0]) (mkConst ``Bool), s.getArg! 9]

/-- The state after a plain builtin returned `r`, and the proof from `h : builtin ... = r`. -/
def builtinStep (s op args r h : Expr) : M (Expr × Expr) := do
  let a := s.getAppArgs
  let pre := a[:6].toArray ++ #[op, args] ++ a[7:].toArray
  let (calls, nans) := choices s
  let a := if choosesNaN op then a.set! 7 (mkApp2 (mkConst ``ChoiceCount.mk) calls (nextNumber nans)) else a
  let hp := rflE (mkConst ``Bool) (mkConst ``true)
  let finished (c m : Expr) := mkAppN (mkConst ``State.mk) (a.set! 6 (mkApp (mkConst ``Control.finished) (mkApp c m)))
  match r.getAppFnArgs with
  | (``Result.ok, #[_, act]) =>
    let returning (a : Array Expr) (v heap : Expr) := mkAppN (mkConst ``State.mk) ((a.set! 2 heap).set! 6 (mkApp (mkConst ``Control.returning) v))
    match act.getAppFnArgs with
    | (``BuiltinAction.value, #[v, heap]) => return (returning a v heap, mkAppN (mkConst ``step_value) (pre ++ #[v, heap, hp, h]))
    | (``BuiltinAction.foreign, #[v, heap, bindings]) =>
      return (returning (a.set! 9 bindings) v heap, mkAppN (mkConst ``step_foreign) (pre ++ #[v, heap, bindings, hp, h]))
    | _ => throwError "unsupported builtin result:{indentExpr act}"
  | (``Result.thrown, #[_, e]) =>
    let es := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Val) e a[4]!
    let t := mkAppN (mkConst ``State.mk) ((a.set! 4 es).set! 6 (mkApp (mkConst ``Control.unwinding) e))
    return (t, mkAppN (mkConst ``step_thrown) (pre ++ #[e, hp, h]))
  | (``Result.ub, #[_, m]) => return (finished (mkConst ``Outcome.ub) m, mkAppN (mkConst ``step_ub) (pre ++ #[m, hp, h]))
  | (``Result.gap, #[_, m]) => return (finished (mkConst ``Outcome.gap) m, mkAppN (mkConst ``step_gap) (pre ++ #[m, hp, h]))
  | _ => throwError "unsupported builtin result:{indentExpr r}"

/-- Move the NaN test inside the payload, so that a chain of operations does not
branch on the sign and payload of every intermediate NaN. The kernel checks the
result against `builtin` before the step can be used. -/
def floatStep? (s op args : Expr) : M (Option (Expr × Expr)) := do
  let opName := op.constName!
  let binary := [(``Builtin.add_float, ``FPOp.add), (``Builtin.sub_float, ``FPOp.sub),
                 (``Builtin.mul_float, ``FPOp.mul), (``Builtin.div_float, ``FPOp.div)]
  let cmp := [(``Builtin.eq_float, ``FPCmp.eq), (``Builtin.ne_float, ``FPCmp.ne),
              (``Builtin.lt_float, ``FPCmp.lt), (``Builtin.le_float, ``FPCmp.le)]
  let modes := [(``Builtin.floor_llvm, ``Rounding.floor), (``Builtin.ceil_llvm, ``Rounding.ceil),
                (``Builtin.trunc_llvm, ``Rounding.trunc), (``Builtin.rint_llvm, ``Rounding.nearest)]
  let arithmetic := binary.lookup opName
  let comparison := cmp.lookup opName
  let rounding := modes.lookup opName
  if arithmetic.isNone && comparison.isNone && rounding.isNone &&
      opName ∉ [``Builtin.fptosi, ``Builtin.fptoui, ``Builtin.sqrt_llvm, ``Builtin.min_float, ``Builtin.max_float,
        ``Builtin.copysign_float, ``Builtin.fma_float] then
    return none
  let st := s.getAppArgs
  let w := st[0]!
  let cfg := configFor s op
  let heap := st[2]!
  let complete (v h : Expr) : M (Option (Expr × Expr)) := do
    let r := mkApp2 (mkConst ``Result.ok) (mkConst ``BuiltinAction) (mkApp2 (mkConst ``BuiltinAction.value) v heap)
    return some (← builtinStep s op args r h)
  let some (_, vs) := args.listLit? | return none
  if opName == ``Builtin.fptosi || opName == ``Builtin.fptoui then
    let [target, a] := vs | return none
    let (``Val.type_, #[t]) := target.getAppFnArgs | return none
    let (``Val.bits, #[_, m, b]) := a.getAppFnArgs | return none
    let (``Option.some, #[_, width]) := (← kw (mkApp2 (mkConst ``primitiveWidth) w t)).getAppFnArgs | return none
    let n ← payload width
    let frozen ← withLocalDeclD `i (mkApp (mkConst ``Option [0]) (mkConst ``Int)) fun i => do
      let r ← kw (mkAppN (mkConst ``frozenFloatToInt) #[cfg, op, t, n, m, mkApp2 (mkConst ``BitVec.toNat) m b, i])
      let (``Result.ok, #[_, j]) := r.getAppFnArgs | throwError "the target has no configured float-to-integer conversion"
      mkLambdaFVars #[i] j
    let xs := #[toExpr (opName == ``Builtin.fptosi), n, m, b, frozen]
    let bits := mkApp2 (mkConst ``BitVec.ofInt) n (mkAppN (mkConst ``truncated) xs)
    if ← isBoolType t then
      let out ← mkDecide (← mkEq (← mkAppM ``HAnd.hAnd #[bits, byte 1]) (byte 1))
      return ← complete (mkApp3 (mkConst ``Val.bits) t n (storedBool out)) (mkAppN (mkConst ``fp_truncate_bool) #[w, heap, xs[0]!, m, b, frozen])
    return ← complete (mkApp3 (mkConst ``Val.bits) t n bits) (mkAppN (mkConst ``fp_truncate) (#[heap, t] ++ xs))
  let some a := vs.head? | return none
  let (``Val.bits, #[tag, width, x]) := a.getAppFnArgs | return none
  let some n ← getNatValue? width | return none
  unless n == 32 || n == 64 do return none
  let read := mkConst (if n == 64 then ``read64 else ``read32)
  if let some mode := rounding then
    let v := mkApp3 (mkConst ``Val.bits) tag width (mkApp4 (mkConst ``roundPayload) cfg (mkConst mode) width x)
    let r := mkApp2 (mkConst ``Result.ok) (mkConst ``BuiltinAction) (mkApp2 (mkConst ``BuiltinAction.value) v heap)
    return ← complete v (← mkEqRefl r)
  let calculate (xs : List Expr) (out bits : Expr) : M (Option (Expr × Expr)) := do
    let inputs ← mkListLit (mkConst ``Nat) (xs.map fun x => mkApp2 (mkConst ``BitVec.toNat) width x)
    let raw := mkApp (mkConst (if n == 64 then ``UInt64.toNat else ``UInt32.toNat))
      (mkApp (mkConst (if n == 64 then ``Float.toBits else ``Float32.toBits)) out)
    complete (mkApp3 (mkConst ``Val.bits) tag width bits)
      (mkAppN (mkConst ``fp_result) #[heap, tag, cfg, width, inputs, raw])
  if opName == ``Builtin.sqrt_llvm && vs.length == 1 then
    return ← calculate [x] (mkApp (mkConst (if n == 64 then ``Float.sqrt else ``Float32.sqrt)) (mkApp read x))
      (mkApp2 (mkConst (if n == 64 then ``sqrt64 else ``sqrt32)) cfg x)
  if opName == ``Builtin.fma_float then
    let [_, b, c] := vs | return none
    let (``Val.bits, #[_, _, y]) := b.getAppFnArgs | return none
    let (``Val.bits, #[_, _, z]) := c.getAppFnArgs | return none
    let v := mkApp3 (mkConst ``Val.bits) tag width (mkApp5 (mkConst ``fmaPayload) cfg width x y z)
    return ← complete v (mkAppN (mkConst ``fp_fma) #[heap, tag, cfg, width, x, y, z])
  let [_, b] := vs | return none
  let (``Val.bits, #[_, _, y]) := b.getAppFnArgs | return none
  if opName == ``Builtin.copysign_float then
    let x' := match ← getBitVecValue? x with
      | some ⟨_, v⟩ => if isNaNBits n v.toNat then
          mkApp (mkConst (if n == 64 then ``UInt64.toBitVec else ``UInt32.toBitVec))
            (mkApp (mkConst (if n == 64 then ``Float.toBits else ``Float32.toBits))
              (mkConst (if n == 64 then ``Float.nan else ``Float32.nan)))
        else x
      | none => x
    let y' := match ← getBitVecValue? y with
      | some ⟨_, v⟩ => if !isNaNBits n v.toNat then
          mkApp (mkConst (if n == 64 then ``UInt64.toBitVec else ``UInt32.toBitVec))
            (mkApp (mkConst (if n == 64 then ``Float.toBits else ``Float32.toBits)) (mkApp read y))
        else y
      | none => y
    let bits := mkApp3 (mkConst ``copySignBits) width x' y'
    let v := mkApp3 (mkConst ``Val.bits) tag width bits
    let r := mkApp2 (mkConst ``Result.ok) (mkConst ``BuiltinAction) (mkApp2 (mkConst ``BuiltinAction.value) v heap)
    let r0 := mkApp2 (mkConst ``Result.ok) (mkConst ``BuiltinAction)
      (mkApp2 (mkConst ``BuiltinAction.value) (mkApp3 (mkConst ``Val.bits) tag width (mkApp3 (mkConst ``copySignBits) width x y)) heap)
    if x' == x && y' == y then return ← complete v (← mkEqRefl r)
    if (Kernel.isDefEq (← evaluationEnv) (← getLCtx) r0 r) matches .ok true then return ← complete v (← mkEqRefl r)
    return ← complete (mkApp3 (mkConst ``Val.bits) tag width (mkApp3 (mkConst ``copySignBits) width x y)) (← mkEqRefl r0)
  if let some k := arithmetic then
    let op := mkConst k
    let out ← mkAppM ``FPOp.eval #[op, mkApp read x, mkApp read y]
    return ← calculate [x,y] out (mkApp4 (mkConst (if n == 64 then ``binary64 else ``binary32)) cfg op x y)
  if opName == ``Builtin.min_float || opName == ``Builtin.max_float then
    let largest := toExpr (opName == ``Builtin.max_float)
    let out := mkApp3 (mkConst (if n == 64 then ``select64 else ``select32)) largest (mkApp read x) (mkApp read y)
    return ← calculate [x,y] out (mkApp4 (mkConst (if n == 64 then ``extreme64 else ``extreme32)) cfg largest x y)
  if let some k := comparison then
    let h := mkApp4 (mkConst (if n == 64 then ``compare64 else ``compare32)) cfg (mkConst k) x y
    let inputs ← mkListLit (mkConst ``Nat) ([x,y].map fun b => mkApp2 (mkConst ``BitVec.toNat) width b)
    let nan := mkApp3 (mkConst ``propagatedNaN) cfg width inputs
    let u := toExpr (k == ``FPCmp.ne)
    let a := mkApp read x
    let b := mkApp read y
    let out ← if k == ``FPCmp.lt || k == ``FPCmp.le then do
        mkDecide (← mkAppM (if k == ``FPCmp.lt then ``LT.lt else ``LE.le) #[a, b])
      else do
        let eq ← mkAppM ``BEq.beq #[a, b]
        pure (if k == ``FPCmp.eq then eq else mkApp (mkConst ``Bool.not) eq)
    let boolTag ← kw (mkApp2 (mkConst ``JType.dt) (mkApp (mkConst ``WellKnown.bool) (mkApp (mkConst ``World.wk) w))
      (mkApp (mkConst ``List.nil [0]) (mkConst ``TParam)))
    let v := mkApp3 (mkConst ``Val.bits) boolTag (mkNatLit 8) (storedBool out)
    if n == 32 then
      return ← complete v (mkAppN (mkConst ``compare_step32) #[w, heap, cfg, st[9]!, tag, mkConst k, x, y, ← mkEqRefl (mkConst ``Bool.true)])
    return ← complete v (mkAppN (mkConst ``fp_compare) #[w, heap, nan, u, out, h])
  return none

/-- One `muladd`: the interpreter rounds once or twice by the choice for this one. -/
def muladdStep? (s args : Expr) : M (Option (Expr × Expr)) := do
  let some (_, vs) := args.listLit? | return none
  let [x, y, z] ← vs.mapM (fun v => return v.getAppFnArgs) | return none
  let ((``Val.bits, #[tag, width, a]), (``Val.bits, #[_, _, b]), (``Val.bits, #[_, _, c])) := (x, y, z) | return none
  let some n ← getNatValue? width | return none
  unless n == 32 || n == 64 do return none
  let st := s.getAppArgs
  let config := if st[1]!.isAppOf ``localConfig then st[1]!.appArg! else st[1]!
  let (``withChoices, #[_, _, _, fused, _, _, _]) := config.getAppFnArgs | throwError "no choice for a `muladd`"
  let (calls, nans) := choices s
  let next := mkApp2 (mkConst ``ChoiceCount.mk) (nextNumber calls) (nextNumber nans)
  let v := mkApp3 (mkConst ``Val.bits) tag width
    (mkAppN (mkConst (if n == 64 then ``muladd64 else ``muladd32)) #[mkApp2 (mkConst ``Config.numbered) st[1]! nans, mkApp fused calls, a, b, c])
  let t := mkAppN (mkConst ``State.mk) ((st.set! 6 (mkApp (mkConst ``Control.returning) v)).set! 7 next)
  let live := mkApp2 (mkConst ``Option.some [0]) (← mkArrow (mkConst ``Nat) (← mkArrow (← mkListPair) (mkConst ``Bool)))
    (.lam `n (mkConst ``Nat) (.lam `site (← mkListPair) (mkApp fused (.bvar 1)) .default) .default)
  let hc ← mkEqRefl live
  return some (t, mkAppN (mkConst (if n == 64 then ``step_muladd64 else ``step_muladd32))
    #[st[0]!, st[1]!, fused, st[2]!, st[3]!, st[4]!, st[5]!, calls, nans, st[8]!, st[9]!, tag, a, b, c, hc,
      rflE (mkConst ``Bool) (mkConst ``true)])
where mkListPair : MetaM Expr := return mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkConst ``Nat))

/-! ## Vectors of any length

The memory of a vector can have an unknown length, `count n`, and unknown elements, `Coding.fill`. The theorems of
`VectorMemory.lean` say what an operation on it does. What they ask about an index follows from the path, or splits it. -/

def natToInt (n : Expr) : Expr := mkApp3 (mkConst ``Nat.cast [0]) (mkConst ``Int) (mkConst ``instNatCastInt) n

def toIntE (b : Expr) : Expr := mkApp2 (mkConst ``BitVec.toInt) (mkNatLit 64) b

/-- `a + b`, without a zero. -/
def addNat (a b : Expr) : Expr := if a == mkNatLit 0 then b else if b == mkNatLit 0 then a else mkNatAdd a b

def conjunction (ps : Array Expr) : Expr := match ps.back? with
  | none => mkConst ``True
  | some p => ps.pop.foldr mkAnd p

/-- A proof of `conjunction` from proofs of its parts. -/
def conjoined (hs : Array (Expr × Expr)) : Expr := match hs.back? with
  | none => mkConst ``True.intro
  | some h => (hs.pop.foldr (init := h) fun (p, h) (q, h') => (mkAnd p q, mkApp4 (mkConst ``And.intro) p q h h')).2

def prodTy : List Expr → Expr
  | [] => mkConst ``Unit
  | [a] => a
  | a :: as => mkApp2 (mkConst ``Prod [0,0]) a (prodTy as)

def tupleE : List (Expr × Expr) → Expr
  | [] => mkConst ``Unit.unit
  | [(_, x)] => x
  | (t, x) :: xs => mkAppN (mkConst ``Prod.mk [0,0]) #[t, prodTy (xs.map (·.1)), x, tupleE xs]

def projections : List Expr → Expr → List Expr
  | [], _ => []
  | [_], x => [x]
  | t :: ts, x => mkApp3 (mkConst ``Prod.fst [0,0]) t (prodTy ts) x ::
      projections ts (mkApp3 (mkConst ``Prod.snd [0,0]) t (prodTy ts) x)

/-- Is the Julia type `tag` the type `field` of the session? -/
def isJuliaType (w tag : Expr) (field : Name) : MetaM Bool := do
  let (``JType.dt, #[k, _]) := tag.getAppFnArgs | return false
  return (Kernel.isDefEq (← evaluationEnv) (← getLCtx) k (mkApp (mkConst field) (mkApp (mkConst ``World.wk) w))) matches .ok true

/-- A `Val` for each of the parts `ps` of `x`, which is a tuple if there are several. -/
def Part.values (ps : List Part) (x : Expr) : List Expr :=
  (ps.zip (projections (ps.map (·.type)) x)).map fun (p, x) => p.val.beta #[x]

/-- A value of the Julia type `tag` with the layout `layout`, as an element of a vector or a part of one. `size` is the size
of an element. `none` if it is not supported. -/
partial def partOf? (w tag layout : Expr) (size : Option Expr) (leanType : Expr → MetaM (Option Expr))
    (inner? : Option (Expr × (Expr → MetaM (Option Expr))) := none) : MetaM (Option Part) := do
  match layout.getAppFnArgs with
  | (``Layout.union, #[n, ts, ls]) =>
    -- A field has its selector inside the struct, not in the memory's selector bank.
    if size.isNone then return none
    let some (_, [a, b]) := ts.listLit? | return none
    let some (_, [al, bl]) := ls.listLit? | return none
    let leaf (tag layout : Expr) (j : Nat) : MetaM (Option Part) := do
      let some p ← partOf? w tag layout none leanType | return none
      let stores := if p.stores.isAppOf ``boolCoding_stores then
          mkAppN (mkConst ``Coding.Stores.toStoresAt) #[p.type, p.coding, w, layout, p.val, p.stores] else p.stores
      let result := mkApp (mkConst ``Result) (mkConst ``JType)
      let typed := Expr.lam `heap (mkConst ``Heap) (.lam `x p.type
        (rflE result (mkApp2 (mkConst ``Result.ok) (mkConst ``JType) tag)) .default) .default
      let empty ← if n.nat? == some 0 then do
        let empty := mkApp2 (mkConst ``Val.struct_) tag (mkList (mkConst ``Val) [])
        pure (Expr.lam `x p.type (.lam `h (mkNatEq n (mkNatLit 0)) (rflE (mkConst ``Val) empty) .default) .default)
      else do
        let h ← mkDecideProof (mkNatLT (mkNatLit 0) n)
        pure (Expr.lam `x p.type (mkApp4 (mkConst ``Packing.nonempty) n h (p.val.beta #[.bvar 0]) tag) .default)
      let proof ← applyTo ``Packing.leaf_stores [(`w, w), (`A, p.type), (`n, n), (`ts, ts), (`ls, ls), (`t, tag),
        (`l, layout), (`C, p.coding), (`j, mkNatLit j), (`val, p.val), (`S, stores), (`typed, typed), (`empty, empty)]
      let coding := mkAppN (mkConst ``Packing.leaf) #[p.type, p.coding, n, mkNatLit j, tag, layout]
      return some { p with coding, stores := proof }
    let some l ← leaf a al 0 | return none
    let some r ← leaf b bl 1 | return none
    let (l, r) ← if ← isJuliaType w b ``WellKnown.nothing then pure (r, l) else pure (l, r)
    let type := mkApp2 (mkConst ``Sum [0,0]) l.type r.type
    let val := Expr.lam `x type (mkApp5 (mkConst ``choiceVal) l.type r.type l.val r.val (.bvar 0)) .default
    let coding := mkApp4 (mkConst ``Packing.choice) l.type r.type l.coding r.coding
    let stores ← applyTo ``Packing.choice_stores [(`w, w), (`ts, ts), (`ls, ls), (`A, l.type), (`B, r.type), (`L, l.coding),
      (`R, r.coding), (`f, l.val), (`g, r.val), (`left, l.stores), (`right, r.stores)]
    return some { type, val, coding, stores, alternatives := some (l, r) }
  | (``Layout.bits, #[t, n]) =>
    if ← isJuliaType w t ``WellKnown.bool then
      let type := mkConst ``Bool
      let val := .lam `x type (mkApp3 (mkConst ``Val.bits) t n (storedBool (.bvar 0))) .default
      return some { type, coding := mkConst ``boolCoding, val, stores := ← applyTo ``boolCoding_stores [(`w, w), (`t, t)] }
    let type := mkApp (mkConst ``BitVec) n
    let val := .lam `x type (mkApp3 (mkConst ``Val.bits) t n (.bvar 0)) .default
    let some bits := n.nat? | return none
    let k := size.getD (mkNatLit ((bits + 7) / 8))
    let coding := mkApp2 (mkConst ``bitsCoding) n k
    let stores ← applyTo (if size.isSome then ``bitsCoding_stores else ``bitsCoding_storesAt) [(`w, w), (`t, t), (`n, n), (`k, k)]
    if let some α ← leanType t then
      if let some inst ← synthInstance? (mkApp (mkConst ``JuliaEnum) α) then
        let f := mkApp2 (mkConst ``enumBits) α inst
        let proof := if size.isSome then ``Coding.Stores.comap else ``Coding.StoresAt.comap
        return some { type := α, coding := mkApp4 (mkConst ``Coding.comap) type α coding f
                      val := .lam `x α (val.beta #[mkApp f (.bvar 0)]) .default
                      stores := mkAppN (mkConst proof) #[type, α, coding, w, layout, val, stores, f] }
    return some { type, coding, val, stores }
  | (``Layout.ref, _) =>
    let boxed (type : Expr) (val : Expr) : MetaM (Option Part) := do
      let plain := .lam `x type (rflE (mkConst ``Bool) (mkConst ``Bool.false)) .default
      let stores := mkAppN (mkConst ``refCoding_stores) #[type, val, w, plain]
      return some { type, coding := mkApp2 (mkConst ``refCoding) type val, val, stores }
    if let (``JType.union, #[members]) := tag.getAppFnArgs then
      let some (_, [a, b]) := members.listLit? | return none
      let (a, b) ← if ← isJuliaType w b ``WellKnown.nothing then pure (b, a) else pure (a, b)
      let some l ← partOf? w a layout none leanType | return none
      let some r ← partOf? w b layout none leanType | return none
      let type := mkApp2 (mkConst ``Sum [0,0]) l.type r.type
      let val := Expr.lam `x type (mkApp5 (mkConst ``choiceVal) l.type r.type l.val r.val (.bvar 0)) .default
      let plain := mkAppN (mkConst ``choice_plain) #[l.type, r.type, l.val, r.val, l.stores.appArg!, r.stores.appArg!]
      let stores := mkAppN (mkConst ``refCoding_stores) #[type, val, w, plain]
      return some { type, val, coding := mkApp2 (mkConst ``refCoding) type val, stores, alternatives := some (l, r) }
    if ← isJuliaType w tag ``WellKnown.nothing then
      let some u ← boxed (mkConst ``Unit) (.lam `x (mkConst ``Unit) (mkApp (mkConst ``nothingVal) w) .default) | return none
      return some { u with fields := some [] }
    let text := mkConst ``SomeString
    if ← isJuliaType w tag ``WellKnown.string then return ← boxed text (.lam `x text (mkApp (mkConst ``Val.str) (.proj ``SomeString 0 (.bvar 0))) .default)
    let symbol := mkApp (mkConst ``SomeSymbol) w
    if ← isJuliaType w tag ``WellKnown.symbol then return ← boxed symbol (.lam `x symbol (mkApp (mkConst ``Val.sym) (.proj ``SomeSymbol 0 (.bvar 0))) .default)
    let some (address, rawType) := inner? | return none
    let some type ← rawType tag | return none
    let place := if type.isAppOf ``RawArray then ``RawArray.at_ else ``RawObject.at_
    return ← boxed type (.lam `x type (mkApp (mkConst ``Val.obj) (mkApp address (mkApp2 (mkConst place) type.appArg! (.bvar 0)))) .default)
  | (``Layout.struct_, #[t, offsets, fields]) =>
    let some (_, offs) := offsets.listLit? | return none
    let some (_, layouts) := fields.listLit? | return none
    let types ← normalForm w (mkApp (mkConst ``Result) (mkApp (mkConst ``List [0]) (mkConst ``JType))) (mkApp2 (mkConst ``fieldTypes) w t)
    let some (_, types) := types.appArg!.listLit? | return none
    unless types.length == layouts.length && offs.length == layouts.length do return none
    let mut parts := []
    for (t, l) in types.zip layouts do
      let some p ← partOf? w t l none leanType inner? | return none
      parts := p :: parts
    parts := parts.reverse
    let val := mkConst ``Val
    let values (ps : List Part) : Expr :=
      .lam `x (prodTy (ps.map (·.type))) (mkList val (Part.values ps (.bvar 0))) .default
    let atPart (p : Part) (l : Expr) : Expr := if p.stores.isAppOf ``boolCoding_stores || p.stores.isAppOf ``refCoding_stores
      then mkAppN (mkConst ``Coding.Stores.toStoresAt) #[p.type, p.coding, w, l, p.val, p.stores] else p.stores
    -- From the last field to the first: the coding of the fields, and a proof that it stores them.
    let rec go : List (Expr × Expr × Part) → MetaM (Expr × Expr)
      | [] => return (mkConst ``noFields, mkApp (mkConst ``noFields_store) w)
      | [(off, l, p)] => return (mkApp3 (mkConst ``lastField) p.type off p.coding,
          ← applyTo ``lastField_store [(`E, p.type), (`C, p.coding), (`w, w), (`l, l), (`val, p.val), (`off, off), (`S, atPart p l)])
      | (off, l, p) :: rest => do
        let (F, T) ← go rest
        let ps := rest.map (·.2.2)
        let type := prodTy (ps.map (·.type))
        return (mkAppN (mkConst ``nextField) #[p.type, type, off, p.coding, F],
          ← applyTo ``nextField_store [(`E₁, p.type), (`E₂, type), (`C, p.coding), (`F, F), (`w, w), (`l, l), (`val, p.val), (`off, off),
            (`offsets, mkList (mkConst ``Nat) (rest.map (·.1))), (`fields, mkList (mkConst ``Layout) (rest.map (·.2.1))), (`vals, values ps),
            (`S, atPart p l), (`T, T)])
    let (F, S) ← go (offs.zip (layouts.zip parts))
    let type := prodTy (parts.map (·.type))
    let given := [(`E, type), (`F, F), (`w, w), (`offsets, offsets), (`fields, fields), (`vals, values parts), (`t, t), (`size, size.getD (mkNatLit 0)), (`S, S)]
    let stores ← applyTo (if size.isSome then ``structCoding_stores else ``structCoding_storesAt) given
    return some { type, coding := mkApp3 (mkConst ``structCoding) type (size.getD (mkNatLit 0)) F, stores, fields := some parts
                  val := .lam `x type (mkApp2 (mkConst ``Val.struct_) t (mkList val (Part.values parts (.bvar 0)))) .default }
  | _ => return none
where
  mkList (α : Expr) (xs : List Expr) : Expr :=
    xs.foldr (fun x rest => mkApp3 (mkConst ``List.cons [0]) α x rest) (mkApp (mkConst ``List.nil [0]) α)

/-- The elements of a memory of elements of the Julia type `tag` with this layout in the session `w`. `leanType?` is their Lean
type, which `type` remembers unless it is a number or a Boolean. -/
partial def elementsOf? (w size layout tag : Expr) (leanType? : Option Expr) (leanType : Expr → MetaM (Option Expr))
    (inner? : Option (Expr × (Expr → MetaM (Option Expr))) := none) : MetaM (Option Elements) := do
  let some part ← partOf? w tag layout size leanType inner? | return none
  let simple (α : Expr) := [``Bool, ``Float, ``Float32, ``Int8, ``Int16, ``Int32, ``Int64, ``UInt8, ``UInt16, ``UInt32, ``UInt64].any α.isConstOf
  let type := match leanType? with
    | some α => if simple α then part.type else mkApp2 (mkConst ``As) α part.type
    | none => part.type
  let val := match part.val with | .lam x _ b i => .lam x type b i | v => v
  let some inhabited ← inhabited? part.type | return none
  return some { type, coding := part.coding, layout, val, stores := part.stores, part, inhabited }
where
  inhabited? (type : Expr) : MetaM (Option Expr) := do
    match type.getAppFnArgs with
    | (``Prod, #[a, b]) =>
      let some x ← inhabited? a | return none
      let some y ← inhabited? b | return none
      return some (mkApp4 (mkConst ``instInhabitedProd [0,0]) a b x y)
    | (``RawObject, #[a]) => return (← inhabited? a).map (mkApp2 (mkConst ``instInhabitedRawObject) a)
    | (``SomeSymbol, #[w]) =>
      let symbols := mkApp (mkConst ``World.symbols) w
      let test ← withLocalDeclD `s (mkConst ``String) fun s => do mkLambdaFVars #[s] (← mkAppM ``BEq.beq #[s, mkStrLit ""])
      let h ← match (← kw (mkApp3 (mkConst ``IdMap.findKey?) (mkConst ``String) test symbols)).getAppFnArgs with
        | (``Option.some, #[_, id]) => do
          let some id := (← kw id).rawNatLit? | return none
          let found ← mkEq (← mkAppM ``GetElem?.getElem? #[symbols, mkNatLit id]) (← mkAppM ``Option.some #[mkStrLit ""])
          let known ← mkAuxLemma [] found (← mkEqRefl found.appArg!)
          pure (mkApp3 (mkConst ``EmptySymbol.of_known) w (mkNatLit id) (mkConst known))
        | _ => do
          let absent := mkApp4 (mkConst ``IdMap.noneBut) (mkConst ``String) test symbols (← mkNone (mkConst ``Nat))
          pure (mkApp2 (mkConst ``EmptySymbol.of_absent) w (mkConst (← mkAuxLemma [] (← mkEq absent (mkConst ``Bool.true)) (← mkEqRefl (mkConst ``Bool.true)))))
      return some (mkApp2 (mkConst ``SomeSymbol.inhabited) w h)
    | _ => synthInstance? (mkApp (mkConst ``Inhabited [1]) type)

/-- The bytes in the list `e`, if they are all known. -/
def bytesOf? (e : Expr) : MetaM (Option ByteArray) := do
  let some (_, bytes) := e.listLit? | return none
  let bytes ← bytes.mapM fun b => return (← kw (mkApp (mkConst ``UInt8.toNat) b)).rawNatLit?
  return (bytes.mapM id).map fun bytes => ⟨(bytes.map (·.toUInt8)).toArray⟩

/-- The string with the bytes `b`. -/
def textOf? (b : Expr) : MetaM (Option Expr) := do
  if let .proj ``SomeString 0 s := b then return some s
  let some text := (← bytesOf? b).bind String.fromUTF8? | return none
  return some (mkApp3 (mkConst ``SomeString.mk) b (mkStrLit text) (← mkEqRefl b))

/-- The symbol with the number `id` in the session `w`. -/
def symbolOf? (w id : Expr) : MetaM (Option Expr) := do
  if let .proj ``SomeSymbol 0 s := id then return some s
  let some name ← evalString? (← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``World.symbols) w, id]) | return none
  let known ← mkEqRefl (← mkAppM ``Option.some #[mkStrLit name])
  return some (mkApp4 (mkConst ``SomeSymbol.mk) w id (mkStrLit name) (mkApp4 (mkConst ``Import.isSymbol_of) w id (mkStrLit name) known))

/-- The payload that holds `x`. -/
def Held.put (held : Held) (x : Expr) : Expr := match held with
  | .number => x
  | .bool => storedBool x
  | .text => .proj ``SomeString 0 x
  | .symbol => .proj ``SomeSymbol 0 x

/-- The value that the payload `p` holds. -/
def Held.get? (w : Expr) (held : Held) (p : Expr) : MetaM (Option Expr) := match held with
  | .number => return some p
  | .bool => return loadedBool? p
  | .text => textOf? p
  | .symbol => symbolOf? w p

/-- A known enum discriminant, either a symbolic instance or the bits of a constructor. -/
def enumValue? (bits b : Expr) : MetaM (Option Expr) := do
  if b.isApp && b.appFn! == bits then return some b.appArg!
  unless closed b do return none
  let .inductInfo info ← getConstInfo (bits.getArg! 0).constName! | return none
  for ctor in info.ctors do
    let x := mkConst ctor
    if ← isDefEq (mkApp bits x) b then return some x
  return none

/-- The `x` with `val x = v`. -/
partial def Part.ofVal? (w : Expr) (p : Part) (v : Expr) : MetaM (Option Expr) := do
  if let some (a, b) := p.alternatives then
    for (q, ctor) in [(a, ``Sum.inl), (b, ``Sum.inr)] do
      if let some y ← q.ofVal? w v then
        if ← isDefEq (q.val.beta #[y]) v then return some (mkApp3 (mkConst ctor [0,0]) a.type b.type y)
    return none
  match v.getAppFnArgs with
  | (``Val.bits, #[_, _, b]) =>
    if p.type.isConstOf ``Bool then return loadedBool? b
    if p.coding.isAppOf ``Coding.comap then return ← enumValue? p.coding.appArg! b
    return some b
  | (``Val.str, #[b]) => textOf? b
  | (``Val.sym, #[id]) => symbolOf? w id
  | (``Val.struct_, #[_, vs]) =>
    let some fields := p.fields | return none
    let some (_, vs) := vs.listLit? | return none
    let mut xs := []
    for (p, v) in fields.zip vs do
      let some x ← p.ofVal? w v | return none
      xs := x :: xs
    xs := xs.reverse
    let types := fields.map (·.type)
    -- All fields of one element are that element.
    if let some whole := xs.head?.bind fun x => if x.isAppOfArity ``Prod.fst 3 then some x.appArg! else none then
      if projections types whole == xs then return some whole
    return some (tupleE (types.zip xs))
  | _ => return none

def Elements.ofVal? (w : Expr) (e : Elements) (v : Expr) : MetaM (Option Expr) := e.part.ofVal? w v

/-- The object at the address `a` of a heap in normal form. -/
def objectAt? (heap : Expr) (a : Nat) : Option Expr := do
  let (``Array.mk, #[_, objects]) := heap.getAppFnArgs | none
  let rec go (objects : Expr) : Nat → Option Expr
    | 0 => match objects.getAppFnArgs with | (``List.cons, #[_, o, _]) => some o | _ => none
    | a + 1 => match objects.getAppFnArgs with | (``List.cons, #[_, _, rest]) => go rest a | _ => none
  go objects a

/-- The objects of a heap in normal form, and what follows them if the heap has a tail. -/
def heapList? (heap : Expr) : Option (List Expr × Expr) := do
  let (``Array.mk, #[_, objects]) := heap.getAppFnArgs | none
  let rec go (objects : Expr) (known : List Expr) : Nat → Option (List Expr × Expr)
    | 0 => none
    | n + 1 => match objects.getAppFnArgs with
      | (``List.cons, #[_, o, rest]) => go rest (o :: known) n
      | _ => some (known.reverse, objects)
  go objects [] 10000000

def knownObjects? (heap : Expr) : Option (List Expr) := (heapList? heap).map (·.1)

/-- A memory object in a heap in normal form. -/
structure MemoryAt where
  a : Expr
  o : Expr
  md : Expr
  size : Expr
  layout : Expr
  /-- The Julia type of the elements. -/
  tag : Expr

def MemoryAt.length (m : MemoryAt) : Expr := m.md.getArg! 2
def MemoryAt.cells (m : MemoryAt) : Expr := m.md.getArg! 3

/-- The size and the layout of the elements in a memory. -/
def storedAs? (storage : Expr) : Option (Expr × Expr) :=
  match storage.getAppFnArgs with
  | (``ElementStorage.inline, #[size, layout]) => some (size, layout)
  | (``ElementStorage.union, #[n, ts, ls]) =>
    n.nat?.map fun k => (mkNatLit (k+1), mkApp3 (mkConst ``Layout.union) n ts ls)
  | (``ElementStorage.boxed, _) => some (mkNatLit 8, mkConst ``Layout.ref)
  | _ => none

/-- `Stored storage size layout` -/
def storedProof (storage size layout : Expr) : Expr :=
  let eq (α a : Expr) := rflE α a
  let st := mkConst ``ElementStorage
  let inline := eqE st storage (mkApp2 (mkConst ``ElementStorage.inline) size layout)
  let rest := mkAnd (eqE (mkConst ``Nat) size (mkNatLit 8)) (eqE (mkConst ``Layout) layout (mkConst ``Layout.ref))
  let boxed := mkAnd (eqE st storage (mkConst ``ElementStorage.boxed)) rest
  asProof (mkApp3 (mkConst ``Stored) storage size layout) <|
    if storage.isConstOf ``ElementStorage.boxed then
      mkApp3 (mkConst ``Or.inr) inline boxed (mkApp4 (mkConst ``And.intro) boxed.appFn!.appArg! rest (eq st storage)
        (mkApp4 (mkConst ``And.intro) rest.appFn!.appArg! rest.appArg! (eq (mkConst ``Nat) size) (eq (mkConst ``Layout) layout)))
    else mkApp3 (mkConst ``Or.inl) inline boxed (eq st storage)

/-- The memory at the address `a`. -/
def memoryAt? (heap a : Expr) : Option MemoryAt := do
  let o ← objectAt? heap (← a.nat? <|> a.rawNatLit?)
  let (``HeapObject.mk, #[type, _, memory, _]) := o.getAppFnArgs | none
  let (``Option.some, #[_, md]) := memory.getAppFnArgs | none
  let (``MemoryData.mk, #[storage, _, _, _, _, _]) := md.getAppFnArgs | none
  let (size, layout) ← storedAs? storage
  let (``JType.dt, #[_, parameters]) := type.getAppFnArgs | none
  let (_, ps) ← parameters.listLit?
  let tag ← match ps with
    | _ :: tag :: _ => if tag.isAppOfArity ``TParam.ty 1 then some tag.appArg! else none
    | [] => if layout.isAppOfArity ``Layout.bits 2 then some (layout.getArg! 0) else none
    | _ => none
  return { a, o, md, size, layout, tag }

/-- Allocation and access use the same description of the elements. In the memory `cells`, they can refer to objects of an argument. -/
private def cachedElements? (w size layout tag : Expr) (cells? : Option Expr := none) : M (Option Elements) := do
  let cfg ← read
  let inner? := do
    let cells ← cells?
    (cfg.views.find? fun v => cells.containsFVar v.address.fvarId!).map fun v => (v.address, cfg.rawType)
  let key := mkApp5 (mkConst `elements) w size layout tag ((inner?.map (·.1)).getD (mkConst `none))
  if let some e := (← get).elements[key]? then return e
  let leanType := cfg.leanType
  let e ← elementsOf? w size layout tag (← leanType tag) leanType inner?
  modify fun s => { s with elements := s.elements.insert key e }
  return e

def MemoryAt.elements? (w : Expr) (m : MemoryAt) : M (Option Elements) :=
  cachedElements? w m.size m.layout m.tag m.cells

def MemoryAt.indexed (m : MemoryAt) : Bool := (m.md.getArg! 0).isAppOf ``ElementStorage.union

def MemoryAt.width (m : MemoryAt) : Expr := if m.indexed then m.layout.getArg! 0 else m.size

def fillParts? (cells : Expr) : Option (Expr × Expr × Expr × Expr × Expr) :=
  match cells.getAppFnArgs with
  | (``Coding.fill, #[E, C, c, off, xs]) | (``Packing.fill, #[E, C, _, c, off, xs]) => some (E, C, c, off, xs)
  | _ => none

/-- `memoryAt?` if the length or the elements are not known. Elements without bytes are left out:
the interpreter's own evaluation reads and writes them. -/
def unknownMemory? (heap a : Expr) : Option MemoryAt :=
  (memoryAt? heap a).filter fun m => m.size.nat? != some 0 && (m.length.isAppOf ``count || (fillParts? m.cells).isSome)

/-- `Sized heap a size o md` -/
def MemoryAt.sized (m : MemoryAt) (heap : Expr) (known : Known) : M Expr := do
  let some fits ← prove? known (mkNatLE (mkNatMul m.size m.length) (mkNatLit (2 ^ 41))) | pathError "a memory that may be too large"
  applyTo (if m.indexed then ``Indexed.Memory.mk else ``Sized.mk)
    [(`heap, heap), (`a, m.a), (`size, m.width), (`o, m.o), (`md, m.md), (`fits, fits)]

/-- The number of the element of `m` that the pointer `p` points to. -/
def MemoryAt.position? (m : MemoryAt) (p : Expr) : Option Expr := do
  if m.indexed then
    if p.isAppOfArity ``BitVec.ofNat 2 then return p.appArg!
    if p == toExpr (0#64) then return mkNatLit 0
    return ← none
  let (``Offset.mk, #[size, i]) := p.getAppFnArgs | none
  guard (size == m.size)
  return i

/-- Proofs of the parts of the conjunctions `facts`. -/
partial def conjuncts (facts : List Expr) : MetaM (List Expr) := facts.flatMapM fun h => do
  let (``And, #[p, q]) := (← instantiateMVars (← inferType h)).getAppFnArgs | return [h]
  conjuncts [mkApp3 (mkConst ``And.left) p q h, mkApp3 (mkConst ``And.right) p q h]

/-- Elements with this layout have no references. -/
partial def noRefs (layout : Expr) : Bool :=
  match layout.getAppFnArgs with
  | (``Layout.bits, #[_, _]) | (``Layout.union, _) => true
  | (``Layout.struct_, #[_, _, fs]) => fs.listLit?.any fun (_, ls) => ls.all noRefs
  | _ => false

/-- A proof of `Coding.Fixed e`, if the form of `e` shows it. -/
partial def codingFixed? (e : Expr) : Option Expr :=
  match e.getAppFnArgs with
  | (``bitsCoding, #[n, k]) => return mkApp2 (mkConst ``bitsCoding_fixed) n k
  | (``boolCoding, #[]) => return mkConst ``boolCoding_fixed
  | (``noFields, #[]) => return mkConst ``noFields_fixed
  | (``refCoding, #[E, val]) => return mkApp3 (mkConst ``refCoding_fixed) E val (← value? val)
  | (``Coding.comap, #[E, E', C, g]) => return mkApp5 (mkConst ``Coding.Fixed.comap) E E' C (← codingFixed? C) g
  | (``lastField, #[E, off, C]) => return mkApp4 (mkConst ``Coding.Fixed.lastField) E C (← codingFixed? C) off
  | (``nextField, #[E, E', off, C, F]) =>
    return mkAppN (mkConst ``Coding.Fixed.nextField) #[E, E', C, F, ← codingFixed? C, ← codingFixed? F, off]
  | (``structCoding, #[E, size, F]) => return mkApp4 (mkConst ``Coding.Fixed.structCoding) E F (← codingFixed? F) size
  | _ => none
where
  value? (val : Expr) : Option Expr := do
    let .lam x E v _ := val | none
    if let (``choiceVal, #[A, B, l, r, _]) := v.getAppFnArgs then
      return mkApp6 (mkConst ``choice_fixed) A B l r (← value? l) (← value? r)
    guard ([``Val.str, ``Val.sym, ``Val.bits, ``nothingVal].any v.isAppOf)
    return .lam `f (.forallE `a (mkConst ``Nat) (mkConst ``Nat) .default) (.lam x E (rflE (mkConst ``Val) v) .default) .default

/-- The cells that the hypotheses say to be without references to objects, with the proofs. -/
def fixedFacts : MetaM (List (Expr × Expr)) := return (← getLCtx).foldl (init := []) fun fs d =>
  match d.type.getAppFnArgs with | (``Cells.Fixed, #[c]) => (c, d.toExpr) :: fs | _ => fs

/-- A proof of `Cells.Fixed c`. -/
partial def cellsFixed? (facts : List (Expr × Expr)) (c : Expr) : Option Expr :=
  match c.getAppFnArgs with
  | (``copiedCells, args) => return mkAppN (mkConst ``fixed_copiedCells) args
  | (``Cells.clearPadding, #[before, base, size, l]) =>
    return mkApp5 (mkConst ``fixed_clearPadding) before (← cellsFixed? facts before) base size l
  | (``copiedRefCells, #[cfg, a, src, dst, size, i, j, n]) =>
    return mkAppN (mkConst ``fixed_copiedRefCells) #[cfg, a, src, dst, ← cellsFixed? facts (src.getArg! 3),
      ← cellsFixed? facts (dst.getArg! 3), size, i, j, n]
  | (``Coding.fill, #[E, C, c, off, xs]) =>
    return mkAppN (mkConst ``fixed_fill) #[E, C, ← codingFixed? C, c, ← cellsFixed? facts c, off, xs]
  | _ => do
    if let some h := facts.lookup c then return h
    guard (c.isAppOf ``Cells.mk || closed c)
    guard (c.find? fun e => e.isConstOf ``Val.obj || e.isConstOf ``Val.pointer || e.isConstOf ``Allocation.object).isNone
    let h := Expr.lam `f (.forallE `a (mkConst ``Nat) (mkConst ``Nat) .default) (rflE (mkConst ``Cells) c) .default
    return asProof (mkApp (mkConst ``Cells.Fixed) c) h

/-- The claim that the cells `c` have no references to objects, for a memory whose elements can have references. -/
def fixedClaim? (layout coding c : Expr) : Option Expr := do
  guard !(noRefs layout)
  guard (codingFixed? coding).isSome
  return mkApp (mkConst ``Cells.Fixed) c

/-- `Cells.Fit size layout c`, for the elements `e` if they are known. It can be one of `facts`. -/
partial def fitCells (w size layout c : Expr) (e : Elements) (facts : List Expr := []) : MetaM Expr := do
  if c.isAppOf ``copiedCells then return mkAppN (mkApp2 (mkConst ``fit_copiedCells) size layout) c.getAppArgs
  let p := mkApp3 (mkConst ``Cells.Fit) size layout c
  let given := do ((← standing) ++ (← conjuncts facts)).findM? fun h => return (← inferType h) == p
  if let (``copiedRefCells, #[cfg, a, src, dst, _, i, j, n]) := c.getAppFnArgs then
    if let some h ← given then return h
    return ← applyTo ``fit_copiedRefCells [(`size, size), (`i, i), (`j, j), (`n, n), (`l, layout),
      (`cfg, cfg), (`a, a), (`src, src), (`dst, dst), (`h, ← fitCells w size layout (src.getArg! 3) e facts),
      (`hd, ← fitCells w size layout (dst.getArg! 3) e facts)]
  if let (``Cells.clearPadding, #[before, base, _, _]) := c.getAppFnArgs then
    return mkApp5 (mkConst ``Coding.fit_clearPadding) size layout before (← fitCells w size layout before e facts) base
  if let (``Packing.fill, #[E, C, len, c, off, xs]) := c.getAppFnArgs then
    return ← applyTo ``Packing.fit_fill [(`E, E), (`size, size), (`l, layout), (`c, c), (`C, C), (`len, len),
      (`off, off), (`xs, xs), (`h, ← fitCells w size layout c e facts)]
  if let (``Coding.fill, #[E, C, c, off, xs]) := c.getAppFnArgs then
    return ← applyTo ``Coding.fit_fill [(`E, E), (`C, C), (`w, w), (`l, layout), (`val, e.val), (`c, c), (`S, e.stores), (`h, ← fitCells w size layout c e facts),
      (`off, off), (`xs, xs)]
  if let (``Cells.move, #[f, before]) := c.getAppFnArgs then
    return mkApp5 (mkConst ``Cells.Fit.move) f size layout before (← fitCells w size layout before e facts)
  if let some h ← given then return h
  if let (``writeLE, #[_, n, _, _]) := c.getAppFnArgs then
    if let (``Layout.bits, #[tag, _]) := layout.getAppFnArgs then
      let h := mkApp2 (mkConst ``fit_terminator) n tag
      if ← isDefEq (← inferType h) p then return h
  if c.hasFVar then throwError "a memory with unknown bytes:{indentExpr c}"
  return asProof p (mkApp2 (mkConst ``fit_empty) size layout)

namespace Inner

/-- Does `p` say that `home` holds an object of an element? -/
def isGood (p : Expr) : Bool := p.isAppOf ``RawObject.Good || p.isAppOf ``RawArray.Good

/-- The proof that `home` holds the objects of the element, or of the part of one, `x`. -/
partial def goodOf (known : Known) (x : Expr) : M Expr := do
  -- Loops, calls and joined branches hand this on.
  if let some h ← (← standing).findM? fun h => return isGood (← inferType h) && (← inferType h).appArg! == x then return h
  match x.getAppFnArgs with
  | (``elem, #[E, inst, xs, i]) => do
    let (good, fact) ← match xs.getAppFnArgs with
      | (``RawArray.elems, #[_, r]) => do
        let h ← goodOf known r
        pure (((← inferType h).headBeta).getArg! 8, ← mkAppM ``RawArray.Good.elems #[h])
      | _ => match (← read).innerFacts.find? (·.1 == xs) with
        | some (_, good, fact) => pure (good, fact)
        | none => pathError "an element whose objects are not known"
    let some hi ← prove? known (mkNatLT i (mkApp2 (mkConst ``Array.size [0]) E xs)) | pathError "an index that is not certain"
    return typed (good.beta #[x]) (mkAppN (mkConst ``good_elem) #[E, inst, good, xs, fact, i, hi])
  | (``RawObject.fields, #[_, r]) => do
    let h ← goodOf known r
    return typed ((((← inferType h).headBeta).getArg! 3).beta #[x]) (← mkAppM ``RawObject.Good.fields #[h])
  | (``Prod.fst, #[_, _, p]) => part p ``And.left 0
  | (``Prod.snd, #[_, _, p]) => part p ``And.right 1
  | _ => pathError "an object of an element that cannot be followed"
where
  typed (p h : Expr) : Expr := asProof p h
  part (p : Expr) (side : Name) (i : Nat) : M Expr := do
    let h ← goodOf known p
    let (``And, qs) := ((← inferType h).headBeta).getAppFnArgs | pathError "a part of an element that cannot be followed"
    return typed (qs[i]!.headBeta) (mkApp3 (mkConst side) qs[0]! qs[1]! h)

end Inner

/-- A proof of the invariant `p`: where references can be in the bytes around the elements of a vector, or a claim about numbers. -/
partial def proveInvariant? (known : Known) (p : Expr) : M (Option Expr) := do
  if let (``OnlyIf, #[byte, v, c]) := p.getAppFnArgs then
    if let some h ← prove? known c then return some (mkApp4 (mkConst ``OnlyIf.always) byte v c h)
    if let some (q, d) := storedCondition? byte then
      let sign := v.isConstOf ``Bool.true
      return ← withVariable (mkConst `h) `h (if sign then q else neg q) fun h => do
        let (q', h') := decided q sign h
        let some hc ← prove? (← Known.assume ((q', sign, h') :: known) q sign h) c | return none
        return some (mkAppN (mkConst (if sign then ``OnlyIf.intro_true else ``OnlyIf.intro_false)) #[q, c, d, ← mkLambdaFVars #[h] hc])
    unless closed byte && byte != J2L.Import.byte (if v.isConstOf ``Bool.true then 1 else 0) do return none
    let test := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (← mkDecide (mkApp3 (mkConst ``Eq [1]) (← inferType byte) byte (J2L.Import.byte 1))) v
    return some (mkApp4 (mkConst ``OnlyIf.never) byte v c (← mkDecideProof (neg test)))

  if Inner.isGood p then
    let h ← try Inner.goodOf known p.appArg! catch e => if fatal e then throw e else return none
    return if ← isDefEq (← inferType h) p then some h else none
  if let (``Cells.Fixed, #[c]) := p.getAppFnArgs then return cellsFixed? (← fixedFacts) c
  let (``Cells.Fit, #[size, layout, c]) := p.getAppFnArgs | prove? known p
  if c.isAppOf ``copiedCells then return some (mkAppN (mkApp2 (mkConst ``fit_copiedCells) size layout) c.getAppArgs)
  if let (``Cells.clearPadding, #[before, base, _, _]) := c.getAppFnArgs then
    let some h ← proveInvariant? known (mkApp p.appFn! before) | return none
    return some (mkApp5 (mkConst ``Coding.fit_clearPadding) size layout before h base)
  if let (``writeLE, #[_, n, _, _]) := c.getAppFnArgs then
    if let (``Layout.bits, #[tag, _]) := layout.getAppFnArgs then
      let h := mkApp2 (mkConst ``fit_terminator) n tag
      if ← isDefEq (← inferType h) p then return some h
  if let (``copiedRefCells, #[cfg, a, src, dst, _, i, j, n]) := c.getAppFnArgs then
    let some h ← proveInvariant? known (mkApp p.appFn! (src.getArg! 3)) | return none
    let some hd ← proveInvariant? known (mkApp p.appFn! (dst.getArg! 3)) | return none
    return some (← applyTo ``fit_copiedRefCells [(`size, size), (`i, i), (`j, j), (`n, n), (`l, layout),
      (`cfg, cfg), (`a, a), (`src, src), (`dst, dst), (`h, h), (`hd, hd)])
  let some (_, coding, _, _, _) := fillParts? c
    | if closed c then return some (asProof p (mkApp2 (mkConst ``fit_empty) size layout))
      (← standing).findM? fun h => return (← inferType h) == p
  let some e := (← get).elements.toList.findSome? fun (_, e?) => e?.filter fun e => e.coding == coding && e.layout == layout | return none
  fitCells (← read).world size layout c e

/-- Claims `Cells.Fit` about the bytes around the elements of the vectors in a state of the shape `shape`, which a loop changes at the
positions `vary`, each with the claim `Cells.Fixed` if that says more. -/
def fitClaims (shape : Expr) (vary : Array Nat) : MetaM (Array (Expr × Option Expr)) := do
  let memories ← subterms shape (·.isAppOfArity ``MemoryData.mk 6)
  return memories.filterMap fun md => do
    let (size, layout) ← storedAs? (md.getArg! 0)
    let (_, coding, c, _, _) ← fillParts? (md.getArg! 3)
    let .lit (.natVal i) := c | none
    guard (vary.contains i)
    let c := mkApp (mkConst `position) (mkNatLit i)
    return (mkApp3 (mkConst ``Cells.Fit) size layout c, fixedClaim? layout coding c)

/-- `xs` with another element at the position `i`. -/
def replaceInList (xs : Expr) (i : Nat) (x : Expr) : Expr :=
  match i, xs.getAppFnArgs with
  | 0, (``List.cons, #[α, _, rest]) => mkApp3 xs.getAppFn α x rest
  | i + 1, (``List.cons, #[α, y, rest]) => mkApp3 xs.getAppFn α y (replaceInList rest i x)
  | _, _ => xs

/-- Go on with `yes` where `q` holds and with `no` where it does not. The path may decide that. -/
def decideOr (m : Goal) (s q : Expr) (known : Known) (path : Path) (yes no : Known → Path → Expr → M Res) : M Res := do
  if let some h ← prove? known q then return ← yes known path h
  if let some h ← prove? known (neg q) then return ← no known path h
  let under (sign : Bool) (next : Known → Path → Expr → M Res) : M Res :=
    withVariable (mkConst `h) `h (if sign then q else neg q) fun h => do
      let r ← onPath m s <| next (← Known.assume known q sign h) { path with splits := path.splits + 1, waiting := path.waiting || sign } h
      if !r.dead && r.out.containsFVar h.fvarId! then throwError "the result mentions a path hypothesis"
      return { r with proof := ← mkLambdaFVars #[h] r.proof }
  m.split s q (← under true yes) (← under false no)

/-- `heap` in normal form with the elements `xs` from number `off` on in the memory `m`, and the bytes of `around` elsewhere. -/
def MemoryAt.store (m : MemoryAt) (heap : Expr) (e : Elements) (around off xs : Expr) : Expr :=
  let cells := if m.indexed then mkAppN (mkConst ``Packing.fill) #[e.type, e.coding, m.length, around, off, xs]
    else mkAppN (mkConst ``Coding.fill) #[e.type, e.coding, around, off, xs]
  let md := mkAppN m.md.getAppFn (m.md.getAppArgs.set! 3 cells)
  let memory := m.o.getArg! 2
  let o := mkAppN m.o.getAppFn (m.o.getAppArgs.set! 2 (mkApp memory.appFn! md))
  mkApp heap.appFn! (replaceInList heap.appArg! ((m.a.nat? <|> m.a.rawNatLit?).getD 0) o)

def actionTy : Expr := mkApp (mkConst ``Result) (mkConst ``BuiltinAction)

def valueAction (v heap : Expr) : Expr :=
  mkApp2 (mkConst ``Result.ok) (mkConst ``BuiltinAction) (mkApp2 (mkConst ``BuiltinAction.value) v heap)

/-- An `Array` object of a heap in normal form: its dimensions, the pointer to its first element, and the memory. -/
def arrayAt? (heap a : Expr) : Option (List Expr × Expr × MemoryAt) := do
  let o ← objectAt? heap (← a.nat? <|> a.rawNatLit?)
  let (``HeapObject.mk, #[_, fields, memory, _]) := o.getAppFnArgs | none
  guard (memory.isAppOf ``Option.none)
  let (``Array.mk, #[_, fields]) := fields.getAppFnArgs | none
  let (_, [ref, size]) ← fields.listLit? | none
  let field (e : Expr) : Option (List Expr) := do
    guard (e.isAppOfArity ``Option.some 2 && e.appArg!.isAppOfArity ``Val.struct_ 2)
    (← e.appArg!.appArg!.listLit?).2
  let [p, target] ← field ref | none
  let dims ← field size
  guard (dims.all (·.isAppOfArity ``Val.bits 3) && target.isAppOfArity ``Val.obj 1)
  let mem ← memoryAt? heap target.appArg!
  if mem.indexed then guard (p.isAppOfArity ``Val.bits 3)
  else guard (p.isAppOfArity ``Val.pointer 3 && p.getArg! 1 == mkApp (mkConst ``Allocation.object) target.appArg!)
  return (dims.map (·.appArg!), p.appArg!, mem)

def vectorAt? (heap a : Expr) : Option (Expr × Expr × MemoryAt) := do
  let ([n], p, mem) ← arrayAt? heap a | none
  return (n, p, mem)

/-- No elements. -/
def noElements (type : Expr) : Expr := mkApp2 (mkConst ``List.toArray [0]) type (mkApp (mkConst ``List.nil [0]) type)
def isNone (xs : Expr) : Bool := xs.isAppOfArity ``List.toArray 2 && xs.appArg!.isAppOf ``List.nil

/-- The `i` with `K = off + i`. -/
def positionFrom? (off K : Expr) : Option Expr := do
  if off == mkNatLit 0 then return K
  if let (``HAdd.hAdd, #[_, _, _, _, a, i]) := K.getAppFnArgs then if a == off then return i
  if K == off then return mkNatLit 0
  let (k, o) := (← K.nat?, ← off.nat?)
  if o ≤ k then mkNatLit (k - o) else none

/-- The memory and the number of the element that the pointer `p` points to. -/
def elementOf? (heap p : Expr) : Option (MemoryAt × Expr) := do
  let (``Val.pointer, #[_, place, offset]) := p.getAppFnArgs | none
  let (``Allocation.object, #[a]) := place.getAppFnArgs | none
  let mem ← unknownMemory? heap a
  return (mem, ← mem.position? offset)

/-- The state `t` with the cells of the memory `mem` in another form, by `h : mem.cells = cells`, and a proof that it is `t`. -/
def withCells (t : Expr) (mem : MemoryAt) (cells h : Expr) : MetaM (Expr × Expr) := do
  let heap := t.getArg! 2
  let F ← withLocalDeclD `cells (mkConst ``Cells) fun x => do
    let md := mkAppN mem.md.getAppFn (mem.md.getAppArgs.set! 3 x)
    let o := mkAppN mem.o.getAppFn (mem.o.getAppArgs.set! 2 (mkApp (mem.o.getArg! 2).appFn! md))
    let some a := mem.a.nat? <|> mem.a.rawNatLit? | throwError "no object"
    mkLambdaFVars #[x] (mkAppN t.getAppFn (t.getAppArgs.set! 2 (mkApp heap.appFn! (replaceInList heap.appArg! a o))))
  return (F.beta #[cells], mkAppN (mkConst ``congrArg [1,1]) #[mkConst ``Cells, stateTy, mem.cells, cells, F, h])

/-- The state `t` where the memory `mem` holds only the elements from `i` to `j` of those that it has. The others count as
other bytes from now on. -/
def withPart (known : Known) (t : Expr) (mem : MemoryAt) (i j : Expr) : M (Option (Expr × Expr)) := do
  let (``Coding.fill, #[E, C, c, off, xs]) := mem.cells.getAppFnArgs | return none
  let some e ← mem.elements? (← read).world | return none
  let given := [(`E, E), (`C, C), (`w, (← read).world), (`l, e.layout), (`val, e.val), (`S, e.stores), (`c, c), (`off, off), (`xs, xs), (`n, j), (`i, i), (`j, j)]
  let fromStart := i == mkNatLit 0
  let size := mkApp2 (mkConst ``Array.size [0]) E xs
  let (part, h) ← if fromStart && (← prove? known (mkNatEq (mkNatAdd j (mkNatLit 1)) size)).isSome
    then pure (mkApp2 (mkConst ``Array.pop [0]) E xs, ← applyTo ``Coding.fill_pop given)
    else pure (mkApp4 (mkConst ``Array.extract [0]) E xs i j, ← applyTo (if fromStart then ``Coding.fill_take else ``Coding.fill_part) given)
  let cells := mkAppN (mkConst ``Coding.fill) #[E, C, mem.cells, if fromStart then off else mkNatAdd off i, part]
  withCells t mem cells h

/-- The state `t` where every memory holds only the elements that its vector has, after something like `pop!` or `popfirst!`,
and a proof that it is `t`. -/
def withOwnElements (known : Known) (t : Expr) : M (Expr × Expr) := do
  let mut now := t
  let mut equal := rflE stateTy t
  let some objects := knownObjects? (t.getArg! 2) | return (now, equal)
  for a in [(← read).globals:objects.length] do
    -- First where the elements start, then how many there are.
    for _ in [0:2] do
      let some (n, p, mem) := vectorAt? (now.getArg! 2) (mkNatLit a) | break
      let some (next, h) ← own? now n p mem | break
      equal := transE stateTy t now next equal h
      now := next
  return (now, equal)
where
  own? (t n p : Expr) (mem : MemoryAt) : M (Option (Expr × Expr)) := do
    let (``Coding.fill, #[E, C, c, off, xs]) := mem.cells.getAppFnArgs | return none
    let size := mkApp2 (mkConst ``Array.size [0]) E xs
    let some K := mem.position? p | return none
    let some i := positionFrom? off K | do
      let some h ← prove? known (mkNatEq off K) | return none
      let cellsFrom := Expr.lam `off (mkConst ``Nat) (mkAppN (mkConst ``Coding.fill) #[E, C, c, .bvar 0, xs]) .default
      return some (← withCells t mem (cellsFrom.beta #[K]) (mkAppN (mkConst ``congrArg [1,1]) #[mkConst ``Nat, mkConst ``Cells, off, K, cellsFrom, h]))
    if i == mkNatLit 0 then
      if n == mkApp2 (mkConst ``sizeBits) E xs || (← prove? known (mkIntEq (toIntE n) (natToInt size))).isSome then return none
    let some (k, _, _) ← natural? (known.map (·.2.2) ++ (← standing)) n | return none
    let stop := if i == mkNatLit 0 then k else mkNatAdd i k
    unless (← prove? known (mkNatLE stop size)).isSome do return none
    withPart known t mem i (if (← prove? known (mkNatEq stop size)).isSome then size else stop)

/-- The bytes `c` without the elements that were written over them. -/
partial def innermost (c : Expr) : Expr := match c.getAppFnArgs with
  | (``Coding.fill, #[_, _, c, _, _]) | (``Packing.fill, #[_, _, _, c, _, _]) => innermost c
  | _ => c

/-- The state `t` with the size `n'` in the place of `n` in the array `a`, by `h : n = n'`, and a proof that it is `t`. -/
def withSize (t : Expr) (a : Nat) (n n' h : Expr) : MetaM (Expr × Expr) := do
  let heap := t.getArg! 2
  let F ← withLocalDeclD `n (← inferType n) fun x => do
    -- A known size, such as 1, can also be a parameter of the type: the number of dimensions.
    let some o := (objectAt? heap a).map (·.replace fun e =>
      if e == n then some x else if e.isAppOf ``JType.dt then some e else none) | throwError "no object"
    mkLambdaFVars #[x] (mkAppN t.getAppFn (t.getAppArgs.set! 2 (mkApp heap.appFn! (replaceInList heap.appArg! a o))))
  let t' := F.beta #[n']
  return (t', asProof (eqE stateTy t t') (← mkCongrArg F h))

/-- The state `t` where a vector with a memory of known length has a number as its size if that is certain, such as 0, and
a proof that it is `t`. -/
def withFixedSizes (known : Known) (t : Expr) : M (Expr × Expr) := do
  let mut now := t
  let mut equal := rflE stateTy t
  let some (_, objects) := (t.getArg! 2).appArg!.listLit? | return (now, equal)
  for a in [(← read).globals:objects.length] do
    let some (n, _, mem) := vectorAt? (now.getArg! 2) (mkNatLit a) | continue
    if closed n || (fillParts? mem.cells).isSome then continue
    let some length := mem.length.nat? <|> mem.length.rawNatLit? | continue
    let size? ← [0, length].findSomeM? fun k => do
      return (← prove? known (mkIntEq (toIntE n) (natToInt (mkNatLit k)))).map (k, ·)
    let some (k, h) := size? | continue
    let (next, h) ← withSize now a n (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit k)) (← mkAppM ``size_known #[h])
    equal := transE stateTy t now next equal h
    now := next
  return (now, equal)

/-- The memories of unknown size from the address `first` on that are not the memory of an array, such as those of a dictionary. -/
def separateMemories (heap : Expr) (first : Nat) : List MemoryAt :=
  let addresses := (List.range ((knownObjects? heap).elim 0 (·.length))).map mkNatLit
  let number (a : Expr) := a.nat? <|> a.rawNatLit?
  let ofArrays := addresses.filterMap fun a => (arrayAt? heap a).bind fun (_, _, mem) => number mem.a
  (addresses.drop first).filterMap fun a => (unknownMemory? heap a).filter fun _ => (number a).all (!ofArrays.contains ·)

/-- The run returns in the state `s`. The size of every vector becomes the number of its elements, and the claim of the
end says that they lie inside its memory. -/
partial def finishVectors (m : Goal) (known : Known) (s o : Expr) : M Res := do
  let heap := s.getArg! 2
  let some objects := knownObjects? heap | return m.done s o (mkConst ``True) (mkConst ``True.intro)
  let (t₀, equal₀) ← withOwnElements known s
  let (t₁, equal₁) ← withFixedSizes known t₀
  let mut t := t₁
  let mut equal := transE stateTy s t₀ t₁ equal₀ equal₁
  let mut claims := #[]
  -- A loop can change the elements of a memory on its own, such as the slots of a dictionary.
  for mem in separateMemories heap (← read).globals do
    let some (E, _, c, _, xs) := fillParts? mem.cells | continue
    let size := mkApp2 (mkConst ``Array.size [0]) E xs
    for p in [mkNatEq mem.length size, mkNatLE (mkNatMul mem.size mem.length) (mkNatLit (2 ^ 41))] do
      if let some h ← prove? known p then claims := claims.push (p, h)
    if c.hasFVar then
      let p := mkApp3 (mkConst ``Cells.Fit) mem.size mem.layout c
      if let some h ← proveInvariant? known p then claims := claims.push (p, h)
  for a in [(← read).globals:objects.length] do
    let some (dims, _, mem) := arrayAt? (t.getArg! 2) (mkNatLit a) | continue
    let fill? := (fillParts? mem.cells).map fun (E, _, _, off, xs) => (E, off, xs)
    let n ← match dims, fill? with
      | [n], _ => pure n
      | [r, c], some (E, _, xs) => do
        if r.isAppOf ``BitVec.ofNat && c.isAppOf ``BitVec.ofNat then
          let size := mkApp2 (mkConst ``Array.size [0]) E xs
          let shape := mkNatEq size (mkNatMul r.appArg! c.appArg!)
          if let some h ← prove? known shape then claims := claims.push (shape, h)
        pure (mkApp2 (mkConst ``sizeBits) E xs)
      | _, _ => continue
    -- The new form of the size, and its proof.
    let sized? ← match fill? with
      | some (E, _, xs) =>
        let size := mkApp2 (mkConst ``Array.size [0]) E xs
        if n == mkApp2 (mkConst ``sizeBits) E xs then pure none else
          -- Elements that nothing has written have no readable form. The reader of the result says so.
          pure ((← prove? known (mkIntEq (toIntE n) (natToInt size))).map fun h => (mkApp2 (mkConst ``sizeBits) E xs, mkAppM ``size_eq #[h]))
      | none => pure none
    -- A loop can leave a partially filled vector. Keep the final length
    -- check on the path that returns it, including changes to arguments.
    if sized?.isNone then
      if let some (E, _, xs) := fill? then
        if n != mkApp2 (mkConst ``sizeBits) E xs then
          let returned := (o.find? fun v => v.isAppOf ``Val.obj && (v.appArg!.nat? <|> v.appArg!.rawNatLit?) == some a).isSome
          let argument := m.E.appArg!.listLit?.any fun (_, roots) => roots.any fun v => (v.nat? <|> v.rawNatLit?) == some a
          if returned || argument then
            let filled := mkIntEq (toIntE n) (natToInt (mkApp2 (mkConst ``Array.size [0]) E xs))
            return ← decideOr m s filled known {} (fun ks _ _ => finishVectors m ks s o)
              (fun _ _ _ => refuse s "it returns a vector with elements that it never sets")
    if let some (n', h) := sized? then
      let (t', h) ← withSize t a n n' (← h)
      equal := transE stateTy s t t' equal h
      t := t'
    let some (E, off, xs) := fill? | continue
    let size := mkApp2 (mkConst ``Array.size [0]) E xs
    for p in [mkNatLE (mkNatAdd off size) mem.length, mkNatLE (mkNatMul mem.size mem.length) (mkNatLit (2 ^ 41))] do
      if let some h ← prove? known p then claims := claims.push (p, h)
    -- A loop or call can return a fresh background for the elements.
    let around := innermost mem.cells
    if around.hasFVar then
      let p := mkApp3 (mkConst ``Cells.Fit) mem.size mem.layout around
      if let some h ← proveInvariant? known p then claims := claims.push (p, h)
  let done (cs : Array (Expr × Expr)) : Res :=
    let r := m.done t o (conjunction (cs.map (·.1))) (conjoined cs)
    if t == s then r else m.at_ s t equal r
  let (``Outcome.returned, #[v]) := o.getAppFnArgs | return done claims
  let (``Val.obj, #[a]) := v.getAppFnArgs | return done claims
  let some mem := memoryAt? (t.getArg! 2) a | return done claims
  unless ← isJuliaType (← read).world (mem.o.getArg! 0) ``WellKnown.string do return done claims
  let some (E, _, _, off, xs) := fillParts? mem.cells | return done claims
  unless (off.nat? <|> off.rawNatLit?) == some 0 do return done claims
  let size (bs : Expr) := mkApp2 (mkConst ``Array.size [0]) E bs
  -- The reader no longer has the path hypotheses that identified a whole string.
  for part in ← subterms xs (·.isAppOfArity ``Array.extract 4) do
    let p := mkNatEq (part.getArg! 2) (mkNatLit 0)
    let q := mkNatEq part.appArg! (size (part.getArg! 1))
    let some h ← prove? known p | continue
    let some g ← prove? known q | continue
    claims := (claims.push (p, h)).push (q, g)
  let filled := mkNatEq mem.length (size xs)
  if let some h ← prove? known filled then return done (claims.push (filled, h))
  -- Internal calls can return a fresh string for their caller to fill.
  if m.over.isSome then return done claims
  decideOr m s filled known {} (fun _ _ h => pure (done (claims.push (filled, h))))
    (fun _ _ _ => refuse s "it returns a string whose bytes may not all be written")

/-- The unsigned byte count of a C call. Two nonnegative machine integers can sum to
more than `Int64` holds, but their sum still fits in `UInt64`. -/
private partial def copyLength (known : Known) (n : Expr) : M (Expr × Expr) := do
  let facts := known.map (·.2.2) ++ (← standing)
  if let some (k, h, _) ← natural? facts n then return (k, h)
  if let some (_, v, hx) := (← namedNumbers).find? (·.1 == n) then
    let (k, h) ← copyLength known v
    return (k, mkAppN (mkConst ``natural_named) #[n, v, k, hx, h])
  if let (``HAdd.hAdd, #[_, _, _, _, x, y]) := n.getAppFnArgs then
    if let some (a, hx, ha) ← natural? facts x then
      if let some (b, hy, hb) ← natural? facts y then
        return (mkNatAdd a b, mkAppN (mkConst ``byteCount_add) #[x, y, a, b, hx, hy, ha, hb])
  let raw := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) n
  let k ← payload raw
  return (k, asProof (mkNatEq raw k) (← mkEqRefl raw))

private def copyRanges (m : Goal) (s : Expr) (known : Known) (path : Path) (checks : List Expr)
    (yes no : Known → Path → M Res) : M Res := do
  match checks with
  | [] => yes known path
  | q :: qs => decideOr m s q known path (fun k p _ => copyRanges m s k p qs yes no) (fun k p _ => no k p)

private def copyOffset (known : Known) (j k : Expr) : M Expr := do
  let some h ← prove? known (mkNatEq j k) | pathError "the pointer is not at the start of the copied bytes"
  let some hlt ← prove? known (mkNatLT j (mkNatLit (2 ^ 64))) | pathError "the pointer offset may wrap"
  applyTo ``byteOffset [(`j, j), (`K, k), (`h, h), (`hlt, hlt)]

/-- A foreign call on the elements of a memory, with any checks on the range it reads. -/
def memoryStep? (m : Goal) (s : Expr) (known : Known) (path : Path)
    (next : Known → Path → Expr → Expr → M Res) : M (Option Res) := do
  let st := s.getAppArgs
  let (``List.cons, #[_, frame, rest]) := st[3]!.getAppFnArgs | return none
  let fr := frame.getAppArgs
  let place := mkApp3 (mkConst `memoryCall) fr[0]! fr[2]! fr[3]!
  let call? ← match (← get).copies[place]? with
    | some r => pure r
    | none => do
      let r ← kw (mkApp (mkConst ``Frame.memoryCall?) frame)
      let r := if r.isAppOf ``Option.some then some r.appArg! else none
      modify fun s => { s with copies := s.copies.insert place r }
      pure r
  let some call := call? | return none
  let (``Prod.mk, #[_, _, name, call]) := (← kw call).getAppFnArgs | return none
  let name ← evalString name
  let (``Prod.mk, #[_, _, slot, call]) := (← kw call).getAppFnArgs | return none
  let (``Prod.mk, #[_, _, lib, call]) := (← kw call).getAppFnArgs | return none
  let (``Prod.mk, #[_, _, ret, operands]) := (← kw call).getAppFnArgs | return none
  let slot ← kw slot
  let (w, cfg, heap) := (st[0]!, st[1]!, st[2]!)
  let vals := mkApp (mkConst ``List [0]) (mkConst ``Val)
  let evaluated ← mkAppM ``List.mapM #[mkApp2 (mkConst ``evalArg) w frame, operands]
  let (found, _) ← (nf (mkApp (mkConst ``Result) vals) evaluated).run none
  trace[julia.run] "{name} with {found}"
  let (``Result.ok, #[_, args]) := found.getAppFnArgs | return none
  let (returnType, _) ← (nf (mkConst ``JType) (mkApp3 (mkConst ``foreignReturnType) w frame ret)).run none
  let frameArgs := [(`w, w), (`cfg, cfg), (`heap, heap), (`fr, frame), (`rest, rest), (`exceptions, st[4]!), (`scope, st[5]!),
    (`muladds, st[7]!), (`nextTVar, st[8]!), (`bindings, st[9]!), (`name, mkStrLit name), (`x, lib), (`ret, ret), (`as, operands), (`args, args)]
  let finish (known : Known) (path : Path) (v heap' hf : Expr) (rewrite? : Option (Expr × Expr) := none) : M Res := do
    let frame' := mkAppN frame.getAppFn (fr.set! 8 slot)
    let given := frameArgs ++ [(`b, st[9]!), (`v, v), (`heap', heap'), (`hf, hf)]
    let (v, fields) ← if name == "memcmp" then do
        let sizes ← kw (mkApp (mkConst ``Config.memcmpSizes) cfg)
        let (calls, nans) := choices s
        let v ← (nf (mkConst ``Val) (mkApp4 (mkConst ``foreignResult) sizes calls (mkStrLit name) v)).run' none
        pure (v, st.set! 7 (mkApp2 (mkConst ``ChoiceCount.mk) (← payload (nextNumber calls)) nans))
      else pure (v, st)
    let t := mkAppN s.getAppFn (((fields.set! 2 heap').set! 3 (mkApp3 st[3]!.getAppFn (mkConst ``Frame) frame' rest)).set! 6 (mkApp (mkConst ``Control.returning) v))
    let pf ← match slot.getAppFnArgs with
      | (``Option.some, #[_, i]) => applyTo ``step_foreigncall_assign (given ++ [(`i, i)])
      | _ => applyTo ``step_foreigncall given
    let pf := asProof (eqE stateTy (runE 1 s) t) pf
    let some (a, h) := rewrite? | next known path t pf
    let some mem := memoryAt? heap' a | throwError "the destination memory disappeared"
    let (t', ht) ← withCells t mem (← inferType h).appArg! h
    next known path t' (transE stateTy (runE 1 s) t t' pf ht)
  let result (known : Known) (path : Path) (hf : Expr) : M Res := do
    let r := (← inferType hf).appArg!.appArg!
    let (v, _) ← (nf (mkConst ``Val) (r.getArg! 2)).run none
    let (heap', stuck) ← (nf (mkConst ``Heap) (r.appArg!.getArg! 2)).run none
    if stuck.isSome then throwError "the result of the foreign call is not known"
    finish known path v heap' hf
  let around := [(`w, w), (`cfg, cfg), (`heap, heap), (`bindings, st[9]!), (`ret, returnType)]
  if name == "jl_genericmemory_copyto" then
    if let some (_, [dest, dp, src, sp, len]) := args.listLit? then
      if dp.isAppOf ``Val.pointer && sp.isAppOf ``Val.pointer then
        let (``Val.bits, #[_, width, b]) := len.getAppFnArgs | return none
        let some (mem, i) := elementOf? heap sp | return none
        let some (mem', j) := elementOf? heap dp | return none
        unless dest == mkApp (mkConst ``Val.obj) mem'.a && src == mkApp (mkConst ``Val.obj) mem.a &&
            mem'.layout == mem.layout && mem'.size == mem.size && width == mkNatLit 64 do return none
        let (``Coding.fill, #[_, _, c, off, xs]) := mem.cells.getAppFnArgs | return none
        unless mem'.cells.isAppOf ``Coding.fill && (mem.md.getArg! 1).isConstOf ``Bool.true do return none
        let some e ← mem.elements? w | return none
        let n := mkApp2 (mkConst ``Array.size [0]) e.type xs
        let need (p : Expr) : M Expr := do
          let some h ← prove? known p | refuse s m!"it cannot establish the copied range: {p}"
          return h
        let given := around ++ [(`a, mem.a), (`a', mem'.a), (`size, mem.size), (`i, i), (`j, j), (`n, n),
          (`o, mem.o), (`o', mem'.o), (`md, mem.md), (`md', mem'.md), (`h, ← mem.sized heap known),
          (`h', ← mem'.sized heap known), (`l, mem.layout)]
        let hm ← applyTo ``move_refs (given ++ [(`E, e.type), (`C, e.coding), (`val, e.val), (`S, e.stores),
          (`hd, ← fitCells w mem'.size mem'.layout mem'.cells e),
          (`off, off), (`c, c), (`xs, xs), (`hi, ← need (mkNatEq i off)), (`hp, ← fitCells w mem.size mem.layout c e),
          (`hin, ← need (mkNatLE (mkNatAdd i n) mem.length)), (`hin', ← need (mkNatLE (mkNatAdd j n) mem'.length)),
          (`r, ← applyTo ``Reachable.mk [(`w, w), (`a, mem.a)]), (`r', ← applyTo ``Reachable.mk [(`w, w), (`a, mem'.a)])])
        let heap' := mem'.store heap e (mkAppN (mkConst ``copiedRefCells) #[cfg, mem.a, mem.md, mem'.md, mem.size, i, j, n]) j xs
        let hf ← applyTo ``foreign_ref_copy (given ++ [(`args, args), (`dp, dp), (`sp, sp), (`len, len), (`m, width), (`b, b),
          (`hs, storedProof (mem'.md.getArg! 0) mem'.size mem'.layout), (`heap', heap'), (`hm, hm),
          (`hn, ← need (mkNatEq (mkApp2 (mkConst ``BitVec.toNat) width b) n))])
        let v ← (nf (mkConst ``Val) (mkApp (mkConst ``nothingVal) w)).run' none
        return some (← finish known path v heap' hf)
  if name == "jl_string_ptr" then
    let some (_, [str]) := args.listLit? | return none
    if let (``Val.obj, #[a]) := str.getAppFnArgs then
      let some mem := memoryAt? heap a | return none
      unless ← isJuliaType w (mem.o.getArg! 0) ``WellKnown.string do return none
      return some (← result known path (← applyTo ``foreign_stringPtr_obj (around ++ [(`a, a), (`o, mem.o)])))
    let (``Val.str, #[bs]) := str.getAppFnArgs | return none
    if isChosenText bs then
      textUse.set .read
      throwError "it turns a value into text, which is only supported for the message of an error"
    return some (← result known path (← applyTo ``foreign_stringPtr (around ++ [(`bs, bs)])))
  if name == "jl_alloc_string" || name == "jl_pchar_to_string" || name == "jl_genericmemory_to_string" then
    let some (_, vs) := args.listLit? | return none
    let some length := vs.getLast? | return none
    let (``Val.bits, #[t, width, n]) := length.getAppFnArgs | return none
    unless width == mkNatLit 64 do return none
    let alloc := name == "jl_alloc_string"
    let generic := name == "jl_genericmemory_to_string"
    let raw := mkApp2 (mkConst ``BitVec.toNat) width n
    let (len, hn) ← if generic then pure (raw, ← mkEqRefl raw) else copyLength known n
    let mut given := around ++ [(`n, n), (`t, t), (`len, len), (`hn, hn)]
    let src? ← if alloc then pure none else do
      let [src, _] := vs | return none
      if generic then
        let (``Val.obj, #[a]) := src.getAppFnArgs | return none
        let some mem := unknownMemory? heap a | return none
        pure (some (mem, mkNatLit 0))
      else
        let some (mem, K) := elementOf? heap src | return none
        pure (some (mem, K))
    if let some (mem, _) := src? then
      given := given ++ [(`a, mem.a), (`o, mem.o), (`md, mem.md), (`tag, mem.tag)]
      if !generic then given := given ++ [(`tp, vs.head!.getArg! 0), (`p, vs.head!.appArg!)]
    let zero := if alloc then ``foreign_allocString_zero else if generic then ``foreign_memoryToString_zero else ``foreign_pcharToString_zero
    let positive (known : Known) (path : Path) (nz : Expr) : M Res := do
      let hk ← mkAppM ``byteCount_pos #[hn, nz]
      let fits := mkNatLT len (mkNatLit (2 ^ 41))
      let make (known : Known) (path : Path) (ha : Expr) : M Res := do
        let some (mem, K) := src? | result known path (← applyTo ``foreign_allocString (given ++ [(`hk, hk), (`ha, ha)]))
        let (``Coding.fill, #[E, _, c, off, xs]) := mem.cells.getAppFnArgs | refuse s "the bytes of a new string are not known"
        let some e ← mem.elements? w | refuse s "the string source is not a byte array"
        unless mem.size == mkNatLit 1 && e.type.isAppOf ``BitVec && e.type.appArg!.nat? == some 8 do
          refuse s "the string source is not a byte array"
        let some i := positionFrom? off K | refuse s "the string starts before the array's bytes"
        let size := mkApp2 (mkConst ``Array.size [0]) E xs
        let start := mkNatAdd off i
        let inside := mkNatLE (if generic then len else mkNatAdd i len) size
        let allocated := mkNatLE (if generic then len else mkNatAdd start len) mem.length
        let checks := if generic then [inside, allocated] else [inside, allocated, mkNatLT K (mkNatLit (2 ^ 64))]
        copyRanges m s known path checks (fun known path => do
          let some hi ← prove? known inside | pathError "unknown initialized range"
          let some hin ← prove? known allocated | pathError "unknown source range"
          let src ← if generic then pure [] else pure [(`hsrc, ← copyOffset known K start)]
          let h ← applyTo (if generic then ``foreign_memoryToString else ``foreign_pcharToString)
            (given ++ src ++ [(`hk, hk), (`ha, ha), (`c, c), (`off, off), (`xs, xs), (`i, i), (`hi, hi), (`hin, hin),
              (`hp, ← fitCells w mem.size mem.layout c e), (`r, ← applyTo ``Reachable.mk [(`w, w), (`a, mem.a)]),
              (`r', ← applyTo ``Reachable.mk [(`w, w), (`a, ← mkAppM ``Array.size #[heap])])])
          result known path h)
          (fun _ _ => refuse s "it copies bytes outside the initialized part of a memory")
      if let some h ← prove? known fits then return ← make known path h
      if ← hasCatch s then
        return ← decideOr m s fits known path make (fun _ _ _ => refuse s caughtAllocation)
      if generic then
        return ← decideOr m s fits known path make
          (fun _ _ _ => refuse s "it converts a memory larger than the string allocation limit")
      let noRoom ← withVariable (mkConst `noRoom) `h (neg fits) fun h => do
        let hf ← applyTo (if alloc then ``foreign_allocString_oom else ``foreign_pcharToString_oom)
          (given ++ [(`ha, ← mkAppM ``Nat.le_of_not_gt #[h])])
        mkLambdaFVars #[h] (← applyTo ``step_foreigncall_oom (frameArgs ++ [(`slot, slot), (`hf, hf)]))
      withVariable (mkConst `fits) `h fits fun h => do
        let r ← make ((fits, true, h) :: known) path h
        if r.dead then return m.unknown s
        let ok ← mkLambdaFVars #[h] r.proof
        return { r with proof := mkAppN (mkConst ``Does.withMemory) #[m.T, m.E, m.final, m.q, m.heads, s, r.out, fits, ok, noRoom] }
    return some (← decideOr m s (mkNatEq raw (mkNatLit 0)) known path
      (fun known path h => do result known path (← applyTo zero (given ++ [(`hz, ← mkEqTrans (← mkEqSymm hn) h)]))) positive)
  let some (_, [to, source, bytes]) := args.listLit? | return none
  unless bytes.isAppOfArity ``Val.bits 3 do return none
  let some (mem', K') := elementOf? heap to | return none
  if name == "memcmp" || name == "memchr" then
    let n := bytes.appArg!
    let k ← payload (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) n)
    let (``Coding.fill, #[E, _, c, off, xs]) := mem'.cells.getAppFnArgs | return none
    let some i := positionFrom? off K' | return none
    let some e ← mem'.elements? w | return none
    unless e.type.isAppOf ``BitVec && e.type.appArg!.nat? == some 8 do return none
    let given := around ++ [(`a, mem'.a), (`o, mem'.o), (`md, mem'.md), (`t, mem'.tag), (`c, c), (`off, off), (`xs, xs),
      (`i, i), (`tx, to.getArg! 0), (`p, to.appArg!), (`n, n), (`tn, bytes.getArg! 0), (`k, k),
      (`hf, ← fitCells w mem'.size mem'.layout c e), (`hr, ← applyTo ``Reachable.mk [(`w, w), (`a, mem'.a)])]
    let inside (i xs : Expr) := mkNatLE (mkNatAdd i k) (mkApp2 (mkConst ``Array.size [0]) E xs)
    let need (known : Known) (p : Expr) : M Expr := do
      let some h ← prove? known p | refuse s m!"it cannot establish the byte range: {p}"
      return h
    let inRange (q : Expr) (go : Known → Path → M Res) :=
      decideOr m s q known path (fun known path _ => go known path)
        (fun _ _ _ => refuse s "it reads outside the initialized bytes of a memory")
    let start (known : Known) : M (List (Name × Expr)) := do
      return given ++ [(`hi, ← need known (inside i xs)), (`hl, ← need known (mkNatLE (mkNatAdd (mkNatAdd off i) k) mem'.length))]
    if name == "memchr" then
      let (``Val.bits, #[tc, width, byte]) := source.getAppFnArgs | return none
      return some (← inRange (inside i xs) fun known path => do
        let search := mkApp5 (mkConst ``searchBytes) xs i k width byte
        let q ← mkEq (← mkAppM ``Option.isSome #[search]) (mkConst ``Bool.true)
        let given := (← start known) ++ [(`tc, tc), (`m, width), (`byte, byte),
          (`hb, ← need known (mkNatLE (mkNatAdd (mkNatAdd off i) k) (mkNatLit (2 ^ 64))))]
        let branch (found : Bool) (known : Known) (path : Path) (h : Expr) : M Res := do
          let hs := mkApp2 (mkConst (if found then ``search_some else ``search_none)) search h
          let d ← mkAppM ``Option.getD #[search, mkNatLit 0]
          let h ← applyTo (if found then ``memchr_some else ``memchr_none) (given ++ [(`h, hs), (`found, d)])
          let v := (← inferType h).appArg!.appArg!.getArg! 2
          let hf ← applyTo ``foreign_memchr (around ++ [(`v, v), (`args, args), (`h, h)])
          unless found do return ← result known path hf
          let hit ← applyTo ``searchHit (given ++ [(`h, hs), (`start, to.appArg!), (`d, d), (`len, mem'.length)])
          let claim ← inferType hit
          withVariable (mkConst ``SearchHit) `hit claim fun h => do
            let r ← result ((claim, true, h) :: known) path hf
            return { r with proof := mkApp (← mkLambdaFVars #[h] r.proof) hit }
        decideOr m s q known path (branch true) (branch false))
    let some (other, K) := elementOf? heap source | return none
    let (``Coding.fill, #[_, _, c', off', ys]) := other.cells.getAppFnArgs | return none
    let some j := positionFrom? off' K | return none
    return some (← inRange (mkAnd (inside i xs) (inside j ys)) fun known path => do
      let given := (← start known) ++ [(`b, other.a), (`o', other.o), (`md', other.md), (`t', other.tag), (`c', c'), (`off', off'),
        (`ys, ys), (`j, j), (`ty, source.getArg! 0), (`q, source.appArg!), (`hf', ← fitCells w other.size other.layout c' e),
        (`hr', ← applyTo ``Reachable.mk [(`w, w), (`a, other.a)]), (`hi', ← need known (inside j ys)),
        (`hl', ← need known (mkNatLE (mkNatAdd (mkNatAdd off' j) k) other.length)),
        (`hp, ← copyOffset known K' (mkNatAdd off i)), (`hp', ← copyOffset known K (mkNatAdd off' j))]
      result known path (← applyTo ``foreign_memcmp given))
  let some (mem, K) := elementOf? heap source | return none
  let (``Coding.fill, #[_, _, c, off, xs]) := mem.cells.getAppFnArgs | return none
  let (``Coding.fill, #[_, _, c', off', ys]) := mem'.cells.getAppFnArgs | return none
  let some e ← mem.elements? w | return none
  let sizeOf (xs : Expr) := mkApp2 (mkConst ``Array.size [0]) e.type xs
  if ← isJuliaType w (mem'.o.getArg! 0) ``WellKnown.string then
    let n := bytes.appArg!
    let width := bytes.getArg! 1
    let raw := mkApp2 (mkConst ``BitVec.toNat) width n
    let empty := mkNatEq raw (mkNatLit 0)
    let given := around ++ [(`a, mem.a), (`a', mem'.a), (`t, source.getArg! 0), (`t', to.getArg! 0),
      (`t₃, bytes.getArg! 0), (`p, source.appArg!), (`p', to.appArg!), (`m, width), (`n, n),
      (`o, mem.o), (`o', mem'.o), (`md, mem.md), (`md', mem'.md), (`c, c), (`off, off), (`xs, xs)]
    let moved (known : Known) (path : Path) (heap' h : Expr) : M Res := do
      let v := mkApp3 (mkConst ``Val.pointer) returnType (to.getArg! 1) to.appArg!
      let hf ← applyTo ``foreign_memmove (around ++ [(`args, args), (`v, v), (`heap', heap'), (`h, h)])
      finish known path v heap' hf
    let zero (known : Known) (path : Path) (hz : Expr) : M Res := do
      moved known path heap (← applyTo ``memmove_zero (given ++ [(`hn, hz)]))
    let onlyZero (known : Known) (path : Path) : M Res :=
      decideOr m s empty known path zero (fun _ _ _ => pathError "it copies bytes outside the initialized source or writable destination")
    unless (mem'.md.getArg! 5).isConstOf ``Bool.false do return some (← onlyZero known path)
    unless width == mkNatLit 64 && mem.size == mkNatLit 1 && e.type.isAppOf ``BitVec &&
        e.type.appArg!.nat? == some 8 && (off'.nat? <|> off'.rawNatLit?) == some 0 do
      return some (← onlyZero known path)
    let some i := positionFrom? off K | return some (← onlyZero known path)
    let (k, hn) ← copyLength known n
    let start := mkNatAdd off i
    let stop := mkNatAdd i k
    let inside := mkNatLE stop (sizeOf xs)
    let allocated := mkNatLE (mkNatAdd start k) mem.length
    let first := isNone ys || (closed ys && (← isDefEq ys (noElements e.type)))
    let written := if first then mkNatLit 0 else sizeOf ys
    let room := mkNatLE (mkNatAdd written k) mem'.length
    let checks := [inside, allocated, mkNatEq K' written, room,
      mkNatLT K (mkNatLit (2 ^ 64)), mkNatLT K' (mkNatLit (2 ^ 64))]
    return some (← copyRanges m s known path checks (fun known path => do
      let some hi ← prove? known inside | pathError "unknown initialized range"
      let some hin ← prove? known allocated | pathError "unknown source range"
      let some hin' ← prove? known room | pathError "unknown destination range"
      let slice := mkApp4 (mkConst ``Array.extract [0]) e.type xs i stop
      let (part, hpart) ← if let some h₀ ← prove? known (mkNatEq i (mkNatLit 0)) then do
          if let some hsize ← prove? known (mkNatEq k (sizeOf xs)) then
            pure (xs, ← mkAppM ``wholeSlice #[xs, h₀, hsize])
          else pure (slice, ← mkEqRefl slice)
        else pure (slice, ← mkEqRefl slice)
      let both ← mkAppM ``HAppend.hAppend #[ys, part]
      let hb ← mkCongrArg both.appFn! hpart
      let (zs, hzs) ← if first then do
          let h ← applyTo ``startSlice [(`ys, ys), (`zs, part)]
          pure (part, ← mkEqTrans hb h)
        else pure (both, hb)
      let h ← applyTo ``memmove_string (given ++ [(`tag, mem.tag), (`i, i), (`k, k), (`hn, hn), (`ys, ys), (`c', c'),
        (`zs, zs), (`hzs, hzs), (`hi, hi), (`hin, hin), (`hin', hin'), (`hsrc, ← copyOffset known K start),
        (`hdst, ← copyOffset known K' written), (`hp, ← fitCells w mem.size mem.layout c e),
        (`hp', ← fitCells w mem'.size mem'.layout c' e), (`r, ← applyTo ``Reachable.mk [(`w, w), (`a, mem.a)]),
        (`r', ← applyTo ``Reachable.mk [(`w, w), (`a, mem'.a)])])
      moved known path (mem'.store heap e c' off' zs) h) onlyZero)
  -- For an overwrite, first describe the copied block, then put back the untouched elements.
  let overwrite? ← do
    if isNone ys || (← prove? known (mkNatEq K' (mkNatAdd off' (sizeOf ys)))).isSome then pure none else
    let some j := positionFrom? off' K' | pure none
    let some hj ← prove? known (mkNatLE j (sizeOf ys)) | pure none
    let some hk ← prove? known (mkNatEq K' (mkNatAdd off' j)) | pure none
    pure (some (c', off', ys, j, hj, hk))
  let (c', off', ys) ← if isNone ys then pure (c', K', ys) else
    if (← prove? known (mkNatEq K' (mkNatAdd off' (sizeOf ys)))).isSome then pure (c', off', ys) else
    if overwrite?.isSome || mem.a == mem'.a || (← prove? known (mkNatEq (sizeOf ys) (mkNatLit 0))).isSome then pure (mem'.cells, K', noElements e.type) else
      refuse s "it copies elements over a part of another vector, which is not supported yet"
  let offsets := mkApp (mkConst ``byteOffsets) e.layout
  let dense ← mkAppM ``BEq.beq #[offsets, mkApp (mkConst ``List.range) mem.size]
  let dense := (← kw dense).isConstOf ``Bool.true
  unless dense do
    unless (← kw (mkApp (mkConst ``refOffsets) e.layout)).isAppOf ``List.nil do return none
    let dest := mkApp3 (mkConst ``memoryRegion) cfg mem'.a mem'.md
    unless (← kw (mkApp (mkConst ``Region.filled) dest)).isConstOf ``Bool.false do return none
  let need (what : String) (p : Expr) : M Expr := do
    let some h ← prove? known p | refuse s m!"it copies elements between vectors in a way that is not supported yet ({what})"
    return h
  trace[julia.run] "memmove of {bytes.appArg!} bytes from {K} to {K'}: {(← natural? (known.map (·.2.2) ++ (← standing)) bytes.appArg!).map (·.1)}"
  let some k ← count? mem.size bytes.appArg! | refuse s "it copies an unknown number of bytes between vectors"
  let whole := (isNone ys || (!dense && mem.a == mem'.a)) && (← prove? known (mkNatEq k (sizeOf xs))).isSome &&
    (← prove? known (mkNatEq K off)).isSome
  unless dense || whole do return none
  let given := [(`w, w), (`heap, heap), (`cfg, cfg), (`E, e.type), (`C, e.coding), (`l, e.layout), (`val, e.val), (`a, mem.a), (`a', mem'.a), (`k, k), (`off, off), (`off', off'),
    (`K, K), (`K', K'), (`o, mem.o), (`o', mem'.o), (`md, mem.md), (`md', mem'.md), (`c, c), (`c', c'), (`xs, xs), (`t, source.getArg! 0), (`t', to.getArg! 0), (`t₃, bytes.getArg! 0),
    (`ret, returnType), (`p, source.appArg!), (`p', to.appArg!), (`m, bytes.getArg! 1), (`n, bytes.appArg!),
    (`S, e.stores), (`h, ← mem.sized heap known), (`h', ← mem'.sized heap known), (`hp, ← fitCells w mem.size mem.layout c e),
    (`hin, ← need "outside its memory" (mkNatLE (mkNatAdd K k) mem.length)), (`hin', ← need "outside its memory" (mkNatLE (mkNatAdd K' k) mem'.length)),
    (`hk, ← need "none" (mkNatLT (mkNatLit 0) k)), (`hn, ← need "parts of elements" (mkNatEq (mkApp2 (mkConst ``BitVec.toNat) (bytes.getArg! 1) bytes.appArg!) (mkNatMul mem.size k))),
    (`r, ← applyTo ``Reachable.mk [(`w, w), (`a, mem.a)]), (`r', ← applyTo ``Reachable.mk [(`w, w), (`a, mem'.a)])]
  let (c', off', overwrite?, given) ← if dense then do
      let storesAt := mkAppN (mkConst ``Coding.Stores.toStoresAt) #[e.type, e.coding, w, e.layout, e.val, e.stores]
      let full ← applyTo ``Coding.StoresAt.full [(`w, w), (`E, e.type), (`C, e.coding), (`l, e.layout), (`val, e.val), (`S, storesAt)]
      pure (c', off', overwrite?, (`hf, full) :: (`hp', ← fitCells w mem.size mem.layout c' e) :: given)
    else do
      let bg := mkAppN (mkConst ``copiedCells) #[cfg, mem.a, mem.md, mem'.md, mkNatMul mem.size off, mkNatMul mem.size K', mkNatMul mem.size k]
      pure (bg, K', none, (`hd, ← fitCells w mem.size mem.layout mem'.cells e) :: given)
  let (contents, h) ← if whole then do
      let h ← applyTo (if dense then ``memmove_all else ``memmove_padded) (given ++ [(`hi, ← need "size" (mkNatEq k (sizeOf xs))), (`hK, ← need "start" (mkNatEq K off)), (`hK', ← need "start" (mkNatEq K' off'))])
      pure (xs, h)
    else do
      let some i := positionFrom? off K | refuse s "it copies elements from before the start of an array"
      let h ← applyTo ``memmove_append (given ++ [(`ys, ys), (`i, i), (`hi, ← need "behind the last element" (mkNatLE (mkNatAdd i k) (sizeOf xs))),
        (`hK, ← need "start" (mkNatEq K (mkNatAdd off i))), (`hK', ← need "not at the end of the other vector" (mkNatEq K' (mkNatAdd off' (sizeOf ys))))])
      let part := mkApp4 (mkConst ``Array.extract [0]) e.type xs i (mkNatAdd i k)
      pure (← mkAppM ``HAppend.hAppend #[ys, part], h)
  let heap' := mem'.store heap e c' off' contents
  let v := mkApp3 (mkConst ``Val.pointer) returnType (to.getArg! 1) to.appArg!
  let hf ← applyTo ``foreign_memmove [(`w, w), (`heap, heap), (`cfg, cfg), (`bindings, st[9]!), (`ret, returnType), (`args, args), (`v, v), (`heap', heap'), (`h, h)]
  let rewrite? ← overwrite?.mapM fun (base, start, original, j, hj, hk) => do
    let fill := Expr.lam `off (mkConst ``Nat) (mkAppN (mkConst ``Coding.fill) #[e.type, e.coding, c', .bvar 0, contents]) .default
    let given := [(`E, e.type), (`C, e.coding), (`w, w), (`l, e.layout), (`val, e.val), (`S, e.stores), (`c, base), (`off, start),
      (`j, j), (`xs, original), (`hj, hj)]
    let h ← match positionFrom? off K with
      | some i => if whole then applyTo ``Coding.fill_overwrite (given ++ [(`part, contents)]) else
          applyTo ``Coding.fill_splice (given ++ [(`i, i), (`k, k), (`ys, xs), (`hi, ← need "behind the last element" (mkNatLE (mkNatAdd i k) (sizeOf xs)))])
      | none => applyTo ``Coding.fill_overwrite (given ++ [(`part, contents)])
    -- A copy inside a vector keeps its size. Later steps need not find that in the sizes of the parts.
    let size? ← do
      let some (_, _, _, _, new) := (← inferType h).eq?.bind fun (_, _, cells) => fillParts? cells | pure none
      let same := mkNatEq (sizeOf new) (sizeOf original)
      pure ((← prove? known same).map (same, true, ·))
    return ((mem'.a, ← mkEqTrans (← mkCongrArg fill hk) h), size?)
  some <$> finish ((rewrite?.bind (·.2)).toList ++ known) path v heap' hf (rewrite?.map (·.1))
where
  /-- The number of elements of `size` bytes in `b` bytes. -/
  count? (size b : Expr) : M (Option Expr) := do
    let facts := known.map (·.2.2) ++ (← standing)
    let some (n, _, _) ← natural? facts b | return none
    if let some n := n.nat? then
      let some size := size.nat? | return none
      return some (mkNatLit (n / size))
    match n.getAppFnArgs with
    | (``HMul.hMul, #[_, _, _, _, x, y]) => return if x == size then some y else if y == size then some x else none
    | _ => return if size == mkNatLit 1 then some n else none

/-- Run `k` for every `x : ty` and a proof of `x = value`. What it finds is put in terms of `value` again. -/
def withName (key name : Name) (ty value : Expr) (k : Expr → Expr → M Res) : M Res :=
  withVariable (.app (mkConst key) value) name ty fun x => do withVariable (mkConst `named) standsFor (← mkEq x value) fun hx => do
    let r ← k x hx
    let put (e : Expr) : Expr := e.replaceFVar x value
    let subst (v : LoopShape) := { v with init := v.init.map (·.map put) }
    modify fun s => { s with found := s.found.map fun i =>
      { toLoopShape := subst i.toLoopShape, variants := i.variants.map subst } }
    return { r with out := put r.out, proof := mkApp2 (← mkLambdaFVars #[x, hx] r.proof) value (← mkEqRefl value) }

/-- Go on with a name for each string and each symbol of an unknown element in the value `v`: the evaluation stops at a name.
`k` gets the value and a proof that it is `v`. -/
def withTexts (v : Expr) (k : Expr → Expr → M Res) : M Res := do
  let texts ← subterms v fun e => match e with
    | .proj ``SomeString 0 _ | .proj ``SomeSymbol 0 _ => true
    | _ => false
  let rec go (texts : List Expr) (v' hv : Expr) : M Res := do
    let .proj kind _ text :: rest := texts | k v' hv
    if text.isFVar then return ← go rest v' hv
    let world := (← read).world
    let ty := if kind == ``SomeString then mkConst kind else mkApp (mkConst kind) world
    withName `text `s ty text fun x hx => do
      let F ← withLocalDeclD `s ty fun y => mkLambdaFVars #[y] (v'.replace fun e => if e == text then some y else none)
      let equal := mkAppN (mkConst ``congrArg [1,1]) #[ty, mkConst ``Val, text, x, F, ← mkEqSymm hx]
      let next := F.beta #[x]
      go rest next (transE (mkConst ``Val) v v' next hv equal)
  go texts.toList v (rflE (mkConst ``Val) v)

/-- Split on the active member before reducing the next interpreter step. -/
partial def withUnionMembers (m : Goal) (s v : Expr) (known : Known) (path : Path)
    (k : Known → Path → Expr → Expr → M Res) : M Res := do
  let some choice := v.find? (·.isAppOfArity ``choiceVal 5)
    | return ← withTexts v (k known path)
  let #[_, _, f, g, x] := choice.getAppArgs | throwError "invalid union element"
  let q ← mkEq (← mkAppM ``choiceTag #[x]) (mkConst ``Bool.true)
  let branch (name : Name) (known : Known) (path : Path) (h : Expr) := do
    let eq ← mkAppM name #[f, g, x, h]
    let F ← withLocalDeclD `value (mkConst ``Val) fun y => mkLambdaFVars #[y] (v.replace fun e => if e == choice then some y else none)
    let y ← Core.betaReduce (← inferType eq).appArg!
    withUnionMembers m s (F.beta #[y]) known path fun known path z hz => do
      k known path z (← mkEqTrans (← mkCongrArg F eq) hz)
  decideOr m s q known path (branch ``choiceVal_left) (branch ``choiceVal_right)

/-- Stop: where the element of a vector is that the state `s` asks for cannot be followed. -/
def lost (m : Goal) (s : Expr) : M α :=
  if m.loops.isEmpty then
    refuse s "it reads or writes a vector at a place that cannot be followed yet, for example after a second `push!`" else
    refuse s "a loop changes a vector in a way that is not supported yet, such as `push!` or `pop!` on a vector that the loop also reads. Use a \
      comprehension, `map` or `filter`, or make the vector with its final length before the loop"

/-- The known objects of a heap, its tail, and the objects made since the last state with a view. -/
partial def heapParts? (heap : Expr) : Option (Array Expr × Expr × Array Expr) :=
  match heap.getAppFnArgs with
  | (``Array.push, #[_, before, o]) => (heapParts? before).map fun (known, tail, news) => (known, tail, news.push o)
  | _ => (heapList? heap).map fun (known, tail) => (known.toArray, tail, #[])

/-- The view of the state `s`, if it has one. -/
def innerView? (cfg : Cfg) (s : Expr) : Option InnerView := do
  guard !cfg.views.isEmpty
  let (_, tail, _) ← heapParts? (s.getArg! 2)
  cfg.views.find? (·.tail == tail)

/-- An operation on a memory of unknown length, or `Memory{T}(undef, n)` for an unknown `n`: go on with `next` from what
it returns, once for each way to decide about its index. `none` if `op` is something else. -/
def vectorStep? (m : Goal) (s op args : Expr) (known : Known) (path : Path) (next : Known → Path → Expr → Expr → M Res) :
    M (Option Res) := do
  let some (_, xs) := args.listLit? | return none
  let st := s.getAppArgs
  let (w, cfg, heap, bindings) := (st[0]!, st[1]!, st[2]!, st[9]!)
  let call := builtinE s op args
  -- The size of the heap is not known where elements have objects.
  let actionNf (r : Expr) : M (Expr × Option Expr) := do
    let unknownParts := (innerView? (← read) s).isSome
    withTheReader Cfg (fun c => { c with unknownParts := c.unknownParts || unknownParts }) ((nf actionTy r).run none)
  -- What the kernel makes of the right side of the theorem `h` about `call`.
  let evaluated (h : Expr) (known : Known) (path : Path) : M Res := do
    let some (_, _, r) := (← instantiateMVars (← inferType h)).eq? | throwError "not an equation"
    let (r, stuck) ← actionNf r
    if stuck.isSome then throwError "the result of an operation on a vector is not known:{indentExpr r}"
    next known path r (asProof (eqE actionTy call r) h)
  let around := [(`w, w), (`heap, heap), (`cfg, cfg), (`bindings, bindings)]
  let loaded (v h : Expr) (known : Known) (path : Path) := withUnionMembers m s v known path fun known path v' hv => do
    let F ← withLocalDeclD `v (mkConst ``Val) fun v => mkLambdaFVars #[v] (valueAction v heap)
    let equal := mkAppN (mkConst ``congrArg [1,1]) #[mkConst ``Val, actionTy, v, v', F, hv]
    let (r, stuck) ← actionNf (valueAction v' heap)
    if stuck.isSome then throwError "an element of a vector is not known:{indentExpr r}"
    next known path r (transE actionTy call (valueAction v heap) r (asProof (eqE actionTy call (valueAction v heap)) h) equal)
  let isTrue (bc : Expr) : Option Bool := do
    let b ← loadedBool? (← if bc.isAppOfArity ``Val.bits 3 then some bc.appArg! else none)
    if b.isConstOf ``Bool.true then some true else if b.isConstOf ``Bool.false then some false else none
  let searchStep? (ptr rhs : Expr) : M (Option Res) := do
    let (``Val.pointer, #[t, obj, offset]) := ptr.getAppFnArgs | return none
    let (``JType.dt, #[_, ps]) := t.getAppFnArgs | return none
    unless ps.isAppOf ``List.nil do return none
    let (``Allocation.object, #[a]) := obj.getAppFnArgs | return none
    let some mem := memoryAt? heap a | return none
    let (``Layout.bits, #[tag, width]) := mem.layout.getAppFnArgs | return none
    unless mem.size == mkNatLit 1 && width == mkNatLit 8 do return none
    let same (x y : Expr) : M Bool := do
      return (Kernel.isDefEq (← evaluationEnv) (← getLCtx) x y) matches .ok true
    for (q, sign, h) in known do
      unless sign do continue
      let (``SearchHit, #[p, start, d, len]) := q.getAppFnArgs | continue
      unless (← same p offset) && (← same len mem.length) do continue
      let given := around ++ [(`a, a), (`o, mem.o), (`md, mem.md), (`tag, tag), (`t, t),
        (`p, p), (`start, start), (`d, d), (`hit, h)]
      if op.isConstOf ``Builtin.«===» then
        let (``Val.bits, #[s, n, bits]) := rhs.getAppFnArgs | continue
        unless s == t && (n.nat? <|> n.rawNatLit?) == some 64 && (← same bits (mkApp2 (mkConst ``BitVec.ofNat) n (mkNatLit 0))) do continue
        let h ← applyTo ``identical_searchNull given
        let proved ← applyTo ``builtin_identical (around ++ [(`a, ptr), (`b, rhs), (`r, mkConst ``Bool.false), (`h, h)])
        return some (← evaluated proved known path)
      let (``Val.pointer, #[s, obj', base]) := rhs.getAppFnArgs | continue
      unless s == t && obj == obj' && (← same start base) do continue
      return some (← evaluated (← applyTo ``builtin_searchDifference given) known path)
    return none
  -- A number of the type `target` from the bytes of `mem`, through a pointer to its byte `j`.
  let wordLoad? (target : Expr) (mem : MemoryAt) (e : Elements) (j : Expr) : M (Option Res) := do
    let [ptr, idx, align] := xs | return none
    let (``Coding.fill, #[_, C, c, off, contents]) := mem.cells.getAppFnArgs | return none
    unless C == mkApp2 (mkConst ``bitsCoding) (mkNatLit 8) (mkNatLit 1) do return none
    let strideTy := mkApp (mkConst ``Result) (prodTy [mkConst ``Nat, mkConst ``Nat, mkConst ``Layout])
    let stride ← normalForm w strideTy (mkApp3 (mkConst ``pointerStride) w (mkStrLit "pointerref") target)
    let (``Result.ok, #[_, sizes]) := stride.getAppFnArgs | return none
    let (``Prod.mk, #[_, _, k, rest]) := sizes.getAppFnArgs | return none
    let (``Prod.mk, #[_, _, stride, layout]) := rest.getAppFnArgs | return none
    let (``Layout.bits, #[_, n]) := layout.getAppFnArgs | return none
    unless (← normalForm w (mkConst ``Bool) (mkApp2 (mkConst ``isPointerType) w target)).isConstOf ``Bool.false do return none
    let (b, align) := (idx.appArg!, align)
    let word (i : Expr) := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) i
    let (y, hy) := match j.getAppFnArgs with
      | (``BitVec.toNat, #[_, y]) => (y, mkApp2 (mkConst ``ofNat_toNat_self) (mkNatLit 64) y)
      | _ => (word j, rflE (mkApp (mkConst ``BitVec) (mkNatLit 64)) (word j))
    -- The distance `d` from the first element, and the one-based position.
    let (d, hd) ← if j == off then pure (word (mkNatLit 0), mkApp (mkConst ``distance_start) (word off))
      else if off == mkNatLit 0 then pure (y, mkApp (mkConst ``distance_all) y)
      else if y.isAppOfArity ``HAdd.hAdd 6 && y.getArg! 4 == word off then pure (y.appArg!, mkApp2 (mkConst ``distance_sum) y.appArg! (word off))
      else pure (← mkAppM ``HSub.hSub #[y, word off], mkApp2 (mkConst ``distance_any) y (word off))
    let mut rules : SimpTheorems := {}
    for n in [``BitVec.sub_self, ``BitVec.zero_mul, ``BitVec.mul_one, ``BitVec.add_zero, ``BitVec.zero_add, ``BitVec.sub_add_cancel] do
      rules ← rules.addConst n
    let raw ← payload ((← getConstInfo ``wordStart).value!.beta #[d, b, word stride])
    let (r, _) ← simp raw (← Simp.mkContext (simpTheorems := #[rules]))
    let position ← payload r.expr
    let hb ← mkEqSymm (← r.getProof' raw)
    let size := mkApp2 (mkConst ``Array.size [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) contents
    let inside := mkAnd (mkIntLE (mkIntLit 1) (toIntE position)) (mkIntLE (mkIntAdd (toIntE position) (natToInt k)) (mkIntAdd (natToInt size) (mkIntLit 1)))
    some <$> decideOr m s inside known path (fun known path h => do
        let need (p : Expr) : M Expr := do
          let some h ← prove? known p | refuse s m!"it cannot establish the pointer position: {p}"
          return h
        let small ← if off == mkNatLit 0 then pure (mkApp (mkConst ``position_small) position)
          else need (mkNatLE (mkNatAdd off (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) position)) (mkNatLit (2 ^ 64)))
        let at_ ← applyTo ``wordPosition [(`p, ptr.appArg!), (`idx, b), (`y, y), (`b, position), (`stride, stride), (`k, k), (`off, off), (`size, size),
          (`d, d), (`hy, hy), (`hd, hd), (`hb, hb), (`inside, h), (`hs, small)]
        let i := mkApp (mkConst ``Import.index) position
        let some (hoff, hi) := (← inferType at_).and? | throwError "not a position"
        let ity := idx.getArg! 0
        evaluated (← applyTo ``builtin_wordLoad (around ++ [(`a, mem.a), (`o, mem.o), (`md, mem.md), (`c, c), (`off, off), (`i, i), (`xs, contents),
          (`t, ptr.getArg! 0), (`it, ity), (`ety, target), (`p, ptr.appArg!), (`idx, b), (`align, align), (`alignment, align.appArg!),
          (`tag, mem.tag), (`k, k), (`n, n), (`stride, stride), (`hfit, ← fitCells w mem.size mem.layout c e),
          (`r, ← applyTo ``Reachable.mk [(`w, w), (`a, mem.a)]), (`hoff, mkApp3 (mkConst ``And.left) hoff hi at_), (`hi, mkApp3 (mkConst ``And.right) hoff hi at_),
          (`hl, ← need (mkNatLE (mkNatAdd (mkNatAdd off i) k) mem.length))])) known path)
      (fun _ _ _ => refuse s "it reads bytes outside the initialized elements of a memory")
  match op.constName!, xs with
  | ``Builtin.sub_int, [ptr, rhs] => searchStep? ptr rhs
  | ``Builtin.add_ptr, [ptr, delta] | ``Builtin.sub_ptr, [ptr, delta] =>
    let (``Val.pointer, #[t, obj, offset]) := ptr.getAppFnArgs | return none
    let (``Allocation.object, #[a]) := obj.getAppFnArgs | return none
    let (``Offset.mk, #[stride, j]) := offset.getAppFnArgs | return none
    let (``Val.bits, #[it, width, y]) := delta.getAppFnArgs | return none
    let (``JType.dt, #[_, ps]) := t.getAppFnArgs | return none
    let some (_, [tag]) := ps.listLit? | return none
    unless stride == mkNatLit 1 && width == mkNatLit 64 && tag.isAppOf ``TParam.ty &&
        (← isJuliaType w it ``WellKnown.uint64) && (← isJuliaType w t ``WellKnown.ptr) do return none
    let subtract := op.isConstOf ``Builtin.sub_ptr
    let given := around ++ [(`a, a), (`t, t), (`it, it), (`ety, tag.appArg!), (`y, y)]
    if !subtract && j == mkNatLit 0 then
      return some (← evaluated (← applyTo ``builtin_pointerAdd_zero given) known path)
    let (``BitVec.toNat, #[_, x]) := j.getAppFnArgs | do
      if subtract || closed j then return none
      let some hj ← prove? known (mkNatLT j (mkNatLit (2 ^ 64))) | return none
      return some (← evaluated (← applyTo ``builtin_pointerAdd_nat (given ++ [(`j, j), (`hj, hj)])) known path)
    let theoremName := if subtract then ``builtin_pointerSub else ``builtin_pointerAdd
    some <$> evaluated (← applyTo theoremName (given ++ [(`x, x)])) known path
  | ``Builtin.pointerref, [ptr, idx, align] =>
    trace[julia.run] "pointer load with {ptr} {idx}"
    let (``Val.pointer, #[t, place, offset]) := ptr.getAppFnArgs | return none
    let (``Allocation.object, #[a]) := place.getAppFnArgs | return none
    let some mem := unknownMemory? heap a | return none
    let some j := mem.position? offset |
      stop s "it reads through a pointer after byte arithmetic that cannot be expressed as an element index"
    let (``Coding.fill, #[E, C, c, off, contents]) := mem.cells.getAppFnArgs | return none
    let (``Val.bits, #[it, _, b]) := idx.getAppFnArgs | return none
    let (``Val.bits, #[_, _, alignment]) := align.getAppFnArgs | return none
    let some e ← mem.elements? w | return none
    let (``JType.dt, #[_, params]) := t.getAppFnArgs | return none
    let some (_, [arg]) := params.listLit? | return none
    unless arg.isAppOf ``TParam.ty && arg.appArg! == mem.tag do
      if arg.isAppOf ``TParam.ty then if let some r ← wordLoad? arg.appArg! mem e j then return some r
      stop s "it reads through a pointer to a different type than the elements stored in the array"
    let at_ := mkIntAdd (natToInt j) (mkIntSub (toIntE b) (mkIntLit 1))
    let size := mkApp2 (mkConst ``Array.size [0]) E contents
    let here := mem.size == mkNatLit 1 && (← getBitVecValue? b).any (fun v => v.2.toNat == 1)
    let byte ← if here then payload (← mkAppM ``HMod.hMod #[j, mkNatLit (2 ^ 64)]) else pure j
    let oneBased ← if here && off == mkNatLit 0 && j.isAppOf ``BitVec.toNat then do
        let (``HSub.hSub, #[_, _, _, _, x, y]) := j.appArg!.getAppFnArgs | pure none
        pure (if (← getBitVecValue? y).any (fun v => v.2.toNat == 1) then some x else none)
      else pure none
    let pos := if let some x := oneBased then toIntE x else if j == off then toIntE b else
      mkIntSub (mkIntAdd (natToInt j) (toIntE b)) (natToInt off)
    let inside := if here && oneBased.isNone then mkAnd (mkNatLE off byte) (mkNatLT byte (addNat off size))
      else mkAnd (mkIntLE (mkIntLit 1) pos) (mkIntLE pos (natToInt size))
    let load (known : Known) (path : Path) (_ : Expr) : M Res := do
      let i ← if let some x := oneBased then pure (mkApp (mkConst ``Import.index) x)
        else if here then pure (if off == mkNatLit 0 then byte else mkNatSub byte off)
        else if j == off then payload (mkApp (mkConst ``Import.index) b)
        else payload (mkApp (mkConst ``Int.toNat) (mkIntSub at_ (natToInt off)))
      let K := addNat off i
      let need (p : Expr) : M Expr := do
        let some h ← prove? known p | refuse s m!"it cannot establish the pointer position: {p}"
        return h
      let hk ← if let some x := oneBased then
          pure (mkApp2 (mkConst ``byteIndex) x (← need (mkIntLE (mkIntLit 1) pos)))
        else need (mkNatEq (if here then byte else K) (mkNatAdd off i))
      let given := around ++ [(`E, E), (`C, C), (`inst, e.inhabited), (`l, mem.layout), (`val, e.val),
        (`a, mem.a), (`o, mem.o), (`md, mem.md), (`c, c), (`off, off), (`xs, contents), (`i, i), (`K, K),
        (`t, t), (`it, it), (`ety, mem.tag), (`p, ptr.appArg!), (`idx, b), (`align, align), (`alignment, alignment),
        (`size, mem.size), (`stride, mem.size), (`S, e.stores), (`hfit, ← fitCells w mem.size mem.layout c e),
        (`r, ← applyTo ``Reachable.mk [(`w, w), (`a, mem.a)]), (`hi, ← need (mkNatLT i size)),
        (`hk, hk), (`hin, ← need (mkNatLT (if here then mkNatAdd off i else K) mem.length))]
      let h ← if here then applyTo ``builtin_pointerLoad_here given else
        applyTo ``builtin_pointerLoad_index (given ++ [(`hoff, ← need (mkIntEq at_ (natToInt K))),
          (`hlt, ← need (mkNatLT (mkNatMul mem.size K) (mkNatLit (2 ^ 64))))])
      evaluated h known path
    some <$> decideOr m s inside known path load (fun _ _ _ => refuse s "it reads outside the initialized elements of a memory")
  | ``Builtin.memoryrefnew, [base, index, bc] =>
    let (``Val.bits, #[indexType, _, i]) := index.getAppFnArgs | return none
    let (``JType.dt, #[k, _]) := indexType.getAppFnArgs | return none
    let some checked := isTrue bc | return none
    -- A reference to an element, or the memory itself.
    let ref? := match base.getAppFnArgs with
      | (``Val.struct_, #[tag, fields]) => match fields.listLit? with
        | some (_, [p, target]) => some (tag, p, target)
        | _ => none
      | _ => none
    let target := (ref?.map (·.2.2)).getD base
    unless target.isAppOfArity ``Val.obj 1 do return none
    let some mem := unknownMemory? heap target.appArg! | return none
    let some j := (match ref? with | some (_, p, _) => mem.position? p.appArg! | none => some (mkNatLit 0)) | return none
    let j' := if ref?.isSome then mkIntAdd (natToInt j) (toIntE i) else toIntE i
    let at_ := if j == mkNatLit 0 then toIntE i else j'
    let inRange := mkAnd (mkIntLE (mkIntLit 1) at_) (mkIntLE at_ (natToInt mem.length))
    let common (known : Known) : M (List (Name × Expr)) := do
      let given := around ++ [(`a, mem.a), (`size, mem.width), (`o, mem.o), (`md, mem.md), (`k, k), (`i, i), (`bc, bc), (`h, ← mem.sized heap known)]
      let (``JType.dt, #[n, ps]) := (match ref? with | some (tag, _, _) => tag | none => mem.o.getArg! 0).getAppFnArgs | throwError "a memory without a type"
      let given := given ++ [(`n, n), (`ps, ps)]
      let some (_, p, _) := ref? | return given
      let given := given ++ [(`t, p.getArg! 0), (`p, p.appArg!), (`j, j)]
      if !mem.indexed then return given
      let some hj ← prove? known (mkNatLE j mem.length) | pathError "a union index beyond its memory"
      return (`hj, hj) :: given
    let result (known : Known) (path : Path) (name : Name) (given : List (Name × Expr)) : M Res := do
      let name := if mem.indexed then `J2L.Import.Indexed ++ Name.mkSimple name.getString! else name
      let h ← applyTo name ((← common known) ++ given)
      evaluated (← applyTo ``builtin_refNew (around ++ [(`args, args), (`r, (← inferType h).appArg!), (`h, h)])) known path
    -- A reference relative to the first element has a visible index even when
    -- the capacity and the starting offset of the memory are hidden.
    let physical (known : Known) (path : Path) : M Res := decideOr m s inRange known path
      (fun known path _ => do
        let position ← if (← prove? known (mkIntLE (mkIntLit 1) (toIntE i))).isSome
          then pure (addNat j (← payload (mkApp (mkConst ``Import.index) i)))
          else pure (mkApp (mkConst ``Int.toNat) (mkIntSub j' (mkIntLit 1)))
        let position ← payload position
        let some hK ← prove? known (mkIntEq (natToInt position) (mkIntSub j' (mkIntLit 1))) | lost m s
        let some hlt ← prove? known (mkNatLT position mem.length) | lost m s
        result known path (if ref?.isSome then ``refNew_ref else ``refNew_memory) [(`checked, toExpr checked), (`K, position), (`hK, hK), (`hlt, hlt)])
      (fun known path _ => do
        if checked then
          let some hK ← prove? known (neg (mkAnd (mkIntLE (mkIntLit 1) j') (mkIntLE j' (natToInt mem.length)))) | pathError "an index that is not certain"
          if ref?.isNone then return ← result known path ``refNew_memory_out [(`hK, hK)]
          let some hj ← prove? known (mkNatLE j mem.length) | pathError "a reference behind its memory"
          return ← result known path ``refNew_ref_out [(`hK, hK), (`hj, hj)]
        if let some r ← impossible? known then return r
        refuse s "it reads or writes an element without checking the index, which can be out of range")
    if let some (E, _, _, off, xs) := fillParts? mem.cells then
      if j == off then
        let size := mkApp2 (mkConst ``Array.size [0]) E xs
        let logical := mkAnd (mkIntLE (mkIntLit 1) (toIntE i)) (mkIntLE (toIntE i) (natToInt size))
        let go := fun known path (_ : Expr) => do
          let r ← physical known path
          -- A callee can lose the caller's bound on the index. If the result
          -- still depends on storage, prove the step in the caller instead.
          if m.over.isSome && r.out.isAppOf ``ite && r.out.getArg! 1 == inRange then
            throwError "the caller must establish that a reference lies inside its memory"
          return r
        return some (← decideOr m s logical known path go go)
    some <$> physical known path
  | ``Builtin.«===», [x, y] =>
    if x != y && x.isAppOfArity ``Val.obj 1 && y.isAppOfArity ``Val.obj 1 then
      let some a := memoryAt? heap x.appArg! | return none
      let some b := memoryAt? heap y.appArg! | return none
      if closed a.length && closed b.length then return none
      let empty (m : MemoryAt) := mkNatEq m.length (mkNatLit 0)
      let result (both : Bool) (known : Known) (path : Path) (h : Expr) : M Res := do
        let h ← mkAppM (if both then ``decide_eq_true else ``decide_eq_false) #[h]
        let eq ← applyTo ``identical_memory (around ++ [(`a, a.a), (`b, b.a), (`o, a.o), (`o', b.o), (`md, a.md), (`md', b.md),
          (`ps, (a.o.getArg! 0).appArg!), (`ps', (b.o.getArg! 0).appArg!), (`both, toExpr both), (`h, h)])
        let r := (← inferType eq).appArg!.appArg!
        evaluated (← applyTo ``builtin_identical (around ++ [(`a, x), (`b, y), (`r, r), (`h, eq)])) known path
      return some (← decideOr m s (mkAnd (empty a) (empty b)) known path (result true) (result false))
    if x.isAppOf ``Val.pointer then return ← searchStep? x y
    unless x == y do return none
    let (``Val.struct_, #[tag, fields]) := x.getAppFnArgs | return none
    let some (_, [p, target]) := fields.listLit? | return none
    unless p.isAppOfArity ``Val.pointer 3 && target.isAppOfArity ``Val.obj 1 do return none
    let some mem := unknownMemory? heap target.appArg! | return none
    let some j := mem.position? p.appArg! | return none
    let some hj ← prove? known (mkNatLE j mem.length) | pathError "a reference behind its memory"
    let h ← applyTo ``identical_ref (around ++ [(`a, mem.a), (`size, mem.size), (`j, j), (`o, mem.o), (`md, mem.md), (`tag, tag), (`t, p.getArg! 0),
      (`h, ← mem.sized heap known), (`hj, hj)])
    some <$> evaluated (← applyTo ``builtin_identical (around ++ [(`a, x), (`b, y), (`r, mkConst ``Bool.true), (`h, h)])) known path
  | ``Builtin.memoryrefoffset, [ref] =>
    let (``Val.struct_, #[tag, fields]) := ref.getAppFnArgs | return none
    let some (_, [p, target]) := fields.listLit? | return none
    let some mem := unknownMemory? heap target.appArg! | return none
    let some j := mem.position? p.appArg! | return none
    let extra ← if mem.indexed then do
        let some hj ← prove? known (mkNatLE j mem.length) | pathError "a union index beyond its memory"
        pure [(`hj, hj)]
      else pure []
    let h ← applyTo (if mem.indexed then ``Indexed.refOffset else ``refOffset) (around ++ extra ++ [(`a, mem.a), (`size, mem.width), (`o, mem.o), (`md, mem.md), (`n, tag.getArg! 0), (`ps, tag.getArg! 1),
      (`t, p.getArg! 0), (`p, p.appArg!), (`j, j), (`h, ← mem.sized heap known)])
    some <$> evaluated (← applyTo ``builtin_refOffset (around ++ [(`ref, ref), (`r, (← inferType h).appArg!), (`h, h)])) known path
  | ``Builtin.memoryrefget, ref :: rest | ``Builtin.memoryrefset!, ref :: rest =>
    let (``Val.struct_, #[tag, fields]) := ref.getAppFnArgs | return none
    let some (_, [p, target]) := fields.listLit? | return none
    unless target.isAppOfArity ``Val.obj 1 do return none
    let some mem := unknownMemory? heap target.appArg! | return none
    if let (``refCells, #[E, val, slots]) := mem.cells.getAppFnArgs then
      let (x?, order, bc) ← match rest with
        | [order, bc] => pure (none, order, bc)
        | [x, order, bc] => pure (some x, order, bc)
        | _ => return none
      let some checked := isTrue bc | return none
      let some i := mem.position? p.appArg! | return none
      let (``Array.map, #[_, _, _, raw]) := slots.getAppFnArgs | return none
      let symbol := val.isAppOf ``symbolRef
      let data := if symbol then mkApp2 (mkConst ``symbolData) w raw else raw
      let some hi ← prove? known (mkNatLT i (← mkAppM ``Array.size #[data])) | pathError "a reference behind its memory"
      let some inLength ← prove? known (mkNatLT i mem.length) | pathError "a reference behind its memory"
      let given := around ++ [(`E, E), (`a, mem.a), (`o, mem.o), (`md, mem.md), (`val, val), (`xs, slots), (`data, data), (`raw, raw),
        (`n, tag.getArg! 0), (`s, order.appArg!), (`ps, tag.getArg! 1), (`t, p.getArg! 0), (`elemTy, mem.tag), (`p, p.appArg!),
        (`bc, bc), (`checked, toExpr checked), (`i, i)]
      let access ← applyTo ``RefAccess.mk (given ++ [(`sized, ← mem.sized heap known), (`inLength, inLength)])
      if let some x := x? then
        if symbol then return none
        let (``Val.str, #[bytes]) := x.getAppFnArgs | return none
        let some y ← textOf? bytes | return none
        let h ← applyTo ``stringSet (given ++ [(`h, access), (`hi, hi), (`y, y)])
        let h ← applyTo ``builtin_refSet (around ++ [(`ref, ref), (`x, x), (`order, order), (`bc, bc), (`r, (← inferType h).appArg!), (`h, h)])
        let text ← mkSome (mkConst ``String) (mkApp (mkConst ``SomeString.text) y)
        let set := mkApp4 (mkConst ``Array.setIfInBounds [0]) (mkApp (mkConst ``Option [0]) (mkConst ``String)) raw i text
        let cells := mkApp3 mem.cells.getAppFn E val (mkApp slots.appFn! set)
        let md := mkAppN mem.md.getAppFn (mem.md.getAppArgs.set! 3 cells)
        let o := mkAppN mem.o.getAppFn (mem.o.getAppArgs.set! 2 (mkApp (mem.o.getArg! 2).appFn! md))
        let heap' := mkApp heap.appFn! (replaceInList heap.appArg! ((mem.a.nat? <|> mem.a.rawNatLit?).getD 0) o)
        let r := valueAction x heap'
        return some (← next known path r (asProof (eqE actionTy call r) h))
      let slot ← mkAppM ``elem #[data, i]
      let q ← mkEq (← mkAppM ``Option.isSome #[slot]) (mkConst ``Bool.true)
      let branch (present : Bool) (known : Known) (path : Path) (ha : Expr) : M Res := do
        let theorem_ := match symbol, present with
          | false, true => ``stringGet_some
          | false, false => ``stringGet_none
          | true, true => ``symbolGet_some
          | true, false => ``symbolGet_none
        let inst ← if symbol && present then do
          let some e ← mem.elements? w | throwError "a memory with unknown symbols"
          pure e.inhabited
        else pure default
        let h ← applyTo theorem_ (given ++ [(`h, access), (`hi, hi), (`ha, ha), (`inst, inst)])
        let h ← applyTo ``builtin_refGet (around ++ [(`ref, ref), (`order, order), (`bc, bc), (`r, (← inferType h).appArg!), (`h, h)])
        unless present do return ← evaluated h known path
        if symbol then
          let d := mkApp2 (mkConst ``default [1]) (mkApp (mkConst ``SomeSymbol) w) inst
          let sym := mkApp4 (mkConst ``symbolAt) w raw i d
          return ← loaded (mkApp (mkConst ``Val.sym) (.proj ``SomeSymbol 0 sym)) h known path
        let text ← mkAppM ``Prod.snd #[mkApp (mkConst ``stringSlot) slot]
        loaded (mkApp (mkConst ``Val.str) (.proj ``SomeString 0 text)) h known path
      return some (← decideOr m s q known path (branch true) (branch false))
    let some (_, _, c, off, contents) := fillParts? mem.cells | return none
    let some e ← mem.elements? w | return none
    let some K := mem.position? p.appArg! | return none
    -- The elements of a memory without elements can start anywhere.
    let (c, off, contents) ← if isNone contents then pure (c, K, contents) else
      if (positionFrom? off K).isNone && (← prove? known (mkNatEq (mkApp2 (mkConst ``Array.size [0]) e.type contents) (mkNatLit 0))).isSome
      then pure (mem.cells, K, noElements e.type) else pure (c, off, contents)
    let i ← match positionFrom? off K with
      | some i => pure i
      | none =>
        trace[julia.run] "element {K} of a vector that starts at {off}"
        unless (← prove? known (mkNatLE off K)).isSome do refuse s "it reads or writes an element before the start of an array"
        pure (mkNatSub K off)
    let (x?, order, bc) ← match rest with
      | [order, bc] => pure (none, order, bc)
      | [x, order, bc] => pure (some x, order, bc)
      | _ => return none
    let some checked := isTrue bc | return none
    let some inLength ← prove? known (mkNatLT K mem.length) | pathError "a reference behind its memory"
    let some isElement ← prove? known (mkNatEq K (mkNatAdd off i)) | pathError "a reference to no element"
    let (parts, _) ← (nf (mkApp (mkConst ``Result) (mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkConst ``JType))) (mkApp2 (mkConst ``memoryParts) w tag)).run none
    let (``Result.ok, #[_, parts]) := parts.getAppFnArgs | return none
    let given := around ++ [(`E, e.type), (`inst, e.inhabited), (`a, mem.a), (`o, mem.o), (`md, mem.md), (`C, e.coding), (`l, e.layout), (`val, e.val), (`c, c), (`off, off),
      (`xs, contents), (`n, tag.getArg! 0), (`s, order.appArg!), (`ps, tag.getArg! 1), (`t, p.getArg! 0), (`elemTy, parts.appArg!), (`p, p.appArg!), (`bc, bc),
      (`checked, toExpr checked), (`i, i), (`K, K)]
    let given := if mem.indexed then given ++ [(`ts, mem.layout.getArg! 1), (`ls, mem.layout.appArg!)]
      else given ++ [(`storage, storedProof (mem.md.getArg! 0) mem.size mem.layout)]
    let access ← applyTo (if mem.indexed then ``Indexed.Access.mk else ``Access.mk)
      (given ++ [(`sized, ← mem.sized heap known), (`stores, e.stores), (`plain, ← fitCells w mem.size mem.layout c e),
      (`isElement, isElement), (`inLength, inLength)])
    let size := mkApp2 (mkConst ``Array.size [0]) e.type contents
    let inside ← prove? known (mkNatLT i size)
    let some x := x? | do
      let some hi := inside | do
        if let some r ← impossible? known then return some r
        refuse s "it reads memory before anything is written there, such as an array made with `undef`, so its result can be anything"
      let h ← applyTo (if mem.indexed then ``Indexed.refGet else ``refGet) (given ++ [(`h, access), (`hi, hi)])
      let h ← applyTo ``builtin_refGet (around ++ [(`ref, ref), (`order, order), (`bc, bc), (`r, (← inferType h).appArg!), (`h, h)])
      let x := mkApp4 (mkConst ``elem) e.type e.inhabited contents i
      let v := e.val.beta #[x]
      return some (← loaded v h known path)
    let some y ← e.ofVal? w x | return none
    let (name, hi, contents') ← match inside with
      | some hi => pure (``refSet, hi, mkApp4 (mkConst ``Array.setIfInBounds [0]) e.type contents i y)
      | none => do
        let some hi ← prove? known (mkNatEq i size)
          | if let some r ← impossible? known then return some r
            refuse s "it does not fill a new array from the first element to the last, which is not supported yet"
        pure (``refSet_push, hi, mkApp3 (mkConst ``Array.push [0]) e.type contents y)
    let name := if mem.indexed then `J2L.Import.Indexed ++ Name.mkSimple name.getString! else name
    let h ← applyTo name (given ++ [(`h, access), (`hi, hi), (`x, y)])
    let h ← applyTo ``builtin_refSet (around ++ [(`ref, ref), (`x, x), (`order, order), (`bc, bc), (`r, (← inferType h).appArg!), (`h, h)])
    let (mem, c) ← if (← kw (mkApp2 (mkConst ``padding) mem.size mem.layout)).isAppOf ``List.nil then pure (mem, c) else do
      let md := mkAppN mem.md.getAppFn (mem.md.getAppArgs.set! 1 (mkConst ``Bool.false))
      let c := if mem.indexed then c else mkApp4 (mkConst ``Cells.clearPadding) c (mkNatMul mem.size K) mem.size mem.layout
      pure ({ mem with md }, c)
    let r := valueAction x (mem.store heap e c off contents')
    return some (← next known path r (asProof (eqE actionTy call r) h))
  | ``Builtin.memorynew, [type, length] =>
    let (``Val.bits, #[lengthType, _, b]) := length.getAppFnArgs | return none
    if closed b && ((← read).placement.isNone || (m.loops.isEmpty && (← get).heads.isEmpty)) then return none
    let (``Val.type_, #[mtype]) := type.getAppFnArgs | return none
    let (``JType.dt, #[g, ps]) := mtype.getAppFnArgs | return none
    let (``JType.dt, #[k, _]) := lengthType.getAppFnArgs | return none
    let (``Result.ok, #[_, info]) := (← kw (mkApp2 (mkConst ``typeInfo) w mtype)).getAppFnArgs | return none
    let storageTy := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``ElementStorage) (mkConst ``Bool)
    let (storage, _) ← (nf (mkApp (mkConst ``Result) storageTy) (mkApp2 (mkConst ``memoryStorage) w mtype)).run none
    let (``Result.ok, #[_, storage]) := storage.getAppFnArgs | return none
    let st := storage.getArg! 2
    let some (size, layout) := storedAs? st | return none
    let some (_, _ :: tag :: _) := ps.listLit? | return none
    let some e ← cachedElements? w size layout tag.appArg! | return none
    let some n := size.nat? | return none
    if n > 2 ^ 20 then stop s "it allocates elements larger than the supported limit of 1 MiB each"
    let contents := noElements e.type
    -- As the interpreter writes it: another form of the same memory would be another state at the head of a loop.
    let noCells := (← getConstInfo ``emptyMemoryCells).value!
    let len := mkApp (mkConst ``count) (mkApp (mkConst ``Int.toNat) (toIntE b))
    -- Elements without bytes are all the same, so there is nothing to know about the contents.
    let cells := if n == 0 then noCells else if st.isAppOf ``ElementStorage.union then
        mkAppN (mkConst ``Packing.fill) #[e.type, e.coding, len, noCells, mkNatLit 0, contents]
      else mkAppN (mkConst ``Coding.fill) #[e.type, e.coding, noCells, mkNatLit 0, contents]
    let given := around ++ [(`g, g), (`k, k), (`ps, ps), (`b, b), (`info, info), (`st, st), (`size, size), (`zeroinit, storage.appArg!), (`cells, cells)]
    let new ← applyTo ``NewMemory.mk given
    let result (known : Known) (path : Path) (name : Name) (more : List (Name × Expr)) : M Res := do
      let h ← applyTo name (given ++ (`h, new) :: more)
      evaluated (← applyTo ``builtin_memoryNew (around ++ [(`t, type), (`n, length), (`r, (← inferType h).appArg!), (`h, h)])) known path
    let negative := mkIntLT (toIntE b) (mkIntLit 0)
    let empty := mkIntEq (toIntE b) (mkIntLit 0)
    if n == 0 then
      let most := mkIntLit (2 ^ 63 - 2 : Nat)
      return some <| ← decideOr m s negative known path (fun known path h => result known path ``newMemory_noBytes_negative [(`hb, h)])
        fun known path _ => decideOr m s empty known path (fun known path h => result known path ``newMemory_none [(`hb, h)])
        fun known path _ => do
          let some positive ← prove? known (mkIntLT (mkIntLit 0) (toIntE b)) | pathError "a length that is not certain"
          decideOr m s (mkIntLE (toIntE b) most) known path
            (fun known path h => result known path ``newMemory_noBytes [(`hb, positive), (`hs, h)])
            fun known path _ => do
              let some h ← prove? known (mkIntLT most (toIntE b)) | pathError "a length that is not certain"
              result known path ``newMemory_noBytes_invalid [(`hs, h)]
    let bytes := mkNatMul size (mkApp (mkConst ``Int.toNat) (toIntE b))
    let most (k : Nat) := mkIntLE (toIntE b) (mkIntLit (k / n : Nat))
    let certain (known : Known) (p : Expr) : M Expr := do
      let some h ← prove? known p | pathError "a length that is not certain"
      return h
    some <$> decideOr m s negative known path (fun known path h => result known path ``newMemory_negative [(`hb, h)])
      fun known path _ => decideOr m s empty known path (fun known path h => result known path ``newMemory_none [(`hb, h)])
      fun known path _ => decideOr m s (most (2 ^ 63 - 2)) known path
        (fun known path _ => do
          let fits := mkNatLE bytes (mkNatLit (2 ^ 41))
          let allocate (known : Known) (path : Path) (h : Expr) := do
            result known path ``newMemory_some [(`hb, ← certain known (mkIntLT (mkIntLit 0) (toIntE b))), (`hs, h)]
          if let some h ← prove? known fits then return ← allocate known path h
          if ← hasCatch s then
            return ← decideOr m s (most (2 ^ 41)) known path
              (fun known path _ => do allocate known path (← certain known fits))
              (fun _ _ _ => refuse s caughtAllocation)
          let tooLarge ← certain known (mkNatLE bytes (mkNatLit (2 ^ 63 - 2)))
          let noRoom ← withVariable (mkConst `noRoom) `h (neg fits) fun h => do
            let he ← applyTo ``newMemory_exhausted (given ++ [(`h, new), (`hmem, rflE (mkConst ``Bool) (toExpr true)),
              (`hs, ← mkAppM ``Nat.lt_of_not_ge #[h]), (`hs', tooLarge)])
            let hb ← applyTo ``builtin_memoryNew (around ++ [(`t, type), (`n, length), (`r, (← inferType he).appArg!), (`h, he)])
            let gap := mkApp2 (mkConst ``Result.gap) (mkConst ``BuiltinAction) (mkConst ``outOfMemoryGap)
            let (_, step) ← builtinStep s op args gap hb
            mkLambdaFVars #[h] (← mkCongrArg (mkConst ``State.control) step)
          withVariable (mkConst `fits) `h fits fun h => do
            let r ← allocate ((fits, true, h) :: known) path h
            if r.dead then return m.unknown s
            let ok ← mkLambdaFVars #[h] r.proof
            return { r with proof := mkAppN (mkConst ``Does.withMemory) #[m.T, m.E, m.final, m.q, m.heads, s, r.out, fits, ok, noRoom] })
        fun known path _ => do result known path ``newMemory_invalid [(`hs, ← certain known (mkNatLT (mkNatLit (2 ^ 63 - 2)) bytes))]
  | _, _ => return none

/-! ## Loops -/

def forgetCount (s : Expr) : Expr :=
  mkAppN s.getAppFn (s.getAppArgs.set! 7 (mkApp2 (mkConst ``ChoiceCount.mk) (mkNatLit 0) (mkNatLit 0)))

/-- If `e` is the address of an object of an element: this object, as `Inner.lean` knows it. -/
def elementObject? (e : Expr) : Option Expr := do
  let .app (.fvar _) a := e | none
  guard (a.isAppOfArity ``RawObject.at_ 2 || a.isAppOfArity ``RawArray.at_ 2 || a.isAppOfArity ``RawArray.memory 2)
  return a.appArg!

/-- `elementObject?` of `e` replaced by `r`. -/
def withElementObject (e r : Expr) : Expr := mkApp e.appFn! (mkApp e.appArg!.appFn! r)

/-- `e` with each payload replaced by its position, and the payloads. The numbers of choices that a state counts are payloads too,
and so are the length of a memory that is not known, the elements of a vector and what is around them, and strings and symbols that are not known. With `texts`, those that are known too. -/
partial def shapeOf (e : Expr) (texts := false) : StateM (Array Expr) Expr := do
  let payload (p : Expr) : StateM (Array Expr) Expr := do
    let i := (← get).size
    modify (·.push p)
    return .lit (.natVal i)
  if e.isAppOfArity ``Val.str 1 || e.isAppOfArity ``Val.sym 1 then
    if isUnknownText e.appArg! || (texts && closed e) then return mkApp e.appFn! (← payload e.appArg!)
    -- The machine chooses a message from its arguments. Those can be loop variables.
    unless isChosenText e.appArg! do return e
  -- A known enum instance varies over its constructors. Keep the conversion to bits in the shape,
  -- so a reinterpretation of arbitrary bits never acquires that restriction.
  if e.isAppOfArity ``Val.bits 3 && e.appArg!.isAppOfArity ``enumBits 3 then
    return mkApp e.appFn! (mkApp e.appArg!.appFn! (← payload e.appArg!.appArg!))
  if e.isAppOfArity ``Val.bits 3 || e.isAppOfArity ``count 1 || e.isAppOfArity ``Offset.mk 2 then return mkApp e.appFn! (← payload e.appArg!)
  if let (``Packing.fill, #[E, C, len, c, off, xs]) := e.getAppFnArgs then
    return mkAppN e.getAppFn #[E, C, ← shapeOf len texts, ← payload c, ← payload off, ← payload xs]
  if let (``Coding.fill, #[E, C, c, off, xs]) := e.getAppFnArgs then
    return mkAppN e.getAppFn #[E, C, ← payload c, ← payload off, ← payload xs]
  if let (``ChoiceCount.mk, #[calls, nans]) := e.getAppFnArgs then return mkApp2 e.getAppFn (← payload calls) (← payload nans)
  if let some r := elementObject? e then return withElementObject e (← payload r)
  if e.isApp && !e.getAppFn.isConstOf ``JType.dt && !e.getAppFn.isConstOf ``methodBody then
    return mkAppN e.getAppFn (← e.getAppArgs.mapM (shapeOf · texts))
  return e

partial def fillShape (e : Expr) (ps : Array Expr) : Expr :=
  let at_ (p : Expr) : Expr := match p with
    | .lit (.natVal i) => ps[i]!
    | _ => p
  if e.isAppOfArity ``Val.bits 3 && e.appArg!.isAppOfArity ``enumBits 3 then
    mkApp e.appFn! (mkApp e.appArg!.appFn! (at_ e.appArg!.appArg!))
  else if e.isAppOfArity ``Val.bits 3 || e.isAppOfArity ``count 1 || e.isAppOfArity ``Offset.mk 2 ||
      ((e.isAppOfArity ``Val.str 1 || e.isAppOfArity ``Val.sym 1) && !isChosenText e.appArg!) then mkApp e.appFn! (at_ e.appArg!)
  else if e.isAppOfArity ``Packing.fill 6 then
    let args := e.getAppArgs
    mkAppN e.getAppFn (#[args[0]!, args[1]!, fillShape args[2]! ps] ++ (args.extract 3 6).map at_)
  else if e.isAppOfArity ``Coding.fill 5 then
    let args := e.getAppArgs
    mkAppN e.getAppFn (args.extract 0 2 ++ (args.extract 2 5).map at_)
  else if e.isAppOfArity ``ChoiceCount.mk 2 then mkAppN e.getAppFn (e.getAppArgs.map at_)
  else if let some r := elementObject? e then withElementObject e (at_ r)
  else if e.isApp && !e.getAppFn.isConstOf ``JType.dt && !e.getAppFn.isConstOf ``methodBody then
    mkAppN e.getAppFn (e.getAppArgs.map (fillShape · ps))
  else e

/-- The positions of `choices` in the shape of a state. -/
def countPositions? (shape : Expr) : Option (Nat × Nat) := do
  guard (shape.isAppOfArity ``State.mk 10)
  let (.lit (.natVal i), .lit (.natVal j)) := choices shape | none
  return (i, j)

/-- What a position of a shape holds. -/
inductive Position where
  /-- A number of this Julia type and width. -/
  | number (tag width : Expr)
  | enumeration (bits : Expr)
  /-- How many `muladd`s and `memcmp`s ran. -/
  | choiceCount
  /-- How many operations chose a NaN. Only the bits of a later NaN depend on it, so no readable function has it. -/
  | nanCount
  /-- The length of a memory. -/
  | length
  /-- The bytes around the elements of a vector, and the number of the first element. -/
  | around | offset
  /-- The elements of a vector: their Lean type and how the memory stores them. -/
  | contents (type storage : Expr)
  | text | symbol
  /-- An object of an element: `RawObject _` or `RawArray _`. -/
  | object (type : Expr)

/-- What the positions of a shape hold, found in one pass over it. -/
partial def positions (shape : Expr) : Array (Option Position) :=
  ((go shape).run #[]).2
where
  put (p : Expr) (holds : Position) : StateM (Array (Option Position)) Unit := do
    let .lit (.natVal i) := p | return
    modify fun found => (found ++ Array.replicate (i + 1 - found.size) none).set! i (some holds)
  go (e : Expr) : StateM (Array (Option Position)) Unit := do
    unless e.isApp && !e.getAppFn.isConstOf ``JType.dt && !e.getAppFn.isConstOf ``methodBody do return
    if let some r := elementObject? e then
      let address := e.appArg!.appFn!
      return ← put r (.object (mkApp (mkConst address.appFn!.constName!.getPrefix) address.appArg!))
    let args := e.getAppArgs
    match e.getAppFn.constName?, args with
    | some ``Val.bits, #[tag, width, p] =>
      return ← if p.isAppOfArity ``enumBits 3 then put p.appArg! (.enumeration p.appFn!) else put p (.number tag width)
    | some ``count, #[p] => put p .length
    | some ``Offset.mk, #[_, p] => put p .offset
    | some ``Val.str, #[p] => put p .text
    | some ``Val.sym, #[p] => put p .symbol
    | some ``ChoiceCount.mk, #[calls, nans] =>
      put calls .choiceCount
      put nans .nanCount
    | some ``MemoryData.mk, #[storage, _, _, cells, _, _] =>
      if let some (type, _, around, offset, contents) := fillParts? cells then
        put around .around
        put offset .offset
        put contents (.contents type storage)
    | _, _ => pure ()
    args.forM go

def position? (shape : Expr) (i : Nat) : Option Position := ((positions shape)[i]?).join

/-- Julia also keeps the capacity in the first field of a `Memory`. -/
def capacityField (shape : Expr) (i : Nat) : Bool :=
  ((shape.getArg! 2).find? fun o => Id.run do
    unless o.isAppOfArity ``HeapObject.mk 4 && (o.getArg! 2).isAppOf ``Option.some do return false
    let some (_, field :: _) := (o.getArg! 1).appArg!.listLit? | return false
    return field.isAppOf ``Option.some && field.appArg!.isAppOf ``Val.bits && field.appArg!.appArg!.rawNatLit? == some i).isSome

/-- The Julia type of a visible payload, or `count` for hidden storage dimensions. -/
def typeAt (shape : Expr) (i : Nat) : Option Expr := (position? shape i).map fun
  | .number tag _ => if capacityField shape i then mkConst ``count else tag
  | .enumeration bits => bits
  | .choiceCount => mkConst ``Nat
  | .nanCount => mkConst ``ChoiceCount.nans
  | .length | .offset => mkConst ``count
  | .around => mkConst ``Cells
  | .text => mkConst ``SomeString
  | .symbol => mkConst ``SomeSymbol
  | .object type => type
  -- What the elements are, if their type says so.
  | .contents type storage => if type.isAppOf ``As then type else storage

/-- `e`, which uses the variables `xs` of types `tys`, as a function of their tuple. -/
def overTuple (tys : List Expr) (xs : Array Expr) (e : Expr) : MetaM Expr := withLocalDeclD `x (prodTy tys) fun x => do
  mkLambdaFVars #[x] ((← mkLambdaFVars xs e).beta (projections tys x).toArray)

/-- Did the step from `s` to `t` jump backwards inside one frame? -/
def jumpedBack (s t : Expr) : Bool := Id.run do
  let some (f, r) := topFrame? s | return false
  let some (g, r') := topFrame? t | return false
  let some i := f[3]!.nat? <|> f[3]!.rawNatLit? | return false
  let some j := g[3]!.nat? <|> g[3]!.rawNatLit? | return false
  return t.getAppArgs[6]!.isConstOf ``Control.running && s.getAppArgs[6]!.isConstOf ``Control.running &&
    f[0]! == g[0]! && j < i && r == r'

partial def depth (s : Expr) : Nat := go s.getAppArgs[3]! 0
where go (frames : Expr) (n : Nat) : Nat := match frames.getAppFnArgs with
  | (``List.cons, #[_, _, rest]) => go rest (n + 1)
  | _ => n

/-- The entries of a trie in normal form, with their keys, in the order `shapeOf` visits them. -/
partial def trieEntries (t : Expr) (key : Nat → Nat := id) : List (Nat × Expr) :=
  match t.getAppFnArgs with
  | (``IdMap.node, #[_, here, zero, one]) =>
    (match here.getAppFnArgs with | (``Option.some, #[_, v]) => [(key 0, v)] | _ => []) ++
      trieEntries zero (fun k => key (2 * k)) ++ trieEntries one (fun k => key (2 * k + 1))
  | _ => []

/-- The payloads in the top frame's slots, by slot (0-based) and place inside the slot. -/
def slotPayloads (s : Expr) (texts := false) : List ((Nat × Nat) × Expr) := Id.run do
  let some (fr, _) := topFrame? s | return []
  let mut out := []
  for (slot, v) in trieEntries fr[5]! do
    let ps := ((shapeOf v texts).run #[]).2
    for h : j in [0:ps.size] do out := ((slot, j), ps[j]) :: out
  return out.reverse

/-- Position (as `shapeOf` counts) of the first payload in the top frame's slots. -/
def firstSlotPosition (s : Expr) (texts := false) : Nat :=
  let a := s.getAppArgs
  match topFrame? s with
  | some (fr, _) => ((shapeOf a[2]! texts).run #[]).2.size + ((shapeOf (mkAppN (mkConst ``Frame.mk) (fr.extract 0 5)) texts).run #[]).2.size
  | none => 0

/-- A slot's name in the Julia source; `none` for the slots lowering made up. -/
def slotName? (s : Expr) (slot : Nat) : M (Option Name) := do
  let some (fr, _) := topFrame? s | return none
  let names := mkApp (mkConst ``CodeInfo.slotNames) fr[1]!
  let e ← kw (← mkAppM ``GetElem?.getElem? #[names, mkNatLit slot])
  let (``Option.some, #[_, id]) := e.getAppFnArgs | return none
  let e ← kw (← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``World.symbols) (← read).world, id])
  let (``Option.some, #[_, name]) := e.getAppFnArgs | return none
  let .lit (.strVal n) ← whnf name | return none
  return if n.isEmpty || !n.front.isAlpha || n.any (fun c => !(c.isAlphanum || c == '_')) then none else some (Name.mkSimple n)

/-- The name of field `i` of the type `t`. -/
def fieldNameOf (w : World) (t : JType) (i : Nat) : Option String := match t with
  | .dt k _ => (w.typenames[k]?).bind fun d => (d.fieldNames[i]?).bind (w.symbols[·]?)
  | _ => none

/-- The field that holds payload number `i` of the memory, as `c_n` for the field `n` of an object that the slot `c` refers to. -/
def fieldName? (s : Expr) (i : Nat) : M (Option Name) := do
  let elements (array : Expr) : List Expr := match array.getAppFnArgs with
    | (``Array.mk, #[_, l]) => (l.listLit?.map (·.2)).getD []
    | _ => []
  -- The element of `es` that has payload number `i`, its position, and the number of the payload in it.
  let rec find (es : List Expr) (position i : Nat) : Option (Expr × Nat × Nat) := match es with
    | [] => none
    | e :: es =>
      let n := ((shapeOf e).run #[]).2.size
      if i < n then some (e, position, i) else find es (position + 1) (i - n)
  let some (object, a, i) := find (elements (s.getArg! 2)) 0 i | return none
  let some (_, field, i) := find (elements (object.getArg! 1)) 0 i | return none
  let some name ← evalString? (mkApp3 (mkConst ``fieldNameOf) (← read).world (object.getArg! 0) (mkNatLit field)) | return none
  unless name.all fun c => c.isAlphanum || c == '_' do return none
  let name := if i == 0 then name else s!"{name}_{i+1}"
  let some (fr, _) := topFrame? s | return some (.mkSimple name)
  let owner? ← (trieEntries fr[5]!).findSomeM? fun (slot, v) => do
    unless v.isAppOf ``Val.obj && (v.appArg!.nat? <|> v.appArg!.rawNatLit?) == some a do return none
    slotName? s slot
  return some (match owner? with | some owner => owner.appendAfter s!"_{name}" | none => .mkSimple name)

/-- The slot that the code from statement `pc` on sets to the first field of the slot `slot`, as a `for` loop does with what
`iterate` returned. Slots count from 0. -/
def firstFieldSlot? (body : CodeInfo) (pc slot : Nat) : Option Nat := Id.run do
  let mut whole := []
  for p in [pc:pc + 4] do
    match body.code[p - 1]? with
    | some (.eval (.arg (.slot i))) => if i == slot + 1 then whole := p :: whole
    | some (.assign j (.call _ [x, .lit (.bits _ _ n)])) =>
      let read := match x with | .slot i => i == slot + 1 | .ssa q => whole.contains q | _ => false
      if read && n.toNat == 1 then return some (j - 1)
    | _ => pure ()
  return none

/-- The name of payload `j` of a slot without a name of its own: that of the local variable that takes the first field. -/
def elementName? (s : Expr) (slot j : Nat) : M (Option Name) := do
  let some (fr, _) := topFrame? s | return none
  let some v := (trieEntries fr[5]!).lookup slot | return none
  let (``Val.struct_, #[_, fields]) := v.getAppFnArgs | return none
  let some (_, first :: _) := fields.listLit? | return none
  unless j < ((shapeOf first (texts := true)).run #[]).2.size do return none
  let e ← kw (mkApp3 (mkConst ``firstFieldSlot?) fr[1]! fr[3]! (mkNatLit slot))
  let (``Option.some, #[_, named]) := e.getAppFnArgs | return none
  let some named := (← kw named).rawNatLit? | return none
  slotName? s named

/-- Do the states `s` and `t` differ in a number that is known in both? -/
def countsUp (s t : Expr) : Bool :=
  let (ps, qs) := (((shapeOf (forgetCount s)).run #[]).2, ((shapeOf (forgetCount t)).run #[]).2)
  ps.size == qs.size && (ps.zip qs).any fun (p, q) => p != q && closed p && closed q

/-- Split positions into groups that hold the same payload. -/
def groups (ps : Array Expr) (positions : Array Nat) : Array (Array Nat) := Id.run do
  let mut out : Array (Array Nat) := #[]
  for i in positions do
    match out.findIdx? fun g => ps[g[0]!]! == ps[i]! with
    | some k => out := out.modify k (·.push i)
    | none => out := out.push #[i]
  return out

/-- The depth, method and program counter of a running state. -/
def place? (t : Expr) : Option (Nat × Expr × Expr) := do
  let (fr, _) ← topFrame? t
  guard (t.getAppArgs[6]!.isConstOf ``Control.running)
  return (depth t, fr[0]!, fr[3]!)

/-- Where a running state is, with the places of all the calls that wait. -/
partial def site? (t : Expr) : Option Expr := do
  discard <| place? t
  go (t.getArg! 3) (mkConst `site)
where go (frames : Expr) (site : Expr) : Expr := match frames.getAppFnArgs with
  | (``List.cons, #[_, fr, rest]) => go rest (mkApp2 site (fr.getArg! 0) (fr.getArg! 3))
  | _ => site

/-- The part of the SSA values `b` that `a` also has, and a proof that `b` extends it. -/
partial def restrict? (a b : Expr) : Option (Expr × Expr) := do
  let val := mkConst ``Val
  let node (h z o : Expr) := mkApp4 (mkConst ``IdMap.node) val h z o
  match a.getAppFnArgs, b.getAppFnArgs with
  | (``IdMap.empty, _), _ => return (a, mkApp (mkConst ``SsaLe.empty) b)
  | (``IdMap.node, #[_, h, z, o]), (``IdMap.node, #[_, h', z', o']) =>
    let (rz, pz) ← restrict? z z'
    let (ro, po) ← restrict? o o'
    match h.getAppFnArgs, h'.getAppFnArgs with
    | (``Option.none, _), _ => return (node h rz ro, mkAppN (mkConst ``SsaLe.skip) #[rz, z', ro, o', h', pz, po])
    | (``Option.some, _), (``Option.some, #[_, v]) => return (node h' rz ro, mkAppN (mkConst ``SsaLe.keep) #[rz, z', ro, o', v, pz, po])
    | _, _ => none
  | _, _ => none

/-- The SSA values without those of the statements from `pc` on. A loop whose head is at `pc` computes these again before it
uses them. -/
partial def ssaBefore (pc : Nat) (ssa : Expr) (key : Nat → Nat := id) : Expr :=
  match ssa.getAppFnArgs with
  | (``IdMap.node, #[val, here, zero, one]) =>
    mkApp4 ssa.getAppFn val (if key 0 + 1 < pc then here else mkApp (mkConst ``Option.none [0]) val)
      (ssaBefore pc zero fun k => key (2 * k)) (ssaBefore pc one fun k => key (2 * k + 1))
  | _ => ssa

/-- The state `t` with only the SSA values `ssa` in its top frame, and a proof that `t` extends it, by `le`. -/
def withSsa (t ssa le : Expr) : Expr × Expr :=
  let a := t.getAppArgs
  let frames := a[3]!.getAppArgs
  let fr := frames[1]!.getAppArgs
  let frame := mkAppN (mkConst ``Frame.mk) (fr.set! 4 ssa)
  (mkAppN (mkConst ``State.mk) (a.set! 3 (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Frame) frame frames[2]!)),
    mkAppN (mkConst ``stateLe) #[a[0]!, a[1]!, a[2]!, frame, fr[4]!, frames[2]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, le])

/-- The dead slots at each statement of `body`, which has no more than 64 slots, and a proof. -/
def deadSlots? (body : Expr) : M (Option (Nat × Nat × Nat × Expr)) := do
  if body.hasFVar then return none
  if let some r := (← get).deadSlots[body]? then return r
  let number (e : Expr) : M Nat := do
    let .lit (.natVal n) ← kw e | throwError "not a number:{indentExpr e}"
    return n
  let slots ← number (mkApp2 (mkConst ``Array.size [0]) (mkConst ``Nat) (mkApp (mkConst ``CodeInfo.slotNames) body))
  let statements ← number (mkApp2 (mkConst ``Array.size [0]) (mkConst ``Bool) (mkApp (mkConst ``CodeInfo.inbounds) body))
  let r ← if slots > 64 then pure none else do
    let table := deadTable slots statements (← number (mkApp2 (mkConst ``slotUses) body (mkNatLit statements)))
    let claim := mkApp4 (mkConst ``checked) body (mkNatLit slots) (mkNatLit statements) (mkNatLit table)
    let h ← lemma_ (eqE (mkConst ``Bool) claim (toExpr true)) (rflE (mkConst ``Bool) (toExpr true))
    pure (some (slots, statements, table, h))
  modify fun st => { st with deadSlots := st.deadSlots.insert body r }
  return r

/-- `IdMap.without` on a term. -/
partial def slotsWithout (dead : Nat → Bool) (slots : Expr) : Expr := match slots.getAppFnArgs with
  | (``IdMap.node, #[val, here, zero, one]) =>
    let here := if dead 0 then mkApp (mkConst ``Option.none [0]) val else here
    let zero := slotsWithout (fun k => dead (2 * k)) zero
    let one := slotsWithout (fun k => dead (2 * k + 1)) one
    if here.isAppOf ``Option.none && zero.isAppOf ``IdMap.empty && one.isAppOf ``IdMap.empty then zero
    else mkApp4 slots.getAppFn val here zero one
  | _ => slots

/-- The running state `t` without the slots that its top frame never reads again, and a proof that `t` extends it. -/
def withoutDead (t : Expr) : M (Expr × Expr) := do
  let same := (t, mkApp (mkConst ``StateLe.refl) t)
  let some (fr, rest) := topFrame? t | return same
  unless fr[7]!.isAppOf ``List.nil do return same
  let some pc := fr[3]!.nat? <|> fr[3]!.rawNatLit? | return same
  let some (slots, statements, table, h) ← deadSlots? fr[1]! | return same
  let now := slotsWithout (deadAt slots statements table pc).testBit fr[5]!
  if now == fr[5]! then return same
  let a := t.getAppArgs
  let frame := mkAppN (mkConst ``Frame.mk) (fr.set! 5 now)
  return (mkAppN (mkConst ``State.mk) (a.set! 3 (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Frame) frame rest)),
    mkAppN (mkConst ``stateLe_slots) #[a[0]!, a[1]!, a[2]!, frame, fr[5]!, rest, a[4]!, a[5]!, a[7]!, a[8]!, a[9]!,
      mkNatLit slots, mkNatLit statements, mkNatLit table, h,
      rflE (mkApp (mkConst ``List [0]) (mkConst ``Handler)) fr[7]!, rflE (mkApp (mkConst ``IdMap) (mkConst ``Val)) now])

/-! ### Invariants -/

/-- The payload at the position `i` of a shape, inside an invariant. -/
def atPosition (i : Nat) : Expr := mkApp (mkConst `position) (mkNatLit i)

/-- The invariant `e` for the payloads `ps`. -/
def atPayloads (ps : Array Expr) (e : Expr) : Expr := e.replace fun e =>
  match e with
  | .app (.const `position _) i => ps[i.nat?.getD 0]?
  | _ => none

/-- `ps` with `vals` at the groups `vary` of positions. -/
def fillPositions (vary : Array (Array Nat)) (held : Array Held) (ps vals : Array Expr) : Array Expr :=
  (vary.zip (held.zip vals)).foldl (init := ps) fun ps (g, held, v) => g.foldl (·.set! · (held.put v)) ps

/-- `proof`, which uses the hypotheses `hs`, as a function of a proof of their conjunction. -/
def overConjunction (hs : Array Expr) (proof : Expr) : MetaM Expr := do
  let ps ← hs.mapM inferType
  withLocalDeclD `hI (conjunction ps) fun h => do
    let mut parts := #[]
    let mut rest := h
    for i in [1:ps.size] do
      let (p, q) := (ps[i-1]!, conjunction (ps.extract i ps.size))
      parts := parts.push (mkApp3 (mkConst ``And.left) p q rest)
      rest := mkApp3 (mkConst ``And.right) p q rest
    if !ps.isEmpty then parts := parts.push rest
    mkLambdaFVars #[h] (proof.replaceFVars hs parts)

/-- Assume `claims`. -/
def withStanding [Inhabited α] (claims : List Expr) (k : Array Expr → M α) : M α := go claims #[]
where go : List Expr → Array Expr → M α
  | [], hs => k hs
  | p :: ps, hs => withVariable (mkConst holdsFor) holdsFor p fun h => go ps (hs.push h)

/-- Restart at this loop, even if the incoming edge leaves an inner loop. -/
def Head.retry (h : Head) (i : Nat) (v : LoopVariant) : M α := do
  let variants := if i == h.variants.size then h.variants.push v else h.variants.set! i v
  modify fun s => { s with widen := some (h.id, variants) }
  throwError "the loop head changed"

/-- Check the invariants at every entry, including the initial one. -/
def Head.holds (h : Head) (i : Nat) (known : Known) (ps : Array Expr) : M Expr := do
  let v := h.variants[i]!
  let claims := v.invariants.map (atPayloads ps)
  let proofs ← claims.mapM (proveInvariant? known)
  unless proofs.all (·.isSome) do
    let kept := (v.invariants.zip proofs).filterMap fun (p, h) => if h.isSome then some p else none
    trace[julia.run] "{kept.size} of {proofs.size} invariants hold after a pass"
    trace[julia.calls] "unproved after a pass: {(claims.zip proofs).filterMap fun (p, h) => if h.isNone then some p else none}"
    return ← h.retry i { v with invariants := kept }
  return conjoined (claims.zip (proofs.filterMap fun h? => h?))

/-- `Holding I S x t` from a proof of the invariants for the state `t` at the head of a loop. -/
def holding (claims : Array Expr) (h t : Expr) : Expr :=
  mkApp4 (mkConst ``And.intro) (conjunction claims) (eqE stateTy t t) h (rflE stateTy t)

/-- Is the Julia type `tag` `Int64`? -/
def isInt64Type (tag : Expr) : M Bool := do
  let (``JType.dt, #[k, _]) := tag.getAppFnArgs | return false
  return (Kernel.isDefEq (← evaluationEnv) (← getLCtx) k (mkApp (mkConst ``WellKnown.int64) (mkApp (mkConst ``World.wk) (← read).world))) matches .ok true

/-- If the invariant `p` says that the number at the position `i` is the number of elements at the position `a`, or the next one:
`i`, `a`, the type of the elements, and whether it is the next one. -/
def countsElements? (p : Expr) : Option (Nat × Nat × Expr × Bool) := do
  let (_, x, y) ← p.eq?
  let (``BitVec.toInt, #[_, x]) := x.getAppFnArgs | none
  let position (e : Expr) : Option Nat := match e with | .app (.const `position _) i => i.nat? | _ => none
  let (size, next) := match y.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, size, _]) => (size, true)
    | _ => (y, false)
  let (``Nat.cast, #[_, _, size]) := size.getAppFnArgs | none
  let (``Array.size, #[E, a]) := size.getAppFnArgs | none
  return (← position x, ← position a, E, next)

/-- The memory in the state `t` that holds the elements `xs`, if its vector is longer: the last ones are not set yet. -/
def partlyFilled? (known : Known) (t xs : Expr) : M (Option MemoryAt) := do
  let some (_, objects) := (t.getArg! 2).appArg!.listLit? | return none
  for a in [(← read).globals:objects.length] do
    let some (n, _, mem) := vectorAt? (t.getArg! 2) (mkNatLit a) | continue
    let some (E, _, _, _, ys) := fillParts? mem.cells | continue
    unless ys == xs do continue
    let size := mkApp2 (mkConst ``Array.size [0]) E xs
    if n == mkApp2 (mkConst ``sizeBits) E xs || (← prove? known (mkIntEq (toIntE n) (natToInt size))).isSome then return none
    return some mem
  return none

def isPartlyFilled (known : Known) (t xs : Expr) : M Bool := return (← partlyFilled? known t xs).isSome

/-- The state `t` at the head of a loop that fills a new vector, as `filter` does: an element that was written but that the
loop's counter does not count is one of the other bytes again. With a proof that it is `t`. -/
def withCounted (variants : Array LoopVariant) (ssa : Expr) (known : Known) (t : Expr) : M (Expr × Expr) := do
  let mut now := t
  let mut equal := rflE stateTy t
  for v in variants do
   for p in v.invariants do
    let some (i, a, E, next) := countsElements? p | continue
    let some (fr, _) := topFrame? now | continue
    let some (own, le) := restrict? ssa fr[4]! | continue
    let (shape, ps) := (shapeOf (← withoutDead (withSsa now own le).1).1 (texts := true)).run #[]
    unless shape == v.shape do continue
    if (← prove? known (atPayloads ps p)).isSome then continue
    let some mem ← partlyFilled? known now ps[a]! | continue
    let some (n, _, _) ← natural? (known.map (·.2.2) ++ (← standing)) ps[i]! | continue
    let one := mkNatLit 1
    let count := if !next then n else match n.getAppFnArgs with
      | (``HAdd.hAdd, #[_, _, _, _, k, b]) => if b == one then k else mkNatSub n one
      | _ => mkNatSub n one
    unless (← prove? known (mkNatLE count (mkApp2 (mkConst ``Array.size [0]) E ps[a]!))).isSome do continue
    let some (t', h) ← withPart known now mem (mkNatLit 0) count | continue
    equal := transE stateTy t now t' equal h
    now := t'
  return (now, equal)

def matrixArea (rows cols : BitVec 64) : BitVec 64 := rows * cols

/-- At a boundary the logical size, position and capacity still describe
the same initialized elements. These fields are copied independently by Julia. -/
def vectorFacts (s : Expr) (holds : Expr → M Bool := fun _ => pure true) : M (Array Expr) := do
  let heap := s.getArg! 2
  let some objects := knownObjects? heap | return #[]
  let mut claims := #[]
  for a in [(← read).globals:objects.length] do
    let some (dims, p, mem) := arrayAt? heap (mkNatLit a) | continue
    let some (E, _, _, off, xs) := fillParts? mem.cells | continue
    let some first := mem.position? p | continue
    let size := mkApp2 (mkConst ``Array.size [0]) E xs
    let len ← match dims with
      | [n] => pure n
      | [rows, cols] => do
        for dim in dims do
          let fact := mkIntLE (mkIntLit 0) (toIntE dim)
          if ← holds fact then claims := claims.push fact
        pure (mkApp2 (mkConst ``matrixArea) rows cols)
      | _ => continue
    let full := mkIntEq (toIntE len) (natToInt size)
    if ← holds full then
      claims := claims.push full
    else
      -- Only the initialized prefix has readable elements while a loop fills a vector.
      let written := mkIntLE (natToInt size) (toIntE len)
      let room := mkIntLE (mkIntAdd (natToInt off) (toIntE len)) (natToInt mem.length)
      if ← holds written then claims := claims.push written
      if ← holds room then claims := claims.push room
    if first != off && (← holds (mkNatEq first off)) then claims := claims.push (mkNatEq first off)
    for fact in [mkNatLE (mkNatAdd off size) mem.length, mkNatLE (mkNatMul mem.size mem.length) (mkNatLit (2 ^ 41))] do
      if ← holds fact then claims := claims.push fact
    let some (_, capacity :: _) := (mem.o.getArg! 1).appArg!.listLit? | continue
    if capacity.isAppOf ``Option.some && capacity.appArg!.isAppOf ``Val.bits then
      let fact := mkIntEq (toIntE capacity.appArg!.appArg!) (natToInt mem.length)
      if ← holds fact then claims := claims.push fact
  return claims

/-- The number of elements of an array that is written out. Its elements can be local values, but not its size. -/
partial def knownSize? (xs : Expr) : Option Nat := match xs.getAppFnArgs with
  | (``Array.push, #[_, xs, _]) => (· + 1) <$> knownSize? xs
  | (``Array.setIfInBounds, #[_, xs, _, _]) => knownSize? xs
  | _ => if isNone xs then some 0 else none

/-- The claim that `home` holds the object of an element at the position `i` of a shape with the payloads `ps`, if one is there. -/
def goodClaim? (known : Known) (shape : Expr) (ps : Array Expr) (i : Nat) : M (Option Expr) := do
  if (← read).views.isEmpty then return none
  unless position? shape i matches some (.object _) do return none
  let h ← Inner.goodOf known ps[i]!
  return some (mkApp (← inferType h).headBeta.appFn! (atPosition i))

/-- Claims that hold at the start of the loop `h` and after one pass, which led to the payloads `ps`. The groups `vary` of
positions are the loop's variables. A loop without a vector gets none. `t` is the state after the pass. -/
def guessInvariants (h : LoopVariant) (before known : Known) (t : Expr) (ps : Array Expr) (vary : Array (Array Nat)) : M (Array Expr) := do
  let start := h.payloads
  let holds := positions h.shape
  let place (i : Nat) := holds[i]?.join
  unless (Array.range ps.size).any fun i => place i matches some (.contents ..) do return #[]
  let isInt (i : Nat) : M Bool := match place i with
    | some (.number tag _) => isInt64Type tag
    | _ => return false
  let sizeOf (E xs : Expr) := natToInt (mkApp2 (mkConst ``Array.size [0]) E xs)
  let firsts := vary.map (·[0]!)
  let ints ← firsts.filterM isInt
  let arrays := firsts.filterMap fun i => match place i with | some (.contents E _) => some (i, E) | _ => none
  let int (i : Nat) := toIntE (atPosition i)
  let one := mkIntLit 1
  let true_ (known : Known) (ps : Array Expr) (p : Expr) : M Bool := do
    let p := atPayloads ps p
    if let some (_, a, b) := p.eq? then
      if a == b then return true
      if closed p then return ← isDefEq a b
    return (← prove? known p).isSome
  let holds (p : Expr) : M Bool := do
    unless ← true_ before start p do return false
    if ← true_ known ps p then return true
    -- `withCounted` can make it true after a pass.
    let some (i, a, E, next) := countsElements? p | return false
    unless ← isPartlyFilled known t ps[a]! do return false
    true_ known ps (mkIntLE (int i) (if next then mkIntAdd (sizeOf E (atPosition a)) one else sizeOf E (atPosition a)))
  let mut found := #[]
  for (fit, fixed?) in ← fitClaims h.shape (vary.flatMap id) do
    found := found.push fit
    if let some p := fixed? then
      if (← proveInvariant? before (atPayloads start p)).isSome && (← proveInvariant? known (atPayloads ps p)).isSome then found := found.push p
  let template := fillShape h.shape ((Array.range ps.size).map atPosition)
  found := found ++ (← vectorFacts template holds)
  for i in [:ps.size] do
    if let some p ← goodClaim? before h.shape start i then
      if (← proveInvariant? known (atPayloads ps p)).isSome then found := found.push p
  -- Of each group the first claim that holds: the others follow from it, or are weaker.
  let mut groups : Array (List Expr) := #[]
  for (a, E) in arrays do
    let size := sizeOf E (atPosition a)
    let first := (knownSize? start[a]!).elim (sizeOf E start[a]!) fun n => natToInt (mkNatLit n)
    groups := groups.push [mkIntEq size first]
    for i in ints do groups := groups.push [mkIntEq (int i) (mkIntAdd size one), mkIntEq (int i) size]
  found := found ++ (← (← opposite start).filterM holds)
  for claims in groups do
    if let some p ← claims.findM? holds then unless found.contains p do found := found.push p
  trace[julia.run] "invariants: {found} of {groups.size}"
  return found
where
  /-- How much the word `now` is more than `before`, if that is a known number. -/
  change? (before now : Expr) : MetaM (Option Int) := do
    let literal (e : Expr) : MetaM (Option (BitVec 64)) := do
      let some ⟨n, v⟩ ← getBitVecValue? e | return none
      return if n == 64 then some (v.setWidth 64) else none
    if let (some a, some b) := (← literal before, ← literal now) then return some (b - a).toInt
    match now.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, c]) => if a == before then return (← literal c).map (·.toInt)
    | (``HSub.hSub, #[_, _, _, _, a, c]) => if a == before then return (← literal c).map fun c => -c.toInt
    | _ => pure ()
    return none
  /-- For a number that goes up by as much as another one goes down: their sum stays the same, and the first one never falls
  below its start. -/
  opposite (start : Array Expr) : M (Array Expr) := do
    let holds := positions h.shape
    let mut moving := #[]
    for g in vary do
      let some (.number tag width) := holds[g[0]!]?.join | continue
      unless width.nat? == some 64 || width.rawNatLit? == some 64 do continue
      let some change ← change? start[g[0]!]! ps[g[0]!]! | continue
      let value (e : Expr) := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) e
      moving := moving.push (g[0]!, change, if ← isInt64Type tag then toIntE else natToInt ∘ value)
    let mut claims := #[]
    for (i, up, x) in moving do
      for (j, down, y) in moving do
        unless up > 0 && up + down == 0 do continue
        claims := claims.push (mkIntEq (mkIntAdd (x (atPosition i)) (y (atPosition j))) (mkIntAdd (x start[i]!) (y start[j]!)))
        claims := claims.push (mkIntLE (x start[i]!) (x (atPosition i)))
    return claims

/-- A first pass often just initializes the iteration variable. Keep a change
of type in an existing slot as a transition of the loop itself. -/
def initializesSlots (before after : Expr) : Bool := Id.run do
  let slots (s : Expr) := ((topFrame? s).map fun (fr, _) => trieEntries fr[5]!).getD []
  let old := slots before
  let new := slots after
  let kind (v : Expr) := ((shapeOf v (texts := true)).run #[]).1
  return old.length < new.length && old.all fun (i, v) => (new.lookup i).any fun w => kind v == kind w

/-- How the payload at a position of a shape holds its value. -/
def Position.held (p : Option Position) : M Held := do
  match p with
  | some (.number tag _) => return if ← isBoolType tag then .bool else .number
  | some .text => return .text
  | some .symbol => return .symbol
  | _ => return .number

/-- How the payloads at the positions `vary` of a shape hold their values. -/
def heldAt (shape : Expr) (vary : Array Nat) : M (Array Held) :=
  let holds := positions shape
  vary.mapM fun i => Position.held holds[i]?.join

def LoopVariant.values (v : LoopVariant) (ps : Array Expr) : M (List Expr) :=
  (v.vary.toList.zip v.held.toList).mapM fun (g, held) => do
    let p := ps[g[0]!]!
    let some x ← held.get? (← read).world p | throwError "a loop variable has no value:{indentExpr p}"
    return x

/-- Order the variables of a loop, each a group of positions in the state `t`, by what Julia's code says and not by
which temporary values the state happens to hold: memory, then slots by their numbers, then the rest. -/
private def slotOrder (t : Expr) (vary : Array (Array Nat)) : Array (Array Nat) := Id.run do
  let first := firstSlotPosition t (texts := true)
  let heapSize := ((shapeOf (t.getArg! 2) (texts := true)).run #[]).2.size
  let slots := (slotPayloads t (texts := true)).toArray.mapIdx fun k (place, _) => (place, k)
  let slots := slots.qsort fun ((s, j), _) ((s', j'), _) => s < s' || (s == s' && j < j')
  let rank (i : Nat) : Nat :=
    if i < heapSize then i else
    if first ≤ i && i < first + slots.size then heapSize + (slots.findIdx? (·.2 == i - first)).getD 0 else i + slots.size
  let key (g : Array Nat) := g.foldl (fun least i => min least (rank i)) (rank g[0]!)
  return (vary.map fun g => (key g, g)).qsort (·.1 < ·.1) |>.map (·.2)

/-- The Lean type of the object at the position `i`, if the invariant `p` is about it. -/
def elementType? (i : Nat) (p : Expr) : Option Expr := do
  guard (Inner.isGood p && p.appArg! == atPosition i)
  if p.isAppOf ``RawArray.Good then return mkApp (mkConst ``Array [0]) (p.getArg! 1)
  let (``JuliaType.type, #[_, α, _]) := (p.getArg! 0).getAppFnArgs | none
  return α

/-- The first shape has concrete initial values. Other shapes are discovered
inside a pass, whose local variables must not escape into the next attempt. -/
def Head.learn (h : Head) (i : Nat) (v : LoopVariant) (known : Known) (t : Expr)
    (ps : Array Expr) (vary : Array (Array Nat)) : M α := do
  let outside (e : Expr) := e.hasAnyFVar (!h.scope.contains ·)
  if outside v.shape then throwError "a loop state depends on a local value outside its payloads"
  let vary := slotOrder t vary
  let initial := if i == 0 then v.payloads else ps
  let invariants ← guessInvariants { v with payloads := initial } (if i == 0 then h.known else known) known t ps vary
  let holds := positions v.shape
  let held ← vary.mapM fun g => Position.held (holds[g[0]!]?.join)
  let v := { v with vary, held }
  let tys ← (← v.values initial).mapM fun x => inferType x
  let tys := (vary.toList.zip tys).map fun (g, ty) => ((invariants.findSome? (elementType? g[0]!)).map (mkApp2 (mkConst ``As) · ty)).getD ty
  if tys.any outside then throwError "the type of a loop variable depends on a value in the loop"
  let payloads := if i == 0 then v.payloads else v.payloads.mapIdx fun j p => if outside p then atPosition j else p
  h.retry i { v with payloads, tys, invariants := invariants.filter (!outside ·) }

/-- Inject a tuple into the right-nested sum of `n` loop states. -/
def injectShape (X : Expr) (n i : Nat) (x : Expr) : Expr :=
  match n with
  | 0 | 1 => x
  | n + 2 =>
    let (A, B) := (X.getArg! 0, X.getArg! 1)
    if i == 0 then mkApp3 (mkConst ``Sum.inl [0,0]) A B x
    else mkApp3 (mkConst ``Sum.inr [0,0]) A B (injectShape B (n + 1) (i - 1) x)

/-- `a`, a call `Control.call f args`, with its payloads abstracted. -/
def callKey (call : Expr) : Expr := ((shapeOf call).run #[]).1

/-- The addresses that the translator lists next to `world` as `constantTables`. -/
def constantTables (world : Expr) : MetaM (List Nat) := do
  let some info := (← getEnv).find? (world.constName.getPrefix ++ `constantTables) | return []
  let some (_, addresses) := (info.value?.getD world).listLit? | return []
  return addresses.filterMap fun a => a.nat? <|> a.rawNatLit?

/-- Does the step from `s` to `t` change a table that is a constant of Julia's own code? -/
def changesTable (s t : Expr) : M Bool := do
  let (old, new) := (s.getAppArgs[2]!, t.getAppArgs[2]!)
  if old == new then return false
  return (← read).tables.any fun a => (objectAt? old a).isNone || objectAt? old a != objectAt? new a

/-- Does `v` hold an object that existed before the call and is not empty? Its contents are
Julia's global state, which other calls can change. -/
def readsGlobalState (s v : Expr) : M Bool := do
  let { globals, tables, .. } ← read
  let objects ← subterms v (·.isAppOfArity ``Val.obj 1) (sealed := fun e => e.isAppOfArity ``Val.bits 3 || e.isAppOf ``Array.size)
  let addresses := objects.filterMap fun e => e.appArg!.nat? <|> e.appArg!.rawNatLit?
  addresses.filter (fun a => a < globals && !tables.contains a) |>.anyM fun a => do
    let object ← match (heapParts? s.getAppArgs[2]!).bind (·.1[a]?) with
      | some o => mkAppM ``Option.some #[o]
      | none => mkAppM ``GetElem?.getElem? #[s.getAppArgs[2]!, mkNatLit a]
    return !(← kw (mkApp2 (mkConst ``neverChanges) (← read).world object)).isConstOf ``Bool.true

/-- Refuse the step from `s` to `t` if it sets a global variable, or if other code can change its result by
setting one. A global that has a value keeps one. -/
def checkGlobals (s t : Expr) : M Unit := do
  let (a, b) := (s.getAppArgs, t.getAppArgs)
  if a[9]! != b[9]! then
    refuse s "it sets a global variable or uses its binding, which other code can see and change. Return the new value instead"
  let (``Control.call, #[f, args]) := a[6]!.getAppFnArgs | return
  let (``List.cons, #[_, first, _]) := args.getAppFnArgs | return
  let (``Control.returning, #[v]) := b[6]!.getAppFnArgs | return
  if first.isAppOf ``Val.module_ && f.isAppOf ``Val.builtin &&
      [``Builtin.isdefined, ``Builtin.isdefinedglobal].any f.appArg!.isConstOf &&
      (loadedBool? v.appArg!).any (·.isConstOf ``Bool.false) then
    refuse s "it tests whether a global variable has a value, which other code can change"

/-- Is the statement at `pc` inside `@inbounds`? -/
def inboundsAt (body : CodeInfo) (pc : Nat) : Bool := body.inbounds[pc - 1]?.getD false

/-- Is statement `i` the one that says whether to check bounds? -/
def isBoundscheck (body : CodeInfo) (i : Nat) : Bool := match body.code[i - 1]? with
  | some (.eval (.boundscheck _)) | some (.assign _ (.boundscheck _)) => true
  | _ => false

/-- Does statement `pc` run only if bounds are checked, or does it check an index only then? -/
def onlyIfChecked (body : CodeInfo) (pc : Nat) : Bool :=
  (match body.code[pc - 1]? with
    | some (.eval (.call _ args)) | some (.assign _ (.call _ args)) => args.any fun
      | .ssa i => isBoundscheck body i
      | _ => false
    | _ => false) ||
  (List.range pc).any fun j => match body.code[j - 1]? with
    | some (.gotoIfNot (.ssa i) dest) => isBoundscheck body i && pc < dest
    | _ => false

/-- Is the first of `frames` at a statement inside `@inbounds`, in its own code or, with `@propagate_inbounds`, in that
of its caller? -/
partial def insideInbounds (frames : Expr) : M Bool := do
  let (``List.cons, #[_, frame, rest]) := frames.getAppFnArgs | return false
  let #[_, body, _, pc, _, _, _, _, _] := frame.getAppArgs | return false
  let holds (e : Expr) : M Bool := return (← kw e).isConstOf ``Bool.true
  if ← holds (mkApp2 (mkConst ``inboundsAt) body pc) then return true
  if ← holds (mkApp (mkConst ``CodeInfo.propagateInbounds) body) then insideInbounds rest else return false

/-- Is an index out of range in the state `s` inside `@inbounds`, where Julia can skip the check and go on?
`simplify` turns the name of an exception's type into a literal. -/
def skipsCheck (s : Expr) (simplify : Expr → MetaM Expr := pure) : M Bool := do
  let a := s.getAppArgs
  let (``Control.unwinding, #[e]) := a[6]!.getAppFnArgs | return false
  let (``List.cons, #[_, frame, rest]) := a[3]!.getAppFnArgs | return false
  let fr := frame.getAppArgs
  if ← insideInbounds rest then
    if (← kw (mkApp2 (mkConst ``onlyIfChecked) fr[1]! fr[3]!)).isConstOf ``Bool.true then return true
  unless ← insideInbounds a[3]! do return false
  let name ← evalString? (← simplify (mkApp2 (mkConst ``typeNameOf) (← read).world e))
  return name.all ["Core.BoundsError", "Base.DimensionMismatch"].contains

def skippedCheck : String :=
  "an index can be out of range inside `@inbounds`, where Julia skips the check. Remove `@inbounds` or test the index first"

/-- Refuse the step from `s` to `t` if what it means depends on what other code does to global objects, or
if Julia can do something else. If the conditions on the path to a skipped check exclude each other: a result for it. -/
def checkStep (known : Known) (s t : Expr) : M (Option Res) := do
  checkGlobals s t
  if ← skipsCheck s then
    if let some r ← impossible? known then return r
    refuse s skippedCheck
  -- Whatever a method gets hold of is returned to it or passed to a call.
  if ← readsGlobalState t t.getAppArgs[6]! then
    refuse s "it uses a mutable global object, which other code can change. Pass its contents as arguments or make it an immutable constant, such as a tuple"
  if ← changesTable s t then refuse s "it changes a table of numbers that belongs to Julia"
  return none

/-! ## Calls that have a theorem -/

/-- Keep the method and its arguments separate for the reader. -/
abbrev applied {X T : Type} (f : X → Option (T ⊕ End)) (x : X) := f x

/-- Calls carry their number in `St.called` as metadata on what happens after them. -/
def tagCall (k : Nat) (next : Expr) : Expr := .mdata (.insert {} `julia_call k) next
def callTag? : Expr → Option Nat
  | .mdata d _ => d.get? `julia_call
  | _ => none

/-- The Lean type of the value that is held at a position of a shape. -/
def Held.type (held : Held) (shape : Expr) (p : Option Position) : Expr :=
  match held, p with
  | .bool, _ => mkConst ``Bool
  | .text, _ => mkConst ``SomeString
  | .symbol, _ => mkApp (mkConst ``SomeSymbol) (shape.getArg! 0)
  | _, some (.enumeration bits) => bits.getArg! 0
  | _, some (.number _ width) => mkApp (mkConst ``BitVec) width
  | _, some (.contents type _) => mkApp (mkConst ``Array [0]) type
  | _, some .around => mkConst ``Cells
  | _, some (.object type) => type
  | _, some .text => mkApp (mkConst ``List [0]) (mkConst ``UInt8)
  | _, _ => mkConst ``Nat

/-- The values at the positions `vary`. -/
def loadAll (vary : Array Nat) (held : Array Held) (ps : Array Expr) : M (Array Expr) :=
  (vary.zip held).mapM fun (i, held) => do
    let some x ← held.get? (← read).world ps[i]! | throwError "a payload has no value:{indentExpr ps[i]!}"
    return x

/-- `ps` with `xs` at the positions `vary`. -/
def storeAll (vary : Array Nat) (held : Array Held) (ps xs : Array Expr) : Array Expr :=
  (vary.zip (held.zip xs)).foldl (init := ps) fun ps (i, held, x) => ps.set! i (held.put x)

def named (base : String) (tys : List Expr) : Array (Name × Expr) :=
  tys.toArray.mapIdx fun i ty => (Name.mkSimple s!"{base}{i+1}", ty)

/-- The `n` components of a tuple. -/
def untupled (n : Nat) (e : Expr) : Array Expr :=
  if n = 0 then #[] else go n e
where go : Nat → Expr → Array Expr
  | n+2, e => #[e.getArg! 2] ++ go (n+1) (e.getArg! 3)
  | _, e => #[e]

/-- Compiler choices exported alongside the world, outside the interpreter. -/
def simdTables (world : Expr) : MetaM (List SimdBody × NameSet) := do
  let table (name : Name) : MetaM (List Expr) := do
    let some info := (← getEnv).find? (world.constName.getPrefix ++ name) | return []
    let some (_, xs) := (info.value?.getD world).listLit? | throwError "invalid {name}"
    return xs
  let number (e : Expr) : MetaM Nat := do
    let some n := e.nat? <|> e.rawNatLit? | throwError "invalid SIMD body"
    return n
  let bodies ← (← table `simdBodies).mapM fun e => do
    let #[id, stage, first, last, reason] := untupled 5 e | throwError "invalid SIMD body"
    return SimdBody.mk (← number id) (← number stage) (← number first) (← number last) (← evalString reason)
  if bodies.isEmpty then return ([], {})
  let mut ops : NameSet := {}
  for op in ← table `floatingArithmetic do
    ops := ops.insert (.str ``Builtin (← evalString op))
  return (bodies, ops)

/-- Read components off tuples. -/
def reduceTuples (e : Expr) : CoreM Expr := do
  Core.transform (← Core.betaReduce e) (post := fun e => do
    match e.getAppFnArgs with
    | (``Prod.fst, #[_, _, p]) => return .done (if p.isAppOfArity ``Prod.mk 4 then p.getArg! 2 else e)
    | (``Prod.snd, #[_, _, p]) => return .done (if p.isAppOfArity ``Prod.mk 4 then p.getArg! 3 else e)
    | _ => return .done e)

/-- If a call always ends in the same way: its number and its payloads. -/
partial def onlyEnd? (r : Expr) : Option (Nat × Expr) := do
  let (``Option.some, #[_, t]) := r.getAppFnArgs | none
  let (``Sum.inl, #[_, _, t]) := t.getAppFnArgs | none
  go 0 t
where go (i : Nat) (t : Expr) : Option (Nat × Expr) := match t.getAppFnArgs with
  | (``Sum.inl, #[_, _, x]) => some (i, x)
  | (``Sum.inr, #[_, _, t]) => go (i + 1) t
  | _ => none

/-- The only way in which the call with the result `r` can be over, if the path decides every test that leads there,
and a proof that it is `r`. -/
partial def onlyWay? (known : Known) (r : Expr) : M (Option (Expr × Expr)) := do
  if (onlyEnd? r).isSome then return some (r, ← mkEqRefl r)
  let (``ite, #[ty, q, d, a, b]) := r.getAppFnArgs | return none
  let go (way name : Expr) (h : Expr) : M (Option (Expr × Expr)) := do
    let some (way', same) ← onlyWay? known way | return none
    return some (way', ← mkEqTrans (mkApp6 name q d h ty a b) same)
  if let some h ← prove? known q then return ← go a (mkConst ``if_pos [1]) h
  let some h ← prove? known (neg q) | return none
  go b (mkConst ``if_neg [1]) h

def Ret.tys (r : Ret) : List Expr :=
  let holds := positions r.shape
  (r.vary.zip r.held).toList.map fun (i, held) => held.type r.shape holds[i]?.join

/-- Instantiate a pattern at its independent positions. -/
def fillInputs (pattern : Array Expr) (vary : Array Nat) (held : Array Held) (xs : Array Expr) : Array Expr :=
  let ps := storeAll vary held pattern xs
  ps.map (atPayloads ps)

def Ret.state (r : Ret) (ts : Array Expr) : Expr := fillShape r.shape (fillInputs r.payloads r.vary r.held ts)

/-- The position of the number that the call returns, if it is one. -/
def Ret.returned? (r : Ret) : Option Nat := match (r.shape.getArg! 6).appArg!.getAppFnArgs with
  | (``Val.bits, #[_, _, .lit (.natVal i)]) => some i
  | _ => none

/-- What describes the states for `X ⊕ T`, from what does for `X` and for `T`. -/
def elimE (X T S heads : Expr) : Expr :=
  mkAppN (mkConst ``Sum.elim [0,0,1]) #[X, T, .forallE `s stateTy (.sort 0) .default, S, heads]

/-- For the ways `rets` in which a call can be over: their type `T`, the states `T → State → Prop`, and a proof that none
has finished. -/
def overStates : List Ret → MetaM (Expr × Expr × Expr)
  | [] => return (mkConst ``Empty, mkConst ``noHeads, mkConst ``noHeads_open)
  | r :: rets => do
    let (T, heads, isOpen) ← overStates rets
    let X := prodTy r.tys
    let (S, I, h) ← withLocalDeclD `t X fun t => do
      let ps := fillInputs r.payloads r.vary r.held (projections r.tys t).toArray
      let s := fillShape r.shape ps
      let I := conjunction (r.claims.map (atPayloads ps))
      let control := s.getArg! 6
      let hc := rflE (mkConst ``Control) control
      let h := if control.isConstOf ``Control.running then mkApp2 (mkConst ``unfinished_running) s hc
        else mkApp3 (mkConst (if r.isError then ``unfinished_unwinding else ``unfinished_returning)) s control.appArg! hc
      return (← mkLambdaFVars #[t] s, ← mkLambdaFVars #[t] I, ← mkLambdaFVars #[t] h)
    let here := mkApp3 (mkConst ``Holding) X I S
    return (sumE X T, elimE X T here heads, mkAppN (mkConst ``elim_open) #[X, T, here, heads, mkApp4 (mkConst ``holding_open) X I S h, isOpen])

/-- Variables for the arguments of a method and the induction on the number of steps. -/
structure Variables where
  q : Expr
  less : Expr
  tys : List Expr
  xs : Array Expr

def boundTy : Expr := mkApp (mkConst ``Option [0]) (mkConst ``Nat)
def framesTy : Expr := mkApp (mkConst ``List [0]) (mkConst ``Frame)
def valsTy : Expr := mkApp (mkConst ``List [0]) (mkConst ``Val)

def smaller (q q' : Option Nat) := ∀ n, q' = some n → ∃ m, q = some m ∧ n ≤ m

theorem no_less (q : Option Nat) : smaller q q := fun n h => ⟨n, h, Nat.le_refl n⟩

/-- Nothing from the caller's path is in scope when describing a call. -/
def withCall [Inhabited α] (m : Goal) (call : Expr) (tys : List Expr) (k : Variables → M α) : M α := do
  withLCtx m.root (← getLocalInstances) <| withVariable call `q boundTy fun q => do
    withVariable call `less (mkApp2 (mkConst ``smaller) m.q q) fun less =>
      withVariables call (named "x" tys) fun xs => k { q, less, tys, xs }

def Variables.X (v : Variables) : Expr := prodTy v.tys

def Variables.over (v : Variables) (e : Expr) : MetaM Expr := overTuple v.tys v.xs e

def Variables.proof (v : Variables) (hs : Array Expr) (e : Expr) : MetaM Expr := do
  v.over (← overConjunction hs e)

/-- What the call does, in the small state described by its inputs. -/
def Callee.does (c : Callee) (q x r : Expr) : Expr :=
  mkAppN (mkConst ``Does) #[c.T, c.E, toExpr false, q, c.R.beta #[x], c.S.beta #[x], r]

/-- A nested description has a weaker induction hypothesis. -/
def Callee.weaken (c : Callee) (q q' less : Expr) : MetaM Callee := do
  let prove ← lambdaBoundedTelescope c.prove 3 fun ps proof => do
    let x := ps[1]!
    let r := c.run.beta #[x]
    mkLambdaFVars ps (mkAppN (mkConst ``Does.weaken) #[c.T, c.E, toExpr false, q, c.R.beta #[x], c.S.beta #[x], r, q', less, proof])
  return { c with prove }

/-- `body : (X → Option A) → X → Option A` only uses its argument by calling it. -/
def monotoneProof (X A body : Expr) : M Expr := do
  let type := (← whnfCore (← inferType (mkApp3 (mkConst ``recursion) X A body))).bindingDomain!
  -- Without the numbers of loops and calls, which hide the functions they mark.
  let plain ← Core.transform type (pre := fun e => return match e with | .mdata _ e => .visit e | _ => .continue)
  let g ← mkFreshExprSyntheticOpaqueMVar plain
  Monotonicity.solveMono (goal := g.mvarId!)
  lemma_ type (← instantiateMVars g)

/-- What the readable version needs to know about the call `c`, whose method starts at `t`. -/
def callInfo (t : Expr) (xs : Array Expr) (c : Callee) : M CallInfo := do
  let slots := slotPayloads t
  let names ← xs.mapM fun x => do
    let some ((slot, _), _) := slots.find? fun (_, p) => (loadedBool? p).getD p == x | return none
    slotName? t slot
  -- `f(x::Int64) @ Main /folder/file.jl:3`
  let name := (((← currentMethod? t).getD "").splitOn "(").headD ""
  let name := name.toList.filter fun c => c.isAlphanum || c == '_'
  return { name := if name.isEmpty then "call" else String.ofList name, names, types := c.vary.map (typeAt' c.shape), rets := c.rets.map fun r =>
    (r.vary.map (typeAt' r.shape), if r.isError then some (r.shape.getArg! 6).appArg! else none) }
where typeAt' (shape : Expr) (i : Nat) : Expr := (typeAt shape i).getD (mkConst ``JType.bottom)

/-! ## Steps that do not depend on numbers

Most steps move numbers around, call something or return, whatever the numbers are and whatever waits for the innermost
method. One lemma about such a step serves every time that the run comes to the same place. -/

/-- `getglobal` in the state `s`: the next state and a proof. The table of globals is searched once for each name. -/
def globalStep? (s op args : Expr) : M (Option (Expr × Expr)) := do
  let bindings := s.getArg! 9
  unless op.isConstOf ``Builtin.getglobal && closed args && closed bindings do return none
  let key := .app args bindings
  let found ← match (← get).globalReads[key]? with
    | some r => pure r
    | none => do
      let r ← withLocalDeclD `heap (mkConst ``Heap) fun heap => withLocalDeclD `cfg (mkConst ``Config) fun cfg =>
        withTheReader Cfg ({ · with config := cfg, unknownParts := true }) do
          let ty := mkApp (mkConst ``Result) (mkConst ``BuiltinAction)
          let e := mkAppN (mkConst ``builtin) #[s.getArg! 0, heap, cfg, op, args, mkApp (mkConst ``Option.none [0]) (mkConst ``Bool), bindings]
          let rhs := ((← constant? (s.getArg! 0)).map (valueAction · heap)).getD e
          let (r, stuck) ← (nf ty rhs).run none
          let (``Result.ok, #[_, act]) := r.getAppFnArgs | return none
          unless stuck.isNone && act.isAppOf ``BuiltinAction.value do return none
          let h ← lemma_ (eqE ty e r) (rflE ty r)
          return some (← mkLambdaFVars #[heap, cfg] r, ← mkLambdaFVars #[heap, cfg] h)
      modify fun s => { s with globalReads := s.globalReads.insert key r }
      pure r
  let some (r, h) := found | return none
  let around := #[s.getArg! 2, s.getArg! 1]
  return some (← builtinStep s op args (r.beta around) (h.beta around))
where
  /-- Search the exported trie in compiled code. Only the kernel needs to reduce the search. -/
  constant? (w : Expr) : MetaM (Option Expr) := do
    let some (_, m :: n :: rest) := args.listLit? | return none
    unless m.isAppOfArity ``Val.module_ 1 && n.isAppOfArity ``Val.sym 1 do return none
    let some mod := m.appArg!.nat? <|> m.appArg!.rawNatLit? | return none
    let some name := n.appArg!.nat? <|> n.appArg!.rawNatLit? | return none
    unless rest.isEmpty do
      let [order] := rest | return none
      unless order.isAppOfArity ``Val.sym 1 do return none
      let (``Option.some, #[_, o]) := (← kw (mkApp2 (mkConst ``atomicOrderOf) w order.appArg!)).getAppFnArgs | return none
      unless (← kw o).isConstOf ``AtomicOrder.nonAtomic do return none
    let entry (d : Expr) : ReadM (Nat × Nat × Option Expr) := do
      let (_, fields) ← constructor d
      return (← readNat fields[0]!, ← readNat fields[1]!, ← readOption pure fields[2]!)
    let globals ← (readMap entry (← kw (mkApp (mkConst ``World.globals) w))).run' {}
    let some (_, _, _, value) := globals.findEntry? (fun d => d.1 == mod && d.2.1 == name) | return none
    return value

/-- A `typeassert` that fails. Its exception names the operation, which takes a search through all symbols of the session. -/
theorem typeassert_throws {w : World} {heap : Heap} {cfg : Config} {bindings : List (Nat × Nat)} {a : Val} {t : JType} {k : Nat} {e : Val}
    (hi : isa w heap a t = .ok false) (hs : symbolId w "typeassert" = .ok k)
    (he : (raise w w.wk.typeError [.sym k, stringVal "", .type_ t, a] : Result Val) = .thrown e) :
    builtin w heap cfg .typeassert [a, .type_ t] none bindings = .thrown e := by
  have hu : (LocalOp.builtin .typeassert).unsupported = false := rfl
  simp only [builtin, hi, typeError, hs, he, Result.bind, bind, pure, Bool.false_eq_true, if_false]
  split <;> simp_all

/-- `typeassert` in the state `s` if it fails: the next state and a proof. The name of the operation is searched once. -/
def assertStep? (s op args : Expr) : M (Option (Expr × Expr)) := do
  unless op.isConstOf ``Builtin.typeassert do return none
  let some (_, [a, t]) := args.listLit? | return none
  unless t.isAppOfArity ``Val.type_ 1 do return none
  let w := s.getArg! 0
  let result (ty e : Expr) : M (Option Expr) := do
    let (r, stuck) ← (nf (mkApp (mkConst ``Result) ty) e).run none
    return if stuck.isNone then some r else none
  let test := mkApp4 (mkConst ``isa) w (s.getArg! 2) a t.appArg!
  let some answer ← result (mkConst ``Bool) test | return none
  unless answer.isAppOfArity ``Result.ok 2 && answer.appArg!.isConstOf ``Bool.false do return none
  let search := mkApp2 (mkConst ``symbolId) w (mkStrLit "typeassert")
  let found ← match (← get).globalReads[search]? with
    | some r => pure r
    | none => do
      -- Only the kernel needs to reduce the search.
      let symbols ← (readMap (fun e => pure e) (← kw (mkApp (mkConst ``World.symbols) w))).run' {}
      let some k := symbols.findKey? (· == mkStrLit "typeassert") | return none
      let r := mkApp2 (mkConst ``Result.ok) (mkConst ``Nat) (mkNatLit k)
      let r := some (r, ← lemma_ (eqE (mkApp (mkConst ``Result) (mkConst ``Nat)) search r) (rflE (mkApp (mkConst ``Result) (mkConst ``Nat)) r))
      modify fun s => { s with globalReads := s.globalReads.insert search r }
      pure r
  let some (k, hs) := found | return none
  let fields ← mkListLit (mkConst ``Val) [mkApp (mkConst ``Val.sym) k.appArg!, mkApp (mkConst ``stringVal) (mkStrLit ""), t, a]
  let kind := mkApp (mkConst ``WellKnown.typeError) (mkApp (mkConst ``World.wk) w)
  let error := mkApp4 (mkConst ``raise) (mkConst ``Val) w kind fields
  let some thrown ← result (mkConst ``Val) error | return none
  unless thrown.isAppOfArity ``Result.thrown 2 do return none
  let same (ty e r : Expr) := let ty := mkApp (mkConst ``Result) ty; asProof (eqE ty e r) (rflE ty r)
  let h ← applyTo ``typeassert_throws [(`w, w), (`heap, s.getArg! 2), (`cfg, s.getArg! 1), (`bindings, s.getArg! 9), (`a, a), (`t, t.appArg!),
    (`k, k.appArg!), (`e, thrown.appArg!), (`hi, same (mkConst ``Bool) test answer), (`hs, hs), (`he, same (mkConst ``Val) error thrown)]
  let r := mkApp2 (mkConst ``Result.thrown) (mkConst ``BuiltinAction) thrown.appArg!
  return some (← builtinStep s op args r h)

/-- The step from `s` for every number that is not known, every caller and, if `anyHeap`, every heap: the next state and
the lemma, both as functions of these. -/
def generalStep (s : Expr) (anyHeap : Bool) : M (Option (Expr × Expr)) := withTheReader Cfg (fun c => { c with unknownParts := c.unknownParts || anyHeap }) do
  let control := s.getArg! 6
  let step : M (Expr × Expr) := do
    if let (``Control.call, #[f, args]) := control.getAppFnArgs then
      if !f.isAppOf ``Val.builtin then return ← callStep s
      if let some r ← globalStep? s f.appArg! args then return r
      if !special.contains f.appArg!.constName! then
        let ty := mkApp (mkConst ``Result) (mkConst ``BuiltinAction)
        if let some r ← assertStep? s f.appArg! args then return r
        let (r, stuck) ← (nf ty (builtinE s f.appArg! args)).run none
        if stuck.isSome then throwError "it depends on a number"
        return ← builtinStep s f.appArg! args r (rflE ty r)
    let (t, stuck) ← nfState (runE 1 s)
    if stuck.isSome then throwError "it depends on a number"
    return (t, rflE stateTy t)
  let (t, pf) ← step
  if (t.getArg! 6).isAppOf ``Control.finished || (anyHeap && t.getArg! 2 != s.getArg! 2) then return none
  return some (t, ← lemma_ (eqE stateTy (runE 1 s) t) pf)

/-- Does the call that `control` makes look at an object or allocate one? -/
def usesHeap (control : Expr) : Bool := match control.getAppFnArgs with
  | (``Control.call, #[f, args]) =>
    let object (e : Expr) : Bool := (e.find? fun e => e.isConstOf ``Val.obj || e.isConstOf ``Val.str).isSome
    object f || object args || f.appArg!.constName?.any fun op => (op.getString!.splitOn "memory").length > 1 ||
      (op.getString!.splitOn "pointer").length > 1
  | _ => false

/-- The step from `s` by a lemma about its place, if the step does not depend on its numbers. -/
def byPlace? (s : Expr) : M (Option (Expr × Expr)) := do
  let config := (← read).config
  let a := s.getAppArgs
  let (top, rest) := match a[3]!.getAppFnArgs with
    | (``List.cons, #[_, fr, rest]) => (some fr, rest)
    | _ => (none, a[3]!)
  let state (rest exceptions heap : Expr) : Expr :=
    let frames := match top with
      | some fr => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Frame) fr rest
      | none => rest
    mkAppN s.getAppFn (((a.set! 3 frames).set! 4 exceptions).set! 2 heap)
  let statement := match top with
    | some fr => mkApp3 (fr.getArg! 0) (fr.getArg! 3) (callKey a[6]!) (mkConst `statement)
    | none => callKey a[6]!
  let onHeap := (← get).onHeap.contains statement || usesHeap a[6]!
  for anyHeap in if a[2]!.isFVar then [true] else if onHeap then [false] else [true, false] do
    let (shape, ps) := (shapeOf (state (mkConst `frames) (mkConst `exceptions) (if anyHeap then mkConst `heap else a[2]!))).run #[]
    if shape.hasAnyFVar (!config.containsFVar ·) then continue
    let holds := positions shape
    let vary := (Array.range ps.size).filter fun i => ps[i]!.hasFVar || holds[i]? matches some (some .choiceCount) | some (some .nanCount)
    let held ← vary.mapM fun i => do
      let held ← Position.held holds[i]?.join
      return if (← held.get? (← read).world ps[i]!).isSome then held else .number
    let key := fillShape shape ((vary.zip held).foldl (init := ps) fun ps (i, held) => ps.set! i (mkApp (mkConst `number) (toExpr (held == .bool))))
    let use (t h : Expr) : M (Option (Expr × Expr)) := do
      let around := (← loadAll vary held ps) ++ #[rest, a[4]!, a[2]!]
      return some (t.beta around, h.beta around)
    match (← get).general[key]? with
    | some none => continue
    | some (some (t, h)) => return ← use t h
    | none => pure ()
    let tys := (vary.zip held).toList.map fun (i, held) => held.type shape holds[i]?.join
    -- Give independent steps the same generic variables so unchanged parts of the
    -- frame and the heap have the same normal-form cache keys.
    let vars := mkApp2 (mkConst `stepVars) config (toExpr ((← read).unknownParts || anyHeap))
    let found ← try
        withVariables vars (named "x" tys) fun xs => withVariable vars `frames framesTy fun frames =>
          withVariable vars `exceptions valsTy fun exceptions => withVariable vars `heap (mkConst ``Heap) fun heap => do
            let filled := fillShape shape (storeAll vary held ps xs)
            let filled := filled.replace fun e => if e.isConstOf `frames then some frames else if e.isConstOf `exceptions then some exceptions else
              if e.isConstOf `heap then some heap else none
            let some (t, h) ← generalStep filled anyHeap | pure none
            let around := xs ++ #[frames, exceptions, heap]
            let (t, h) := (← mkLambdaFVars around t, ← mkLambdaFVars around h)
            pure (if t.hasAnyFVar (!config.containsFVar ·) || h.hasAnyFVar (!config.containsFVar ·) then none else some (t, h))
      catch e => if fatal e then throw e else pure none
    if found.isSome then countStep
    modify fun s => { s with general := s.general.insert key found, onHeap := if anyHeap && found.isNone then s.onHeap.insert statement else s.onHeap }
    if let some (t, h) := found then return ← use t h
  return none

/-! ## The part of the heap a call or a loop can see -/

namespace Canonical

/-- Fixed roots need not be consecutive. A free address between roots can
hold a new backing store, even when the old store is no longer reachable. -/
private structure Addresses where
  old : Array Nat
  index : Array Nat
  pending : Array Nat
  next : Nat
  /-- Instead of numbering the objects: where each address goes. -/
  move : Option (Expr → Option Expr) := none

/-- The hypotheses are those of `fixedFacts`. -/
private abbrev Walk := ReaderT (List (Expr × Expr)) (StateT Addresses Option)

private def address (e : Expr) : Walk Expr := do
  if let some move := (← get).move then return ← move e
  let some a := e.nat? <|> e.rawNatLit? | failure
  let some i := (← get).index[a]? | failure
  if i < (← get).index.size then return mkNatLit i
  let t ← get
  let mut i := t.next
  while i < t.old.size && t.old[i]! != t.index.size do i := i + 1
  let old := if i == t.old.size then t.old.push a else t.old.set! i a
  set { t with old, index := t.index.set! a i, pending := t.pending.push a, next := i + 1 }
  return mkNatLit i

/-- The hypothesis `Cells.Fit` rules out references in the cells `c` of such a memory. In others, `Cells.Fixed` must hold. -/
private def plainBackground (facts : List (Expr × Expr)) (storage c : Expr) : Bool :=
  storage.isAppOf ``ElementStorage.union || storage.isAppOfArity ``ElementStorage.inline 2 && noRefs storage.appArg! ||
    (cellsFixed? facts c).isSome

/-- Visit only fields that can hold addresses. In particular the code of a
splat frame determines its `methodBody` without traversing lowered code. -/
private partial def visit (e : Expr) : Walk Expr := do
  let fn := e.getAppFn
  match e.getAppFnArgs with
  | (``Val.obj, #[a]) | (``Allocation.object, #[a]) => return mkApp fn (← address a)
  | (`J2L.Val.pointer, #[ty, p, off]) => return mkApp3 fn ty (← visit p) off
  | (``Val.bits, #[_, _, _]) | (``Val.str, #[_]) | (``Val.sym, #[_]) | (``Val.type_, #[_])
  | (``Val.tvar, #[_]) | (``Val.builtin, #[_]) | (``Val.module_, #[_]) | (``Val.typeName, #[_])
  | (``Allocation.layout, #[_]) | (``Allocation.session, #[_]) | (``Control.running, #[])
  | (``Outcome.ub, #[_]) | (``Outcome.gap, #[_]) | (``Outcome.outOfFuel, #[])
  | (``FrameCode.method, #[]) | (``FrameCode.staged, #[_]) | (``FrameCode.modify, #[_, _, _])
  | (``Option.none, #[_]) | (``IdMap.empty, #[_]) | (``List.nil, #[_]) => return e
  | (``Val.struct_, #[_, xs]) | (``Val.svec, #[xs]) | (``Handler.mk, #[_, xs])
  | (``Control.returning, #[xs]) | (``Control.unwinding, #[xs]) | (``Control.finished, #[xs])
  | (``Outcome.returned, #[xs]) | (``Outcome.threw, #[xs]) | (``Array.mk, #[_, xs])
  | (``Option.some, #[_, xs]) => return e.updateApp! e.appFn! (← visit xs)
  | (``Control.call, #[f, xs]) => return mkApp2 fn (← visit f) (← visit xs)
  | (``List.cons, _) =>
    let some (ty, xs) := e.listLit? | failure
    return partOf?.mkList ty (← xs.mapM visit)
  | (``IdMap.node, #[ty, v, l, r]) => return mkApp4 fn ty (← visit v) (← visit l) (← visit r)
  | (``Prod.mk, #[a, b, x, y]) =>
    if a.isConstOf ``Allocation then return mkApp4 fn a b (← visit x) y
    guard (a.isConstOf ``Nat && b.isConstOf ``Nat)
    return mkApp4 fn a b x (← address y)
  | (``FrameCode.splat, args) =>
    guard (args.size == 5)
    return mkAppN fn (← args.mapM visit)
  | (``Frame.mk, #[id, body, code, pc, ssa, slots, params, handlers, resultSlot]) =>
    guard (body.isAppOfArity ``methodBody 3 && body.appArg! == code)
    let code ← visit code
    return mkAppN fn #[id, body.updateApp! body.appFn! code, code, pc, ← visit ssa,
      ← visit slots, ← visit params, ← visit handlers, resultSlot]
  | (``HeapObject.mk, #[ty, fields, mem, omitted]) =>
    return mkApp4 fn ty (← visit fields) (← visit mem) omitted
  | (``MemoryData.mk, args) =>
    guard (args.size == 6 || args.size == 7)
    let cells ← visitCells args[0]! args[args.size - 3]!
    let owner := args[args.size - 2]!
    let owner ← match owner.getAppFnArgs with
      | (``Option.none, #[_]) => pure owner
      | (``Option.some, #[_, a]) => pure (mkApp owner.appFn! (← address a))
      | _ => failure
    return mkApp3 e.appFn!.appFn!.appFn! cells owner e.appArg!
  | _ => failure
where
  visitCells (storage e : Expr) : Walk Expr := do
    match e.getAppFnArgs with
    | (``copiedCells, _) | (``refCells, _) => return e
    | (``copiedRefCells, _) | (``Cells.clearPadding, _) =>
      guard (cellsFixed? (← read) e).isSome
      return e
    | (``Cells.mk, #[bytes, refs, addresses]) =>
      return mkApp3 e.getAppFn bytes (← visit refs) (← visit addresses)
    | (``Packing.fill, _) =>
      guard (storage.isAppOf ``ElementStorage.union)
      return e
    | (``RawArray.cells, #[_, _]) =>
      guard (plainBackground (← read) storage e)
      return e
    | (``Coding.fill, #[ty, coding, c, off, xs]) =>
      -- These refer to objects by `InnerView.address`, which the caller replaces.
      if (← get).move.isSome && c.isAppOf ``Cells.move then return e
      guard (codingFixed? coding).isSome
      if c.isFVar then
        guard (plainBackground (← read) storage c)
        return e
      return mkAppN e.getAppFn #[ty, coding, ← visitCells storage c, off, xs]
    | _ => failure

/-- `e` with each address moved by `move`. -/
private def moved? (move : Expr → Option Expr) (e : Expr) : Option Expr :=
  (((visit e).run []).run { old := #[], index := #[], pending := #[], next := 0, move := some move }).map (·.1)

/-- Number the other objects in order of first use, before following their fields. -/
private def copy (s : Expr) (heap : Expr) (objects : Array Expr) (call : Bool) : Walk Expr := do
  let mut args := s.getAppArgs
  for i in [6, 5, 9, 3, 4] do
    let x ← if call && (i == 3 || i == 4) then
      pure (mkApp (mkConst ``List.nil [0]) (mkConst (if i == 3 then ``Frame else ``Val)))
    else visit args[i]!
    args := args.set! i x
  let mut copied := Array.replicate (← get).old.size (default : Expr)
  for i in [:objects.size] do
    let some a := (← get).pending[i]? | break
    let j := (← get).index[a]!
    let o ← visit objects[a]!
    copied := if j == copied.size then copied.push o else copied.set! j o
  guard ((← get).pending.size == copied.size)
  if call then
    -- Even an object left in the caller must be fixed by moves of the callee's fresh objects.
    for o in objects do
      let memory := o.getArg! 2
      unless memory.isAppOf ``Option.some do continue
      let md := memory.appArg!
      let cells := md.getArg! 3
      if let some (_, _, c, _, _) := fillParts? cells then
        if c.isFVar || c.isAppOf ``copiedRefCells || c.isAppOf ``Cells.clearPadding then
          guard (plainBackground (← read) (md.getArg! 0) c)
  let small := mkApp heap.appFn! (partOf?.mkList (mkConst ``HeapObject) copied.toList)
  return mkAppN s.getAppFn (args.set! 2 small)

end Canonical

/-- The reachable heap, and the original address of each of its objects. At
calls the waiting frames and exceptions belong to the caller. `facts` are those of `fixedFacts`. -/
def canonical? (s : Expr) (globals : Nat) (fixed : Array Nat) (call : Bool) (facts : List (Expr × Expr)) : Option (Expr × Array Nat) := do
  guard (s.isAppOfArity ``State.mk 10)
  let heap := s.getArg! 2
  guard (heap.isAppOfArity ``Array.mk 2)
  let (_, objects) ← heap.appArg!.listLit?
  let objects := objects.toArray
  let keep := fixed.foldl (fun n a => max n (a + 1)) globals
  guard (keep ≤ objects.size)
  let mut pending := Array.range globals
  let mut old := pending ++ Array.replicate (keep - globals) objects.size
  let mut index := old ++ Array.replicate (objects.size - keep) objects.size
  for a in fixed do
    if index[a]! == objects.size then
      old := old.set! a a
      index := index.set! a a
      pending := pending.push a
  let (small, addresses) ← ((Canonical.copy s heap objects call).run facts).run { old, index, pending, next := globals }
  return (small, addresses.old)

/-! ## Certificates for moving a normalized state -/

namespace Certify

private def keep (n : Nat) (f : Nat → Nat) (i : Nat) := if i < n then i else f i

private theorem keep_session (w : World) (n : Nat) (f : Nat → Nat) (h : w.heap.length ≤ n) :
    ∀ i, i < w.heap.length → keep n f i = i :=
  fun _ hi => ite_eq_left (Nat.lt_of_lt_of_le hi h)

private theorem fixed {α : Type} (n : Nat) (x : α) (g : (Nat → Nat) → α)
    (h : ∀ f, g (keep n f) = x) : ∀ f, (∀ i, i < n → f i = i) → g f = x := by
  intro f hf
  have e : keep n f = f := by
    funext i
    unfold keep
    split
    · exact (hf i ‹_›).symm
    · rfl
  exact e ▸ h f

private theorem move_cells (f : Nat → Nat) (size : Nat) (l : Layout) (c : Cells)
    (h : Cells.Fit size l c) (hr : refOffsets l = []) : c.move f = c := by
  obtain ⟨_, refs, addresses⟩ := c
  obtain ⟨rfl, rfl⟩ : refs = .empty ∧ addresses = .empty := h.2.1 hr
  rfl

/-- Only symbolic vector cells and code need an equality other than reduction.
Build a constructor term with one variable per such equality. -/
private abbrev Build := StateT (Array Expr) M

private def slot (h : Expr) : Build Expr := do
  let i := (← get).size
  modify (·.push h)
  return mkBVar i

private def prove (build : Build Expr) : M (Expr × Expr) := do
  let (t, hs) ← build.run #[]
  if hs.isEmpty then return (t, ← mkEqRefl t)
  let mut fn := t
  let mut values := #[]
  for h in hs do
    let some (ty, _, v) := (← inferType h).eq? | throwError "expected a movement equality"
    fn := .lam `x ty fn .default
    values := values.push v
  let mut proof ← mkEqRefl fn
  for h in hs.reverse do proof ← mkCongr proof h
  return (t.instantiate values, proof)

/-- Moving the references of a coding moves the addresses that it has as a parameter. -/
def codingRefs (E family : Expr) : MetaM Expr := do
  let addressTy := Expr.forallE `a (mkConst ``Nat) (mkConst ``Nat) .default
  withLocalDeclsDND #[(`f, addressTy), (`g, addressTy)] fun xs => do
    let #[f, g] := xs | throwError "unexpected variables"
    let composed := .lam `a (mkConst ``Nat) (mkApp f (mkApp g (.bvar 0))) .default
    mkLambdaFVars xs (← mkEqRefl (mkApp2 (mkConst ``Coding.refs) E (family.beta #[composed])))

/-- The size of an element and its bytes do not depend on the addresses. -/
def codingFields (E family : Expr) : MetaM (List (Name × Expr)) := do
  let addressTy := Expr.forallE `a (mkConst ``Nat) (mkConst ``Nat) .default
  let same (field : Name) := withLocalDeclD `g addressTy fun g => do mkLambdaFVars #[g] (← mkEqRefl (mkApp2 (mkConst field) E (family.beta #[g])))
  return [(`size, ← same ``Coding.size), (`bytes, ← same ``Coding.bytes), (`refs, ← codingRefs E family)]

private def object (w heap f : Expr) (i : Nat) (o : Expr) : Build Expr := do
  let moved := mkApp2 (mkConst ``HeapObject.move) f o
  let memory := o.getArg! 2
  unless memory.isAppOf ``Option.some do return moved
  let cells := memory.appArg!.getArg! 3
  unless (fillParts? cells).isSome || cells.isAppOf ``refCells do return moved
  let some m := memoryAt? heap (mkNatLit i) | throwError "unknown vector storage"
  let h ← if let (``refCells, #[E, val, slots]) := cells.getAppFnArgs then do
    let fixed ← withLocalDeclD `x E fun x => mkLambdaFVars #[x] (rflE (mkConst ``Val) (mkApp val x))
    pure (mkApp5 (mkConst ``refCells_move) E f val slots fixed)
  else if noRefs m.layout then do
    let some e ← m.elements? w | throwError "unknown vector elements"
    let facts := (← getLCtx).foldl (init := []) fun hs d =>
      if d.userName != holdsFor && d.type.isAppOf ``Cells.Fit then d.toExpr :: hs else hs
    let fit ← fitCells w m.size m.layout m.cells e facts
    applyTo ``move_cells [(`f, f), (`size, m.size), (`l, m.layout), (`c, m.cells), (`h, fit)]
  else if let some h := cellsFixed? (← fixedFacts) m.cells then pure (mkApp3 (mkConst ``Cells.Fixed.at) m.cells h f)
  else do
    let #[E, C, c, off, xs] := m.cells.getAppArgs | throwError "unknown vector elements"
    if let (``Cells.move, #[g, c]) := c.getAppFnArgs then
      let addressTy := Expr.forallE `a (mkConst ``Nat) (mkConst ``Nat) .default
      let family := Expr.lam `g addressTy (C.abstract #[g]) .default
      let g' := .lam `a (mkConst ``Nat) (mkApp f (mkApp g (.bvar 0))) .default
      let same := .lam `a (mkConst ``Nat) (rflE (mkConst ``Nat) (mkApp f (mkApp g (.bvar 0)))) .default
      pure (mkAppN (mkConst ``Inner.move_fill) #[E, family, f, g, g', same, ← mkEqRefl (mkApp2 (mkConst ``Coding.size) E C),
        ← mkEqRefl (mkApp2 (mkConst ``Coding.bytes) E C), ← codingRefs E family, c, off, xs])
    else applyTo ``move_fill [(`f, f), (`E, E), (`C, C), (`c, c), (`off, off), (`xs, xs)]
  let md ← kw (mkApp2 (mkConst ``MemoryData.move) f m.md)
  let md := mkAppN md.getAppFn (md.getAppArgs.set! 3 (← slot h))
  let o ← kw moved
  return mkAppN o.getAppFn (o.getAppArgs.set! 2 (mkApp memory.appFn! md))

private def frames (w hw f hf frames rest : Expr) : Build Expr := do
  let some (ty, xs) := frames.listLit? | throwError "expected normalized frames"
  let mut result := rest
  for fr in xs.reverse do
    let h := mkAppN (mkConst ``World.Closed.methodBody_move) #[w, hw, f, hf, fr.getArg! 0, fr.getArg! 2]
    let moved ← kw (mkApp2 (mkConst ``Frame.move) f fr)
    let fr := mkAppN moved.getAppFn (moved.getAppArgs.set! 1 (← slot h))
    result := mkApp3 (mkConst ``List.cons [0]) ty fr result
  return result

private def objects (heap : Expr) : M (Array Expr) := do
  let some (_, xs) := heap.appArg!.listLit? | throwError "expected a normalized heap"
  return xs.toArray

private def array (xs : Array Expr) :=
  let ty := mkConst ``HeapObject
  mkApp2 (mkConst ``Array.mk [0]) ty (partOf?.mkList ty xs.toList)

end Certify

open Certify in
def callerClosed (s hw : Expr) : M (Expr × Expr) := do
  let w := s.getArg! 0
  let heap := s.getArg! 2
  let rest := s.getArg! 3
  let known? ← (← get).closedHeaps[heap]?.filterM fun h => inScope h
  let xs ← objects heap
  let n := mkNatLit xs.size
  let hn ← mkDecideProof (mkNatLE (mkNatLit (← read).globals) n)
  withLocalDeclD `f (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) fun f => do
    let g := mkApp2 (mkConst ``keep) n f
    let hf := mkApp4 (mkConst ``keep_session) w n f hn
    let (_, hr) ← prove (frames w hw g hf rest (mkApp (mkConst ``List.nil [0]) (mkConst ``Frame)))
    let close (x : Expr) (map move : Name) (h : Expr) : MetaM Expr := do
      let act ← mkAppM map #[mkApp (mkConst move) f, x]
      return mkAppN (mkConst ``fixed) #[← inferType x, n, x, ← mkLambdaFVars #[f] act, ← mkLambdaFVars #[f] h]
    let closedRest ← close rest ``List.map ``Frame.move hr
    if let some h := known? then return (h, closedRest)
    let (_, hb) ← prove do
      let mut out := #[]
      for i in [:xs.size] do out := out.push (← object w heap g i xs[i]!)
      return array out
    let closedHeap ← close heap ``Array.map ``HeapObject.move hb
    modify fun st => { st with closedHeaps := st.closedHeaps.insert heap closedHeap }
    return (closedHeap, closedRest)

open Certify in
def reducePlaced (p rest s hs hw : Expr) : M (Expr × Expr) := do
  let w := s.getArg! 0
  let heap := s.getArg! 2
  let f := mkApp (mkConst ``Placement.addr) p
  let hf := mkApp3 (mkConst ``Placement.Good.session) p w hs
  let placed := mkApp3 (mkConst ``State.place) s p rest
  let xs ← objects heap
  let big ← objects (← kw (mkApp (mkConst ``Placement.big) p))
  let (raw, h) ← prove do
    let mut out := big
    for i in [:xs.size] do
      let some a := (← kw (mkApp f (mkNatLit i))).rawNatLit? | throwError "unknown object address"
      let o ← object w heap f i xs[i]!
      out := if a < out.size then out.set! a o else out.push o
    let fs ← frames w hw f hf (s.getArg! 3) rest
    let t ← kw placed
    return mkAppN t.getAppFn ((t.getAppArgs.set! 2 (array out)).set! 3 fs)
  let (v, stuck) ← nfState raw
  if let some atom := stuck then throwError "could not normalize a placed state, stuck at{indentExpr atom}"
  return (v, asProof (eqE stateTy placed v) h)

/-- Size is independent of the encoding of a vector's elements. -/
theorem sizeBits_map {α β : Type} (f : α → β) (xs : Array α) : sizeBits xs = sizeBits (xs.map f) := by
  simp [sizeBits]

private theorem capacity_bits {n : Nat} {b : BitVec 64} (h : b.toInt = n) : b = BitVec.ofInt 64 n := by
  rw [← h, BitVec.ofInt_toInt]

private theorem capacity_of_bits {b : BitVec 64} (h : b.toInt = (b.toInt.toNat : Nat)) :
    BitVec.ofInt 64 (b.toInt.toNat : Nat) = b ∧ BitVec.ofNat 64 b.toInt.toNat = b := by
  have := (capacity_bits h).symm
  exact ⟨this, by rwa [BitVec.ofInt_natCast] at this⟩

/-- The state `t` after a call, where a number that came back as the length of a memory is the number that the caller
asked for. -/
def withAskedLengths (known : Known) (t : Expr) : M (Expr × Expr) := do
  let asked? (e : Expr) : Option (Expr × Bool) := do
    let (n, signed) ← match e.getAppFnArgs with
      | (``BitVec.ofInt, #[_, n]) => if n.isAppOfArity ``Nat.cast 3 then some (n.appArg!, true) else none
      | (``BitVec.ofNat, #[_, n]) => some (n, false)
      | _ => none
    let n := if n.isAppOfArity ``count 1 then n.appArg! else n
    guard (n.isAppOfArity ``Int.toNat 1 && n.appArg!.isAppOfArity ``BitVec.toInt 2)
    return (n.appArg!.appArg!, signed)
  let mut now := t
  let mut equal := rflE stateTy t
  for e in ← subterms t (fun e => (asked? e).isSome && !e.hasLooseBVars) do
    let some (b, signed) := asked? e | continue
    unless ← isDefEq (← inferType b) (mkApp (mkConst ``BitVec) (mkNatLit 64)) do continue
    let n := mkApp (mkConst ``Int.toNat) (toIntE b)
    let some h ← prove? known (mkIntEq (toIntE b) (natToInt n)) | continue
    let F ← withLocalDeclD `x (mkApp (mkConst ``BitVec) (mkNatLit 64)) fun x =>
      mkLambdaFVars #[x] (now.replace fun a => if a == e then some x else none)
    let next := F.beta #[b]
    let both := mkApp2 (mkConst ``capacity_of_bits) b h
    let same := asProof (← mkEq e b) (← mkAppM (if signed then ``And.left else ``And.right) #[both])
    equal := transE stateTy t now next equal (← mkCongrArg F same)
    now := next
  return (now, equal)

/-- The vectors at `addresses` with their size, capacity and first element as functions of the elements and the
memory they lie in. A run may keep each of these in registers of their own. -/
def relatedStorage (s : Expr) (addresses : Array Expr) (known : Known) : M (Expr × Expr) := do
  let mut t := s
  let mut equal := rflE stateTy s
  -- `f x` with `x` for the number `b` where it is the content of a field or a register.
  let withBits (b : Expr) (f : (Expr → Expr) → Expr) : MetaM Expr := withLocalDeclD `x (mkApp (mkConst ``BitVec) (mkNatLit 64)) fun x =>
    mkLambdaFVars #[x] (f fun e => e.replace fun e => if e.isAppOfArity ``Val.bits 3 && e.appArg! == b then some (mkApp e.appFn! x) else none)
  -- A returned memory can carry a separate register for its capacity.
  -- The same call theorem must apply before and after a reallocation.
  for a in addresses do
    let some mem := (vectorAt? (t.getArg! 2) a).map (·.2.2) <|> memoryAt? (t.getArg! 2) a | continue
    let some (_, field :: _) := (mem.o.getArg! 1).appArg!.listLit? | continue
    unless field.isAppOf ``Option.some && field.appArg!.isAppOf ``Val.bits do continue
    let b := field.appArg!.appArg!
    let length := natToInt mem.length
    let capacity := mkApp2 (mkConst ``BitVec.ofInt) (mkNatLit 64) length
    unless b.hasFVar && b != capacity do continue
    let some h ← prove? known (mkIntEq (toIntE b) length) | continue
    let F ← withBits b fun set => t.replace fun e => if e == mem.o then
        some (mkAppN e.getAppFn (e.getAppArgs.modify 1 set)) else none
    let next := F.beta #[capacity]
    let hb := mkApp3 (mkConst ``capacity_bits) mem.length b h
    equal := transE stateTy s t next equal (← mkCongrArg F hb)
    t := next
  for a in addresses do
    let some (n, p, mem) := vectorAt? (t.getArg! 2) a | continue
    let some (E, _, _, off, xs) := fillParts? mem.cells | continue
    let bits := mkApp2 (mkConst ``sizeBits) E xs
    if n.hasFVar && n != bits then
      let size := mkApp2 (mkConst ``Array.size [0]) E xs
      if let some h ← prove? known (mkIntEq (toIntE n) (natToInt size)) then
        let F ← withBits n fun set => set t
        let next := F.beta #[bits]
        let hn := mkApp4 (mkConst ``size_eq) E xs n h
        equal := transE stateTy s t next equal (← mkCongrArg F hn)
        t := next
    let some first := mem.position? p | continue
    if first != off && off.isFVar then
      if let some h ← prove? known (mkNatEq off first) then
        let F ← mkLambdaFVars #[off] t
        let next := F.beta #[first]
        equal := transE stateTy s t next equal (← mkCongrArg F h)
        t := next
  return (t, equal)

/-- The state `s` where the length of each memory that belongs to no array is the size of its contents, and a proof that it is `s`. -/
def withMemorySizes (s : Expr) (known : Known) : M (Expr × Expr) := do
  let some objects := knownObjects? (s.getArg! 2) | return (s, rflE stateTy s)
  let places := (List.range' (← read).globals (objects.length - (← read).globals)).map mkNatLit
  let owned := places.filterMap fun a => (arrayAt? (s.getArg! 2) a).map fun (_, _, mem) => mem.a
  let mut t := s
  let mut equal := rflE stateTy s
  for a in places do
    if owned.contains a then continue
    let some mem := memoryAt? (t.getArg! 2) a | continue
    let some (E, _, _, _, xs) := fillParts? mem.cells | continue
    let (``count, #[n]) := mem.length.getAppFnArgs | continue
    let size := mkApp2 (mkConst ``Array.size [0]) E xs
    if n == size then continue
    let some h ← prove? known (mkNatEq n size) | continue
    let F ← withLocalDeclD `n (mkConst ``Nat) fun x => do
      let o := mem.o.replace fun e => if e == mem.length then some (mkApp mem.length.appFn! x) else none
      let heap := t.getArg! 2
      let some i := a.nat? <|> a.rawNatLit? | throwError "no object"
      mkLambdaFVars #[x] (mkAppN t.getAppFn (t.getAppArgs.set! 2 (mkApp heap.appFn! (replaceInList heap.appArg! i o))))
    let next := F.beta #[size]
    equal := transE stateTy s t next equal (← mkCongrArg F h)
    t := next
  return (t, equal)

/-- Use the array stored in the heap for its size as well as its elements, also where an argument of the call is the
same number. -/
def encodedSizes (s : Expr) (known : Known) : M (Expr × Expr) := do
  let arguments ← subterms (s.getArg! 6) (·.isAppOfArity ``Val.obj 1)
  let (t₀, equal₀) ← relatedStorage s (arguments.map (·.appArg!)) known
  let (t₁, equal₁) ← withMemorySizes t₀ known
  let mut t := t₁
  let mut equal := transE stateTy s t₀ t₁ equal₀ equal₁
  let numbers := (← subterms (t.getArg! 6) fun e => e.isAppOfArity ``Val.bits 3 &&
    ((e.getArg! 1).nat? <|> (e.getArg! 1).rawNatLit?) == some 64).map (·.appArg!)
  for a in arguments do
    let some (_, _, mem) := vectorAt? (t.getArg! 2) a.appArg! | continue
    let some (E, _, _, _, xs) := fillParts? mem.cells | continue
    for b in numbers do
      unless b.hasFVar && !b.hasLooseBVars && !b.isAppOf ``sizeBits do continue
      let some h ← prove? known (mkIntEq (toIntE b) (natToInt (mkApp2 (mkConst ``Array.size [0]) E xs))) | continue
      let F ← withLocalDeclD `x (mkApp (mkConst ``BitVec) (mkNatLit 64)) fun x => mkLambdaFVars #[x] <| mkAppN t.getAppFn <|
        t.getAppArgs.modify 6 (·.replace fun e => if e.isAppOfArity ``Val.bits 3 && e.appArg! == b then some (mkApp e.appFn! x) else none)
      let next := F.beta #[mkApp2 (mkConst ``sizeBits) E xs]
      equal := transE stateTy s t next equal (← mkCongrArg F (mkApp4 (mkConst ``size_eq) E xs b h))
      t := next
  -- The caller can pass the cached size of a vector as another argument.
  for (x, value, h) in ← namedNumbers do
    unless value.isAppOf ``sizeBits && (t.getArg! 6).containsFVar x.fvarId! do continue
    let F ← mkLambdaFVars #[x] t
    let next := F.beta #[value]
    equal := transE stateTy s t next equal (← mkCongrArg F h)
    t := next
  for e in ← subterms (s.getArg! 2) (fun e => (fillParts? e).isSome) do
    let (``Array.map, #[α, β, f, xs]) := e.appArg!.getAppFnArgs | continue
    let v := mkApp2 (mkConst ``sizeBits) α xs
    let v' := mkApp2 (mkConst ``sizeBits) β e.appArg!
    unless (t.getArg! 2).find? (· == v) |>.isSome do continue
    let F ← withLocalDeclD `n (mkApp (mkConst ``BitVec) (mkNatLit 64)) fun x => do
      mkLambdaFVars #[x] (t.replace fun e => if e == v then some x else none)
    let next := F.beta #[v']
    let h ← mkCongrArg F (mkApp4 (mkConst ``sizeBits_map) α β f xs)
    equal := transE stateTy s t next equal h
    t := next
  return (t, equal)

/-- What a theorem about a call can assume about the storage of a vector. Those of the facts that are not true of every
vector have to hold for the caller: a loop may still be filling it. -/
def storageFacts (s : Expr) (holds : Expr → M Bool) : M (Array Expr) := do
  let heap := s.getArg! 2
  let some objects := knownObjects? heap | return #[]
  let mut claims ← vectorFacts s holds
  for a in [(← read).globals:objects.length] do
    let some mem := unknownMemory? heap (mkNatLit a) | continue
    -- A string's bytes are already present. No allocation bounded their length.
    if mem.md.appArg!.isConstOf ``Bool.true then continue
    let some (E, coding, c, off, xs) := fillParts? mem.cells | continue
    let n := mkApp2 (mkConst ``Array.size [0]) E xs
    for p in [mkNatLE (mkNatAdd off n) mem.length, mkNatLE (mkNatMul mem.size mem.length) (mkNatLit (2 ^ 41))] do
      unless claims.contains p do claims := claims.push p
    claims := claims.push (mkApp3 (mkConst ``Cells.Fit) mem.size mem.layout c)
    if let some p := fixedClaim? mem.layout coding c then claims := claims.push p
  for mem in separateMemories heap (← read).globals do
    let some (E, _, _, _, xs) := fillParts? mem.cells | continue
    let full := mkNatEq mem.length (mkApp2 (mkConst ``Array.size [0]) E xs)
    if mem.length.appArg! != full.appArg! && (← holds full) then claims := claims.push full
  return claims

/-- How a number in a call is related to the elements so far of a vector that is still being filled, as in `resize!`. -/
def fillingFacts (shape : Expr) (pattern : Array Expr) (holds : Expr → M Bool) : M (Array Expr) := do
  let s := fillShape shape pattern
  let heap := s.getArg! 2
  let some objects := knownObjects? heap | return #[]
  let n := ((shapeOf heap).run #[]).2.size
  let places := positions shape
  let mut claims := #[]
  for a in [(← read).globals:objects.length] do
    let some (len, _, mem) := vectorAt? heap (mkNatLit a) | continue
    let some (E, _, _, _, xs) := fillParts? mem.cells | continue
    let size := natToInt (mkApp2 (mkConst ``Array.size [0]) E xs)
    if ← holds (mkIntEq (toIntE len) size) then continue
    for i in [n:pattern.size] do
      unless pattern[i]! == atPosition i do continue
      let some (.number tag _) := places[i]?.join | continue
      unless ← isInt64Type tag do continue
      let x := toIntE (atPosition i)
      if let some p ← [mkAnd (mkIntLE (mkIntLit 0) x) (mkIntEq (mkIntAdd x (mkIntLit 1)) size),
          mkIntEq (mkIntAdd x size) (toIntE len)].findM? holds then claims := claims.push p
  return claims

/-- Keep a vector's size, pointer and capacity as functions of its elements and layout.
A separate variable for each copy would lose the equations the memory rules need. -/
def inputPattern (shape : Expr) (ps : Array Expr) (n : Nat) : Array Expr × Array Nat := Id.run do
  let mut pattern := ps
  let mut vary := #[]
  let mut fields := #[]
  let holds := positions shape
  for i in [:n] do
    match holds[i]?.join with
    | some .around | some .length | some .offset | some (.contents ..) =>
      -- The length of a `Memory` that is no vector's is the size of its contents.
      let sized := ps[i]!.isAppOf ``Array.size && ps.contains ps[i]!.appArg!
      if ps[i]!.hasFVar && !sized then
        if let some j := fields.find? fun j => ps[j]! == ps[i]! then
          pattern := pattern.set! i (atPosition j)
        else
          fields := fields.push i
          vary := vary.push i
          pattern := pattern.set! i (atPosition i)
    | _ => pure ()
  for i in [:ps.size] do
    -- One theorem serves calls after any number of NaN choices.
    unless (ps[i]!.hasFVar || holds[i]? matches some (some .nanCount)) && pattern[i]! == ps[i]! do continue
    if i < n || ps[i]!.isAppOf ``sizeBits then
      let v := ps[i]!.replace fun e => (fields.find? (fun j => ps[j]! == e)).map atPosition
      if !v.hasFVar then
        pattern := pattern.set! i v
        continue
    vary := vary.push i
    pattern := pattern.set! i (atPosition i)
  return (pattern, vary.qsort (· < ·))

/-- The arguments and a proof that they meet the requirements of the call. -/
structure Actual where
  xs : Array Expr
  valid : Expr
  deriving Inhabited

/-- A caller can recognize only objects it already has. -/
theorem roots_inside {E : Array Nat} {n : Nat} (h : E.toList.all (fun i => i < n) = true) :
    ∀ a ∈ E, a < n := fun a ha => of_decide_eq_true (List.all_eq_true.mp h a (by simpa using ha))

def heapSize (s : Expr) : Expr := mkApp2 (mkConst ``Array.size [0]) (mkConst ``HeapObject) (s.getArg! 2)

def heapLength (s : Expr) : Nat := (s.getArg! 2).appArg!.listLit?.get!.2.length

/-- A concrete placement's facts, used by calls and loop heads. -/
structure Transport where
  p : Expr
  good : Expr
  plain : Expr
  closed : Expr
  small : Expr
  large : Expr
  rest : Expr
  eq : Expr
  deriving Inhabited

/-- Make the certificate for the proposed small state. -/
def transport (small large : Expr) (addresses : Array Nat) (call : Bool) : M Transport := do
  let cfg ← read
  let p := mkApp2 (mkConst ``Placement.mk) (large.getArg! 2) (toExpr addresses)
  let good := mkApp3 (mkConst ``Placement.good_of_check) p cfg.world (rflE (mkConst ``Bool) (toExpr true))
  let some (plain, closed) := cfg.placement | throwError "this run cannot move objects"
  let rest := if call then large.getArg! 3 else mkApp (mkConst ``List.nil [0]) (mkConst ``Frame)
  let (t, eq) ← reducePlaced p rest small good closed
  unless t == large || (← isDefEq t large) do throwError "the placed state differs from the caller"
  return { p, good, plain, closed, small, large, rest, eq }

def Transport.enough (a : Transport) (s : Expr) : MetaM Expr :=
  mkDecideProof (mkNatLE (mkApp (mkConst ``Placement.n) a.p) (heapSize s))

def Transport.le (a : Transport) (E : Expr) : MetaM Expr := do
  let hf := mkApp3 (mkConst ``Placement.fixes_of_check) a.p E (rflE (mkConst ``Bool) (toExpr true))
  return mkAppN (mkConst ``PlaceLe.of_eq) #[E, a.small, a.large, a.p, a.good, hf, ← a.enough a.small, a.plain, a.closed, a.eq]

private partial def parts (p : Expr) : List Expr :=
  if p.isConstOf ``True then [] else if p.isAppOfArity ``And 2 then p.getArg! 0 :: parts p.appArg! else [p]

/-- Place all of a call's return states in the caller at once, before exploring its continuations. -/
partial def Transport.heads (a : Transport) (T R : Expr) : M (Expr × Expr) := do
  if T.isConstOf ``Empty then return (mkConst ``noHeads, mkApp3 (mkConst ``MovesHeads.empty) a.small a.p a.rest)
  let (X, T') := (T.getArg! 0, T.getArg! 1)
  let (S, tail) := ((R.getArg! 3).appArg!, R.getArg! 4)
  let I := (R.getArg! 3).getArg! 1
  let (tail', htail) ← a.heads T' tail
  withLocalDeclD `x X fun x => withStanding (parts (I.beta #[x])) fun hs => do
    let u ← reduceTuples (S.beta #[x])
    let control := u.getArg! 6
    let hu := mkApp3 (mkConst (if control.isAppOf ``Control.unwinding then ``unfinished_unwinding else ``unfinished_returning)) u control.appArg! (rflE (mkConst ``Control) control)
    let (u', eq) ← reducePlaced a.p a.rest u a.good a.closed
    let over := fun e => do mkLambdaFVars #[x] (← overConjunction hs e)
    let S' ← mkLambdaFVars #[x] u'
    let h := mkAppN (mkConst ``MovesHeads.holding) #[X, T', a.small, a.p, a.rest, I, S, S', tail, tail', ← over hu,
      ← over (rflE (mkConst ``World) (u.getArg! 0)), ← over (rflE (mkConst ``Config) (u.getArg! 1)), ← over (← a.enough u), ← over eq, htail]
    return (elimE X T' (mkApp3 (mkConst ``Holding) X I S') tail', h)

/-- A theorem about the small call, applied at this occurrence. -/
def Transport.call (a : Transport) (m : Goal) (c : Callee) (x valid r : Expr) (same? : Option Expr := none) : M (Expr × Expr) := do
  let R ← reduceTuples (c.R.beta #[x])
  let (R', moves) ← a.heads c.T R
  let he := mkApp3 (mkConst ``roots_inside) m.E (heapSize a.large) (rflE (mkConst ``Bool) (toExpr true))
  let (hb, hr) ← callerClosed a.large a.closed
  let ht ← mkEqSymm a.eq
  let h := c.prove.beta #[m.q, x, valid]
  let h ← match same? with
    | none => pure h
    | some same => mkEqMP (← mkCongrArg (← whnfR (← inferType h)).appFn! same) h
  let proof := mkAppN (mkConst ``Does.place) #[c.T, m.E, m.q, R, R', a.small, a.large, r, a.p, a.rest,
    a.good, ← a.enough a.small, a.plain, a.closed, he, hb, hr, ht, moves, h]
  return (R', proof)

/-- For each Boolean in the state where a call is over or paths meet: what this path knows about the variables in `root` and
the others may not. After `1 ≤ i && i ≤ n` has become one number, its value still gives the range of `i`. -/
def conditionsOfBooleans (known : Known) (shape : Expr) (ps : Array Expr) (root : LocalContext) : M (Array Expr) := do
  let holds := positions shape
  let mut claims := #[]
  for i in [0:ps.size] do
    let some (.number tag _) := holds[i]?.join | continue
    unless ← isBoolType tag do continue
    for v in [true, false] do
      let here ← if ps[i]! == byte (if v then 1 else 0) then pure known else
        match storedCondition? ps[i]! with
        | some (q, _) => if q.hasFVar then pure (((decided q v q).1, v, q) :: known) else continue
        | none => continue
      for (q, sign, h) in here do
        if h.isFVar && root.contains h.fvarId! then continue
        let q ← throughNames q
        unless q.hasAnyFVar (!root.contains ·) do
          claims := claims.push (mkApp3 (mkConst ``OnlyIf) (atPosition i) (toExpr v) (if sign then q else neg q))
  return claims
where
  /-- `e` with the value of each number that has a name. -/
  throughNames (e : Expr) : M Expr := return (← namedNumbers).foldr (init := e) fun (x, value, _) e => e.replaceFVar x value

/-- Where a shape has the length of a memory. -/
def MemoryAt.lengthPosition? (mem : MemoryAt) : Option Nat := do
  guard (mem.length.isAppOf ``count)
  mem.length.appArg!.rawNatLit?

/-- Where a shape has the field of a memory that Julia's code reads its length from. -/
def MemoryAt.capacityPosition? (mem : MemoryAt) : Option Nat := do
  let (_, field :: _) ← (mem.o.getArg! 1).appArg!.listLit? | none
  guard (field.isAppOf ``Option.some && field.appArg!.isAppOf ``Val.bits)
  field.appArg!.appArg!.rawNatLit?

/-- Where the state of a heap says how a vector lies in memory. -/
structure StoragePositions where
  size : Nat
  /-- The type of the elements. -/
  element : Expr
  contents : Nat
  /-- The length of its memory, the number of its first element in the memory's bytes and in the pointer, and the capacity
  that Julia keeps with the memory. -/
  hidden : Array Nat

def storagePositions (shape : Expr) (globals : Nat) : Array StoragePositions := Id.run do
  let heap := shape.getArg! 2
  let some (_, objects) := heap.appArg!.listLit? | return #[]
  (Array.range' globals (objects.length - globals)).filterMap fun a => do
    let (n, p, mem) ← vectorAt? heap (mkNatLit a)
    let (element, _, _, off, xs) ← fillParts? mem.cells
    return {
      size := ← n.rawNatLit?, element, contents := ← xs.rawNatLit?
      hidden := #[mem.lengthPosition?, off.rawNatLit?, (mem.position? p).bind (·.rawNatLit?), mem.capacityPosition?].filterMap id }

/-- Julia does not promise how much memory a vector has after a call, and where in it the elements start. So a number
that the call computed for one of these gets a variable, and the other places that hold it are functions of that variable.
The memory of a vector that fills it, such as a copy, has a length that the caller knows: these positions are `full`. -/
def storagePattern (storage : Array StoragePositions) (ps : Array Expr) (vary fixed full : Array Nat) : Array Expr × Array Nat := Id.run do
  let mut pattern := ps
  let mut vary := vary
  for { size, element, contents, hidden := positions } in storage do
    let sizeOf (xs : Expr) := mkApp2 (mkConst ``sizeBits) element xs
    if vary.contains contents && !fixed.contains size && ps[size]! == sizeOf ps[contents]! then
      pattern := pattern.set! size (sizeOf (atPosition contents))
      vary := vary.filter (· != size)
    for j in positions, k in [0:positions.size] do
      unless ps[j]!.hasFVar && !fixed.contains j do continue
      let same? (e : Expr) := (positions.extract 0 k).find? (ps[·]! == e)
      let p := (same? ps[j]!).map atPosition |>.getD <| ps[j]!.replace fun e =>
        if e.isAppOfArity ``count 1 then (same? e.appArg!).map (mkApp e.appFn! <| atPosition ·) else none
      if p.hasFVar then
        unless vary.contains j || ps[j]!.isFVar || full.contains j do vary := vary.push j
      else if vary.any fun i => (p.find? (· == atPosition i)).isSome then
        pattern := pattern.set! j p
        vary := vary.filter (· != j)
  return (pattern, vary.qsort (· < ·))

/-- `pattern` and `vary`, where the length of each memory that belongs to no array is the size of its contents, also after a call
that changed these. -/
def memoryPattern (shape : Expr) (globals : Nat) (ps pattern : Array Expr) (vary : Array Nat) : Array Expr × Array Nat := Id.run do
  let mut pattern := pattern
  let mut vary := vary
  for mem in separateMemories (shape.getArg! 2) globals do
    let some (E, _, _, _, xs) := fillParts? mem.cells | continue
    let some i := xs.rawNatLit? | continue
    unless vary.contains i do continue
    let sizeOf (xs : Expr) := mkApp2 (mkConst ``Array.size [0]) E xs
    for j in #[mem.lengthPosition?, mem.capacityPosition?].filterMap id do
      let p := ps[j]!.replace fun e => if e == sizeOf ps[i]! then some (sizeOf (atPosition i)) else none
      if p == ps[j]! then continue
      pattern := pattern.set! j p
      vary := vary.filter (· != j)
  return (pattern, vary)

/-! ### Objects of the elements of an array

`Inner.lean` explains the heap of such a run. Here are its steps: an object of an element becomes known when the program gets a
reference to it, and it is put back before a loop goes on. -/

namespace Inner

open Certify

/-- `Source`, in the program that makes the proofs. -/
inductive From where
  | old (i : Nat)
  | new (r : Nat)
  | opened (o : Opened)
  deriving Inhabited

def addressesTy : Expr := .forallE `a (mkConst ``Nat) (mkConst ``Nat) .default
def objectTy : Expr := mkConst ``HeapObject
def objectsTy : Expr := mkApp (mkConst ``List [0]) objectTy
def keyTy : Expr := mkApp (mkConst ``Option [0]) (mkConst ``Nat)
def keysTy : Expr := mkApp (mkConst ``List [0]) keyTy
def noKey : Expr := mkApp (mkConst ``Option.none [0]) (mkConst ``Nat)
def someKey (a : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Nat) a

def append (α xs ys : Expr) : Expr :=
  let list := mkApp (mkConst ``List [0]) α
  mkApp6 (mkConst ``HAppend.hAppend [0,0,0]) list list list
    (mkApp2 (mkConst ``instHAppendOfAppend [0]) list (mkApp (mkConst ``List.instAppend [0]) α)) xs ys

/-- The first objects of a state that stay where they are: those of the session and of the arguments. -/
def _root_.J2L.Import.InnerView.fixed (v : InnerView) : Nat := v.session + v.own

def _root_.J2L.Import.InnerView.keysWith (v : InnerView) (opened : Array (Option Opened)) : Expr :=
  append keyTy (mkApp2 (mkConst ``startKeys) (mkNatLit v.session) (mkNatLit v.own))
    (partOf?.mkList keyTy (opened.toList.map fun o => o.elim noKey fun o => someKey o.place))

def openedAfter (v : InnerView) (from_ : Array From) : Array (Option Opened) :=
  (from_.extract v.fixed from_.size).map fun
    | .old i => v.opened[i - v.fixed]!
    | .new _ => none
    | .opened o => some o

def _root_.J2L.Import.InnerView.keysAfter (v : InnerView) (from_ : Array From) : Expr := v.keysWith (openedAfter v from_)

/-- The known objects that `e` refers to. -/
def references (e : Expr) : Array Nat := Id.run do
  let mut found := #[]
  let mut todo := [e]
  let mut seen : Std.HashSet Expr := {}
  repeat
    let e :: rest := todo | break
    todo := rest
    if seen.contains e then continue
    seen := seen.insert e
    match e.getAppFnArgs with
    | (``Val.obj, #[a]) | (``Allocation.object, #[a]) =>
      if let some i := a.nat? <|> a.rawNatLit? then unless found.contains i do found := found.push i
    | (``JType.dt, _) | (``methodBody, _) => pure ()
    | _ => if e.isApp then todo := e.getAppArgs.toList ++ todo
  return found

/-- The objects that the roots `es` reach, in order of first use, among `objects`. -/
partial def reach (objects : Array Expr) (es : Array Expr) : Array Nat := Id.run do
  let mut found := #[]
  let mut i := 0
  for e in es do for a in references e do unless found.contains a do found := found.push a
  while i < found.size do
    if let some o := objects[found[i]!]? then
      for a in references o do unless found.contains a do found := found.push a
    i := i + 1
  return found

/-- What the head of a loop keeps: the objects made in the run that its frames can reach. -/
def headSources (v : InnerView) (s : Expr) : Option (Array From) := do
  let (known, _, news) ← heapParts? (s.getArg! 2)
  let a := s.getAppArgs
  let made := (reach known #[a[3]!, a[4]!, a[5]!, a[6]!]).filter fun i => v.fixed ≤ i && v.opened[i - v.fixed]!.isNone
  return (Array.range v.fixed ++ made).map From.old ++ (Array.range news.size).map From.new

/-- The proof of `HeapObject.move f o = (home[a]?.getD default).move g` for the object `a` of `home` that is `o`, where
`hf : (fun a => f (g' a)) = g`. `memory` proves that `g'` gives the address of the memory, for a vector. -/
def openProof (o : Opened) (f g' g hf : Expr) (memory : Expr) : M Expr := do
  let type := (← inferType o.good).headBeta
  let given := [(`h, o.good), (`hf, hf), (`f, f), (`g, g), (`g', g')]
  match type.getAppFnArgs with
  | (``RawObject.Good, #[t, E, vals, good, lo, home, r]) =>
    let family := vals.appFn!
    let moved ← withLocalDeclsDND #[(`f, addressesTy), (`g, addressesTy), (`e, E)] fun xs => do
      let composed := .lam `a (mkConst ``Nat) (mkApp xs[0]! (mkApp xs[1]! (.bvar 0))) .default
      mkLambdaFVars xs (← mkEqRefl ((family.beta #[composed, xs[2]!])))
    applyTo ``RawObject.Good.open (given ++ [(`t, t), (`E, E), (`vals, family), (`good, good), (`lo, lo), (`home, home), (`r, r), (`moved, moved)])
  | (``RawArray.Good, #[w, α, _, E, C, l, st, z, good, lo, home, r]) =>
    let j := (← inferType memory).appArg!
    let given := given ++ [(`w, w), (`α, α), (`E, E), (`l, l), (`st, st), (`z, z), (`good, good), (`lo, lo), (`home, home), (`r, r),
      (`j, j), (`hj, memory)]
    unless o.memory do return ← applyTo ``RawArray.Good.open (given ++ [(`C, C.appFn!)])
    applyTo ``RawArray.Good.openCells (given ++ [(`C, C.appFn!)] ++ (← codingFields E C.appFn!))
  | _ => throwError "unknown objects of an element:{indentExpr type}"

/-- The object that `openProof` is about, in normal form. -/
def openObject (proof : Expr) : M Expr := do
  let some (_, lhs, _) := (← inferType proof).eq? | throwError "expected a movement equality"
  let o ← Core.betaReduce lhs.appArg!
  let (o, stuck) ← (nf objectTy o).run none
  if stuck.isSome then throwError "an object of an element is not known"
  return o

/-- `moved = target`, where `h` proves this for other forms of the addresses in `target`: `hf : f = address` and, for the terms in
`places`, a proof that what moving gives is the address there. `marked` is `target` with these terms. `fill` puts in what does not
change. -/
def movedEq (ty moved h marked address hf : Expr) (places : List (Expr × Expr))
    (fill : Expr → Expr := id) : MetaM Expr := do
  let F ← withLocalDeclsDND (places.toArray.map fun _ => (`a, mkConst ``Nat)) fun xs => do
    let body := marked.replace fun e => (places.findIdx? (·.1 == e)).map (xs[·]!)
    mkLambdaFVars xs body
  let F := fill (Expr.lam `g addressesTy (F.abstract #[address]) .default)
  let f := (← inferType hf).appFn!.appArg!
  let mut equal := mkAppN (mkConst ``congrArg [1,1]) #[addressesTy, ← inferType (F.beta #[address]), f, address, F, hf]
  let mut before := #[f]
  let mut after := #[address]
  for (_, h) in places do
    let some (_, a, b) := (← inferType h).eq? | throwError "expected an equality of addresses"
    before := before.push a
    after := after.push b
    equal ← mkCongr equal h
  let (first, target) := (F.beta before, F.beta after)
  return transE ty moved first target (asProof (eqE ty moved first) h) (asProof (eqE ty first target) equal)

def each (P : Expr) (proofs : List (Expr × Expr)) : Expr :=
  asProof P (proofs.foldr (init := (mkConst ``True, mkConst ``True.intro)) fun (p, h) (q, h') => (mkAnd p q, mkApp4 (mkConst ``And.intro) p q h h')).2

/-- The place `σ a = i` of the known object `i`, which is the object `a` of `home`. -/
def addressOf (v : InnerView) (i : Nat) (a : Expr) : M Expr := do
  let h ← applyTo ``View.address [(`home, v.home), (`keys, v.keys), (`σ, v.address), (`v, v.view), (`hσ, v.addressEq), (`i, mkNatLit i), (`a, a)]
  return asProof (mkNatEq (mkApp v.address a) (mkNatLit i)) h

def openedAt (v : InnerView) (i : Nat) : Option Opened := do
  guard (v.fixed ≤ i)
  (v.opened[i - v.fixed]?).join

/-- The place of the memory of the vector at `i`, or of the vector whose memory is there. -/
def memoryPlace (v : InnerView) (o : Opened) (i : Nat) : M Expr := do
  if (← inferType o.good).headBeta.isAppOf ``RawObject.Good then return default
  let j := if o.memory then i else i + 1
  let some m := openedAt v j | throwError "a vector without its memory"
  addressOf v j m.place

def sourcesE (from_ : Array From) : Expr := partOf?.mkList (mkConst ``Source) <| from_.toList.map fun
  | .old i => mkApp (mkConst ``Source.old) (mkNatLit i)
  | .new r => mkApp (mkConst ``Source.new) (mkNatLit r)
  | .opened o => mkApp (mkConst ``Source.opened) o.place

/-- The requirements for going from the view `v` of `known` and `news` to the sources `from_`. -/
def refocusProof (v : InnerView) (known news : Array Expr) (from_ : Array From) : M Expr := do
  let w := (← read).world
  let fromE := sourcesE from_
  let n := v.fixed + v.opened.size
  let keysLength := mkApp2 (mkConst ``List.length [0]) keyTy v.keys
  let opens := from_.toList.filterMap fun | .opened o => some o | _ => none
  let openeds := mkApp (mkConst ``Source.openeds) fromE
  let inside (o : Opened) : M Expr := do
    let h ← if (← inferType o.good).headBeta.isAppOf ``RawObject.Good then mkAppM ``RawObject.Good.inside #[o.good]
      else mkAppM ``RawArray.Good.inside #[o.good] >>= fun h => mkAppM (if o.memory then ``And.right else ``And.left) #[h]
    return asProof (mkNatLT o.place (mkApp2 (mkConst ``Array.size [0]) objectTy v.home)) h
  let notIn (a keys : Expr) := mkApp (mkConst ``Not) (mkApp5 (mkConst ``Membership.mem [0,0]) keyTy keysTy
    (mkApp (mkConst ``List.instMembership [0]) keyTy) keys (someKey a))
  let apart (o : Opened) : M Expr := do
    let own := if (← inferType o.good).headBeta.isAppOf ``RawObject.Good then ``RawObject.Good.own
      else if o.memory then ``RawArray.Good.ownMemory else ``RawArray.Good.own
    let start ← applyTo ``Start.apart [(`n, mkNatLit v.session), (`k, mkNatLit v.own), (`a, o.place), (`lo, ← mkAppM own #[o.good])]
    let mut h := mkApp (mkConst ``apart_nil) o.place
    for other in v.opened.reverse do
      h ← match other with
        | none => mkAppM ``apart_none #[h]
        | some other => do
          let q := mkApp (mkConst ``Not) (mkNatEq o.place other.place)
          let some different ← (← standing).findM? fun h => return (← inferType h) == q | throwError "two elements can be the same object"
          mkAppM ``apart_some #[different, h]
    mkAppM ``apart_append #[start, h]
  let opened ← opens.mapM fun o => do
    let (p, q) := (mkNatLT o.place (mkApp2 (mkConst ``Array.size [0]) objectTy v.home), notIn o.place v.keys)
    return (mkAnd p q, mkApp4 (mkConst ``And.intro) p q (← inside o) (asProof q (← apart o)))
  let insideOrNot ← withLocalDeclD `a (mkConst ``Nat) fun a => do
    mkLambdaFVars #[a] (mkAnd (mkNatLT a (mkApp2 (mkConst ``Array.size [0]) objectTy v.home)) (notIn a v.keys))
  let different ← match opens with
    | [] => mkAppOptM ``List.nodup_nil #[some (mkConst ``Nat)]
    | [o] => pure (mkApp (mkConst ``nodup_one) o.place)
    | [_, m] => mkAppM ``nodup_two #[← mkAppM ``RawArray.Good.different #[m.good]]
    | _ => throwError "more than one element at once"
  let gone := (List.range n).filter fun i => !from_.any fun | .old j => i == j | _ => false
  let knownE := partOf?.mkList objectTy known.toList
  let kept := mkApp3 (mkConst ``Kept) v.home v.keys knownE
  let closed ← gone.mapM fun i => do
    let h ← match openedAt v i with
      | none => applyTo ``kept_new [(`home, v.home), (`keys, v.keys), (`known, knownE), (`i, mkNatLit i)]
      | some o => do
        let identity := mkApp (mkConst ``id [1]) (mkConst ``Nat)
        let hf ← mkEqRefl v.address
        let h ← openProof o identity v.address v.address (asProof (eqE addressesTy (.lam `a (mkConst ``Nat) (mkApp identity (mkApp v.address (.bvar 0))) .default) v.address) hf)
          (← memoryPlace v o i)
        unless (← openObject h) == known[i]! do throwError "it changes an object of an element, which is not supported yet"
        applyTo ``kept [(`home, v.home), (`keys, v.keys), (`known, knownE), (`σ, v.address), (`i, mkNatLit i), (`a, o.place), (`o, known[i]!),
          (`hσ, v.addressEq), (`ha, ← inside o), (`h, h)]
    return (mkApp kept (mkNatLit i), h)
  let r ← applyTo ``refocus [(`w, w), (`home, v.home), (`keys, v.keys), (`known, knownE), (`news, partOf?.mkList objectTy news.toList), (`from_, fromE),
    (`view, v.view),
    (`opened, each (mkApp2 (mkConst ``Each) insideOrNot openeds) opened), (`different, different),
    (`closed, each (mkApp2 (mkConst ``Each) kept (mkApp2 (mkConst ``dropped) keysLength fromE)) closed)]
  lemma_ (← inferType r) r

/-- The proof that `u`, with its objects put in their places by `p`, is the state `s`, where `hheap` proves this for the heap.
`address` stands in `s` for the addresses that `hf` is about. -/
def placedState (s u p f good hheap : Expr) (addresses? : Option (Expr × Expr × Expr × List (Expr × Expr))) : M Expr := do
  let w := (← read).world
  let some (_, closed) := (← read).placement | throwError "this run cannot move objects"
  let noFrames := mkApp (mkConst ``List.nil [0]) (mkConst ``Frame)
  let placed := mkApp3 (mkConst ``State.place) u p noFrames
  let (_, h) ← prove do
    let fs ← frames w closed f (mkApp3 (mkConst ``Placement.Good.session) p w good) (u.getArg! 3) noFrames
    let t ← kw placed
    let heap ← slot hheap
    return mkAppN t.getAppFn ((t.getAppArgs.set! 2 heap).set! 3 fs)
  let claim := eqE stateTy placed s
  let some (marked, address, hf, places) := addresses? | return ← lemma_ claim (asProof claim h)
  -- `hheap` is about the heap as it is.
  let some (_, _, heap) := (← inferType hheap).eq? | throwError "expected a movement equality"
  let marker := mkConst `heap
  let proof ← movedEq stateTy placed h (mkAppN s.getAppFn (marked.getAppArgs.set! 2 marker)) address hf places
    (·.replace fun e => if e == marker then some heap else none)
  lemma_ claim (asProof claim proof)

/-- What the next state is, given its view, and the proof that this state is the next one with its objects in other places.
`r` is what `refocusProof` proves. -/
def refocusedState (E s : Expr) (v v' : InnerView) (from_ : Array From) (r : Expr) : M (Expr × Expr) := do
  let cfg ← read
  let w := cfg.world
  let heap := s.getArg! 2
  let some (known, _, news) := heapParts? heap | throwError "expected a normalized heap"
  let some (plain, closed) := cfg.placement | throwError "this run cannot move objects"
  let sources := sourcesE from_
  let knownE := partOf?.mkList objectTy known.toList
  let newsE := partOf?.mkList objectTy news.toList
  let p := mkApp5 (mkConst ``placement) v.home v.keys knownE newsE sources
  let f := mkApp (mkConst ``Placement.addr) p
  let given := [(`w, w), (`home, v.home), (`keys, v.keys), (`keys', v'.keys), (`known, knownE), (`news, newsE), (`from_, sources), (`r, r),
    (`σ, v.address), (`σ', v'.address), (`T, v.tail), (`T', v'.tail), (`hσ, v.addressEq), (`hσ', v'.addressEq), (`hT, v.tailEq), (`hT', v'.tailEq)]
  let hf ← applyTo ``Refocus.addresses given
  let hf ← lemma_ (← inferType hf) hf
  -- The state can have a reference to an object from before it was known. Now it goes to the place of this object.
  let unknown := (Array.range from_.size).toList.filterMap fun j => match from_[j]! with
    | .opened o => some (o.place, none)
    | .old i => (openedAt v i).map fun o => (o.place, some i)
    | .new _ => none
  let mut places ← unknown.mapM fun (a, i?) => do
    let here := mkApp v.address a
    let h ← match i? with
      | some i => addressOf v i a
      | none => do pure (asProof (mkNatEq here (mkApp3 (mkConst ``Inner.addr) v.home v.keys a)) (← mkCongrFun v.addressEq a))
    return (here, ← mkEqSymm h)
  -- A reference to an object that is no longer known goes to where its address is then.
  let gone : List (Nat × Opened) := (List.range v.opened.size).filterMap fun i => do
    guard !(from_.any fun | .old j => v.fixed + i == j | _ => false)
    return (v.fixed + i, ← v.opened[i]!)
  let goneMark (i : Nat) := mkApp (mkConst `gone) (mkNatLit i)
  for (i, o) in gone do
    places := (goneMark i, ← mkEqTrans (← mkCongrFun hf o.place) (← addressOf v i o.place)) :: places
  let mark (e : Expr) : M Expr := do
    if gone.isEmpty then return e
    let here (a : Expr) : Option Expr := do
      let i ← a.nat? <|> a.rawNatLit?
      guard (gone.any (·.1 == i))
      return goneMark i
    let some e := Canonical.moved? (fun a => some ((here a).getD a)) e | throwError "it has a reference that cannot be followed:{indentExpr e}"
    return e
  -- Where the addresses go.
  let indexOf (p : From → Bool) := (from_.findIdx? p).map mkNatLit
  let sizes : Array Expr := Id.run do
    let mut out := #[]
    let mut h := heap
    for _ in news do
      h := h.getArg! 1
      out := out.push (mkApp2 (mkConst ``Array.size [0]) objectTy h)
    return out.reverse
  -- The size of the heap when an object was made is its address then.
  let mut made : Expr := default
  let length (k : Nat) := mkNatAdd (mkNatAdd (mkApp2 (mkConst ``List.length [0]) objectTy v.tail) (mkNatLit known.size)) (mkNatLit k)
  for size in sizes, k in [0:sizes.size] do
    let claim := mkNatEq size (length k)
    made ← if k == 0 then pure (asProof claim (rflE (mkConst ``Nat) size)) else do
      let #[_, _, o] := (size.getArg! 1).getAppArgs | throwError "expected a new object"
      let step := mkApp3 (mkConst ``Array.size_push [0]) objectTy ((size.getArg! 1).getArg! 1) o
      pure (asProof claim (← mkEqTrans step (← mkCongrArg (mkConst ``Nat.succ) made)))
    if let some j := from_.findIdx? fun | .new r => r == k | _ => false then
      let h ← applyTo ``Refocus.newAddress (given ++ [(`j, mkNatLit j), (`k, mkNatLit k), (`n, size), (`hn, made)])
      places := (size, h) :: places
  let move (a : Expr) : Option Expr := do
    if let some i := a.nat? <|> a.rawNatLit? then
      if let some o := gone.lookup i then return mkApp v.address o.place
      return ← indexOf fun | .old j => i == j | _ => false
    if let some r := sizes.findIdx? (· == a) then return ← indexOf fun | .new j => r == j | _ => false
    guard (a.isApp && a.appFn! == v.address)
    let here (o : Opened) := o.place == a.appArg!
    return (indexOf fun | .opened o => here o | .old j => (openedAt v j).any here | _ => false).getD a
  let moved (e : Expr) : M Expr := do
    let some e := Canonical.moved? move e | throwError "it has a reference that cannot be followed:{indentExpr e}"
    return e.replaceFVar v.address v'.address
  let mut next := #[]
  let mut opens := #[]
  for src in from_, j in [0:from_.size] do
    match src with
    | .opened o =>
      let h ← openProof o f v'.address v.address hf (← memoryPlace v' o j)
      next := next.push (← openObject h)
      opens := opens.push (some h)
    | .old i => next := next.push (← moved known[i]!); opens := opens.push none
    | .new i => next := next.push (← moved news[i]!); opens := opens.push none
  let nextE := partOf?.mkList objectTy next.toList
  let heap' := mkApp2 (mkConst ``Array.mk [0]) objectTy (next.foldr (fun o rest => mkApp3 (mkConst ``List.cons [0]) objectTy o rest) v'.tail)
  let mut args := s.getAppArgs
  for i in [3, 4, 5, 6, 9] do args := args.set! i (← moved args[i]!)
  let u := mkAppN s.getAppFn (args.set! 2 heap')
  let mut marked := s.getAppArgs
  for i in [3, 4, 5, 6, 9] do marked := marked.set! i (← mark marked[i]!)
  -- The objects, one by one.
  let α := mkApp (mkConst ``List.cons [0]) objectTy
  let mut all ← mkEqRefl (mkApp (mkConst ``List.nil [0]) objectTy)
  for src in from_.reverse, k in [0:from_.size] do
    let j := from_.size - 1 - k
    let target := match src with
      | .old i => known[i]!
      | .new i => news[i]!
      | .opened _ => default
    let movedObject := mkApp2 (mkConst ``HeapObject.move) f next[j]!
    let hj ← match opens[j]! with
      | some h => do
        let some (_, _, rhs) := (← inferType h).eq? | throwError "expected a movement equality"
        pure (asProof (eqE objectTy movedObject rhs) h)
      | none => do
        if closed_ target && closed_ next[j]! then pure (asProof (eqE objectTy movedObject target) (rflE objectTy target)) else do
          let (_, h) ← prove (object w heap' f j next[j]!)
          movedEq objectTy movedObject h (← mark target) v.address hf places
    all ← mkCongr (← mkCongrArg α hj) all
  let claim := eqE objectsTy
    (mkApp4 (mkConst ``List.map [0,0]) objectTy objectTy (mkApp (mkConst ``HeapObject.move) f) nextE)
    (mkApp4 (mkConst ``List.map [0,0]) (mkConst ``Source) objectTy (mkApp4 (mkConst ``Source.objectAt) v.home knownE newsE v.address) sources)
  let h ← lemma_ claim (asProof claim all)
  let hheap ← applyTo ``Refocus.heap' (given ++ [(`next, nextE), (`h, h)])
  let hheap ← if news.isEmpty then mkAppM ``nothing_new #[hheap] else pure hheap
  let good ← applyTo ``Refocus.good given
  let fits ← applyTo ``Refocus.fits (given ++ [(`next, nextE)])
  let he ← placedState s u p f good hheap (some (mkAppN s.getAppFn marked, v.address, hf, places))
  let le := mkAppN (mkConst ``PlaceLe.of_eq) #[E, u, s, p, good,
    mkApp3 (mkConst ``Placement.fixes_of_check) p E (rflE (mkConst ``Bool) (toExpr true)),
    asProof (mkNatLE (mkApp (mkConst ``Placement.n) p) (heapSize u)) fits, plain, closed, he]
  return (u, le)
where
  closed_ (e : Expr) : Bool := !e.hasFVar

/-- Does the next state know the same objects in the same places? -/
def unchanged (v : InnerView) (from_ : Array From) : Bool :=
  from_.size == v.fixed + v.opened.size && (Array.range from_.size).all fun i => from_[i]! matches .old j && (match from_[i]! with | .old j => i == j | _ => false)

/-- All known objects, and those made since. -/
def keepAll (v : InnerView) (s : Expr) : Array From :=
  let news := ((heapParts? (s.getArg! 2)).map (·.2.2.size)).getD 0
  (Array.range (v.fixed + v.opened.size)).map From.old ++ (Array.range news).map From.new

/-- The state that knows the objects `from_`, where the run has had the view `v'`. -/
def refocused (E s : Expr) (v v' : InnerView) (from_ : Array From) : M (Expr × Expr) := do
  let some (known, _, news) := heapParts? (s.getArg! 2) | throwError "expected a normalized heap"
  refocusedState E s v v' from_ (← refocusProof v known news from_)

/-- Introduce the view of `home` with the known objects `opened`, and use `proof` that it is one. -/
def withView (v : InnerView) (opened : Array (Option Opened)) (proof : Expr) (k : InnerView → M Res) : M Res := do
  let keys := v.keysWith opened
  let tail := mkApp2 (mkConst ``Inner.tail) v.home keys
  let address := mkApp2 (mkConst ``Inner.addr) v.home keys
  let view := mkApp2 (mkConst ``View) v.home keys
  withVariables (mkApp (mkConst `view) keys) #[(`tail, objectsTy), (`address, addressesTy)] fun xs => do
    let hyps := #[(`tailEq, eqE objectsTy xs[0]! tail), (`addressEq, eqE addressesTy xs[1]! address), (`view, view)]
    withVariables (mkApp2 (mkConst `viewEq) xs[0]! xs[1]!) hyps fun hs => do
      let v' := { v with opened, keys, tail := xs[0]!, address := xs[1]!, tailEq := hs[0]!, addressEq := hs[1]!, view := hs[2]! }
      let r ← withReader (fun c => { c with views := v' :: c.views }) (k v')
      -- After an exception, the end of the run has the whole heap. Nothing reads it.
      return { r with
        out := r.out.replaceFVars xs #[tail, address]
        proof := mkAppN (← mkLambdaFVars (xs ++ hs) r.proof) #[tail, address, rflE objectsTy tail, rflE addressesTy address, proof] }

/-- Go on with `k` from the state that knows the objects `from_`. -/
def goTo (m : Goal) (s : Expr) (v : InnerView) (from_ : Array From) (k : Expr → M Res) : M Res := do
  let some (known, _, news) := heapParts? (s.getArg! 2) | throwError "expected a normalized heap"
  let r ← refocusProof v known news from_
  let step (v' : InnerView) : M Res := do
    let (u, le) ← refocusedState m.E s v v' from_ r
    let r ← k u
    return if r.dead then r else
      { r with proof := mkAppN (mkConst ``Does.mono) #[m.T, m.E, m.final, m.q, m.heads, u, s, r.out, m.isOpen, le, r.proof] }
  let keys := v.keysAfter from_
  if let some v' := (← read).views.find? (·.keys == keys) then return ← step v'
  let view ← applyTo ``Refocus.view' [(`w, (← read).world), (`home, v.home), (`keys, v.keys), (`keys', keys), (`known, partOf?.mkList objectTy known.toList),
    (`news, partOf?.mkList objectTy news.toList), (`from_, sourcesE from_), (`r, r)]
  withView v (openedAfter v from_) view step

/-- A loop starts with the objects that its frames can reach. -/
def atHead (m : Goal) (s : Expr) (v : InnerView) (loop : Expr → M Res) : M Res := do
  let some from_ := headSources v s | throwError "expected a normalized heap"
  if unchanged v from_ then loop s else goTo m s v from_ loop

/-- Go on with `k` where the object at the address `a` of `home` is known. -/
partial def openAt (m : Goal) (known : Known) (s : Expr) (v : InnerView) (a : Expr) (k : Expr → M Res) : M Res := do
  if v.opened.any (·.any (·.place == a)) then return ← goTo m s v (keepAll v s) k
  let (_, #[_, raw]) := a.getAppFnArgs | pathError "an object of an element that cannot be followed"
  let good ← goodOf known raw
  -- The program can have two elements that are the same object. So only one is known at a time.
  let used := references (s.getArg! 6)
  let all := (keepAll v s).filter fun | .old i => i < v.fixed || v.opened[i - v.fixed]!.isNone | _ => true
  if used.any fun i => (openedAt v i).isSome then
    refuse s "it uses two elements at once that can be the same object, which is not supported yet"
  if all.size < (keepAll v s).size then
    return ← goTo m s v all fun u => do
      let some v' := innerView? (← read) u | throwError "expected a view of the heap"
      openAt m known u v' a k
  let type := (← inferType good).headBeta
  let (``RawArray.Good, #[_, _, _, E, C, l, _, _, _, _, _, r]) := type.getAppFnArgs
    | goTo m s v (all.push (.opened { place := a, good })) k
  let field (n : Name) := mkApp2 (mkConst n) E r
  let (size, _) ← (nf (mkConst ``Nat) (← Core.betaReduce (mkApp2 (mkConst ``Coding.size) E C))).run none
  let length := field ``RawArray.length
  let facts := #[(mkNatLE (mkNatAdd (field ``RawArray.first) (mkApp2 (mkConst ``Array.size [0]) E (field ``RawArray.elems))) length, ``RawArray.Good.room),
    (mkNatLE (mkNatMul size length) (mkNatLit (2 ^ 41)), ``RawArray.Good.small),
    (mkApp3 (mkConst ``Cells.Fit) size l (field ``RawArray.cells), ``RawArray.Good.fit)]
  withStanding (facts.toList.map (·.1)) fun hs => do
    let r ← goTo m s v (all ++ #[.opened { place := field ``RawArray.at_, good }, .opened { place := field ``RawArray.memory, good, memory := true }]) k
    let proofs ← facts.mapM fun (p, h) => return asProof p (← mkAppM h #[good])
    return { r with proof := mkAppN (← mkLambdaFVars hs r.proof) proofs }

/-- A state in which an object was made, or a call needs one that is not known, goes on from one that knows this object. -/
def settle? (m : Goal) (known : Known) (s : Expr) (v : InnerView) (k : Expr → M Res) : M (Option Res) := do
  let some (_, _, news) := heapParts? (s.getArg! 2) | return none
  unless news.isEmpty do return some (← goTo m s v (keepAll v s) k)
  let control := s.getArg! 6
  let isUnknown (e : Expr) := e.isApp && e.appFn! == v.address
  let needed ← match control.getAppFnArgs with
    | (``Control.returning, _) => if (s.getArg! 3).isAppOf ``List.nil then pure control else return none
    | (``Control.call, #[f, args]) =>
      if f.isAppOf ``Val.builtin && f.appArg!.isConstOf ``Builtin.«===» then
        let objects ← subterms args isUnknown
        if objects.size + ((references args).filter fun i => (openedAt v i).isSome).size > 1 then
          refuse s "its result depends on whether two elements are the same object"
      pure control
    | _ => return none
  let some e := needed.find? isUnknown | return none
  some <$> openAt m known s v e.appArg! k

/-- At the end of a run, in the state `s`, every object of the arguments has to be as it was at the start: the theorem does not
give new contents for them. -/
def checkUnchanged (s : Expr) (v : InnerView) : M Unit := do
  let some (known, _, news) := heapParts? (s.getArg! 2) | throwError "expected a normalized heap"
  for o in (← read).innerObjects, i in [v.session:v.fixed] do
    unless o.beta #[v.address] == known[i]! do
      throwError "it changes an argument whose elements have objects, which is not supported yet"
  -- Every object that is not needed any more has to be as it was.
  discard <| refocusProof v known news ((Array.range v.fixed).map From.old ++ (Array.range news.size).map From.new)

/-- The run ends in the state `s`. What it says about the memory afterwards is about the objects of the result. -/
def atEnd (m : Goal) (s : Expr) (v : InnerView) (k : Expr → Expr → M Res) : M Res := do
  let cfg ← read
  let some (plain, closed) := cfg.placement | throwError "this run cannot move objects"
  let some (known, tail, _) := heapParts? (s.getArg! 2) | throwError "expected a normalized heap"
  checkUnchanged s v
  let places := Array.range v.session ++ (reach known #[s.getArg! 6]).filter (v.session ≤ ·)
  let move (a : Expr) : Option Expr := do places.idxOf? (← a.nat? <|> a.rawNatLit?) |>.map mkNatLit
  let moved (e : Expr) : M Expr := do
    let some e := Canonical.moved? move e | refuse s "its result contains objects of the elements in a way that is not supported yet"
    if e.containsFVar v.address.fvarId! then refuse s "its result contains objects of the elements in a way that is not supported yet"
    return e
  let next ← places.mapM fun i => moved known[i]!
  let heapOf (xs : Array Expr) := mkApp2 (mkConst ``Array.mk [0]) objectTy (partOf?.mkList objectTy xs.toList)
  let mut args := s.getAppArgs
  for i in [3, 4, 5, 6, 9] do args := args.set! i (← moved args[i]!)
  let u := mkAppN s.getAppFn (args.set! 2 (heapOf next))
  let nat := mkConst ``Nat
  let placesE := partOf?.mkList nat (places.toList.map mkNatLit)
  let (knownE, nextE) := (partOf?.mkList objectTy known.toList, partOf?.mkList objectTy next.toList)
  let p := mkApp3 (mkConst ``forgotten) knownE tail placesE
  let f := mkApp (mkConst ``Placement.addr) p
  let given := [(`w, cfg.world), (`known, knownE), (`T, tail), (`P, placesE), (`next, nextE), (`n, mkNatLit cfg.globals)]
  let mut h ← mkEqRefl (mkApp (mkConst ``List.nil [0]) objectTy)
  for i in places.reverse, j in [0:places.size] do
    let o := next[places.size - 1 - j]!
    let movedObject := mkApp2 (mkConst ``HeapObject.move) f o
    let hj ← if o.hasFVar then do
        pure (← prove (object cfg.world (u.getArg! 2) f (places.size - 1 - j) o)).2
      else pure (rflE objectTy known[i]!)
    h ← mkCongr (← mkCongrArg (mkApp (mkConst ``List.cons [0]) objectTy) (asProof (eqE objectTy movedObject known[i]!) hj)) h
  let hheap ← applyTo ``forgotten_heap (given ++ [(`hn, h)])
  let good ← applyTo ``forgotten_good given
  let fits ← applyTo ``forgotten_fits given
  let he ← placedState s u p f good hheap none
  let le := mkAppN (mkConst ``PlaceLe.of_eq) #[m.E, u, s, p, good,
    mkApp3 (mkConst ``Placement.fixes_of_check) p m.E (rflE (mkConst ``Bool) (toExpr true)),
    asProof (mkNatLE (mkApp (mkConst ``Placement.n) p) (heapSize u)) fits, plain, closed, he]
  let r ← k u (u.getArg! 6).appArg!
  return if r.dead then r else
    { r with proof := mkAppN (mkConst ``Does.mono) #[m.T, m.E, m.final, m.q, m.heads, u, s, r.out, m.isOpen, le, r.proof] }

end Inner

/-- Unreachable allocations distinguish neither loop states nor ways of returning from a call. -/
private def reachable? (E head : Expr) : M (Option (Expr × Expr)) := do
  let cfg ← read
  if cfg.placement.isNone then return none
  let some (_, roots) := E.appArg!.listLit? | throwError "expected a list of fixed roots"
  if let some v := innerView? cfg head then
    let some from_ := Inner.headSources v head | return none
    if Inner.unchanged v from_ then return none
    let some v' := cfg.views.find? (·.keys == v.keysAfter from_) | return none
    return some (← Inner.refocused E head v v' from_)
  if roots.length == heapLength head then return none
  let fixed := roots.toArray.map fun x => (x.nat? <|> x.rawNatLit?).get!
  let some (u, addresses) := canonical? head cfg.globals fixed false (← fixedFacts) | return none
  if u == head then return none
  let a ← transport u head addresses false
  return some (u, ← a.le E)

/-- Drop dead SSA values and slots before looking for reachable objects. -/
def atHead (E t ssa le : Expr) : M (Expr × Expr) := do
  let (live, le) := withSsa t ssa le
  let (head, less) ← withoutDead live
  let of (s t le : Expr) := mkApp4 (mkConst ``PlaceLe.of_ssa) E s t le
  let le := if head == live then of live t le else
    mkAppN (mkConst ``PlaceLe.trans) #[E, head, live, t, of head live less, of live t le]
  let some (u, h) ← reachable? E head | return (head, le)
  return (u, mkAppN (mkConst ``PlaceLe.trans) #[E, u, head, t, h, le])

/-- Try a theorem before exploring the base cases of a possible recursion.
Dispatch still decides whether this call runs the same method. -/
private def callsItself (w : World) (body : CodeInfo) (f : Val) (arity : Nat) : Bool := Id.run do
  for i in [:body.inbounds.size] do
    match body.code[i]? with
    | some (.eval (.call g args)) | some (.assign _ (.call g args)) =>
      if args.length != arity then continue
      let g := match g with
        | .ssa k => match body.code[k-1]? with
          | some (.eval (.arg a)) | some (.assign _ (.arg a)) => a
          | _ => g
        | _ => g
      match g with
      | .slot 1 => return true
      | .global_ k =>
        if let .ok v := getGlobal w k then
          if egal f v then return true
      | .lit v => if egal f v then return true
      | _ => pure ()
    | _ => pure ()
  return false

private def directCall (s : Expr) : M Bool := do
  let (``Control.call, #[f, args]) := (s.getArg! 6).getAppFnArgs | return false
  let some (_, xs) := args.listLit? | return false
  unless closed f do return false
  let some (r, _) ← dispatchLemma s (s.getArg! 2) f args | return false
  let id := r.getArg! 2
  let arity := mkNatLit xs.length
  let key := mkApp2 id f arity
  if let some answer := (← get).selfCalls[key]? then return answer
  let w := s.getArg! 0
  let body := mkApp3 (mkConst ``methodBody) w id (mkConst ``FrameCode.method)
  let answer := (← kw (mkApp4 (mkConst ``callsItself) w body f arity)).isConstOf ``Bool.true
  modify fun st => { st with selfCalls := st.selfCalls.insert key answer }
  return answer

/-- A short calculation on values. Keep its branch conditions in scope for the caller,
for example when a range constructor chooses the last value of a loop. -/
private def scalarBody (w : World) (body : CodeInfo) (f : Val) : Bool := Id.run do
  for i in [:body.inbounds.size] do
    match body.code[i]? with
    | some (.goto j) | some (.gotoIfNot _ j) => if j ≤ i + 1 then return false
    | some (.eval r) | some (.assign _ r) =>
      match r with
      | .new_ (.slot 1) _ =>
        let .type_ (.dt n _) := f | return false
        let some d := w.typenames[n]? | return false
        unless d.kind matches .struct_ false do return false
      | .new_ .. | .splatnew .. | .foreigncall .. | .copyast .. => return false
      | .arg (.global_ k) => if let .ok (.obj _) := getGlobal w k then return false
      | .arg (.lit (.obj _)) => return false
      | _ => pure ()
    | _ => pure ()
  return true

/-- How many lowered statements the method has that runs the call, if one is chosen. -/
def statementCount (s f args : Expr) : M (Option Nat) := do
  let some (r, _) ← dispatchLemma s (s.getArg! 2) f args | return none
  if let some n := (← get).statements[r.getArg! 2]? then return some n
  let code := mkApp3 (mkConst ``methodBody) (s.getArg! 0) (r.getArg! 2) (mkConst ``FrameCode.method)
  let n := (← kw (mkApp2 (mkConst ``Array.size [0]) (mkConst ``Bool) (mkApp (mkConst ``CodeInfo.inbounds) code))).rawNatLit?.getD 0
  modify fun st => { st with statements := st.statements.insert (r.getArg! 2) n }
  return some n

/-- The state `t` with the named numbers in its control, such as an index plus one, as functions of the variables in
`root`: a caller that knows the arguments of a call then knows the result. Longer calculations and choices keep their
names, and so do the numbers on the heap, where a capacity must not be a function of the arguments. -/
def withoutNames (root : LocalContext) (t : Expr) : M (Expr × Expr) := do
  let start := t
  let mut t := t
  let mut equal := rflE stateTy t
  for (x, value, h) in (← namedNumbers).reverse do
    if root.contains x.fvarId! || !(t.getArg! 6).containsFVar x.fvarId! || (t.getArg! 2).containsFVar x.fvarId! then continue
    if value.approxDepth > 12 || (value.find? (·.isAppOf ``ite)).isSome then continue
    let F ← mkLambdaFVars #[x] t
    let next := F.beta #[value]
    equal := transE stateTy start t next equal (← mkCongrArg F h)
    t := next
  return (t, equal)

/-- Does every vector in `args` hold as many elements as its size says? While a vector is being filled, its next write
needs the equation between the index and the elements so far. A theorem about the call has it only if the index is the
one number in the call (`fillingFacts`). -/
def filledVectors (known : Known) (s args : Expr) : M Bool := do
  let heap := s.getArg! 2
  for v in ← subterms args (·.isAppOfArity ``Val.obj 1) do
    let some (len, p, mem) := vectorAt? heap v.appArg! | continue
    let some (E, _, _, off, xs) := fillParts? mem.cells | continue
    let some start := mem.position? p | return false
    if start != off && (← prove? known (mkNatEq off start)).isNone then return false
    unless len == mkApp2 (mkConst ``sizeBits) E xs do
      let size := natToInt (mkApp2 (mkConst ``Array.size [0]) E xs)
      unless (← prove? known (mkIntEq (toIntE len) size)).isSome do
        let #[v] ← subterms args (·.isAppOfArity ``Val.bits 3) | return false
        unless v.hasFVar && ((v.getArg! 1).nat? <|> (v.getArg! 1).rawNatLit?) == some 64 do return false
        let b := toIntE v.appArg!
        unless (← [mkIntEq b size, mkIntEq (mkIntAdd b (mkIntLit 1)) size].findM? fun p => return (← prove? known p).isSome).isSome do return false
  return true

/-- Calls with only a few lowered statements cost less to run than to transfer. -/
def largeCall (known : Known) (s f args : Expr) : M Bool := do
  -- A bare memory or pointer does not say which part of its storage is
  -- initialized. Keep the frame that relates it to a vector in scope.
  if (args.find? (·.isAppOf ``Val.pointer)).isSome then return false
  let heap := s.getArg! 2
  let objects ← subterms args (·.isAppOfArity ``Val.obj 1)
  -- Size arithmetic on a vector depends on the bound on its backing store.
  -- In a scalar helper's theorem that bound would no longer be in scope.
  -- The length of a text has nothing to do with a vector.
  let (shape, ps) := (shapeOf args).run #[]
  let unknown := (Array.range ps.size).filter fun i => !closed ps[i]!
  let textOnly := !unknown.isEmpty && unknown.all fun i => position? shape i matches some .text
  if !textOnly && objects.isEmpty && (heap.find? fun md => md.isAppOfArity ``MemoryData.mk 6 &&
      md.appArg!.isConstOf ``Bool.false && (fillParts? (md.getArg! 3)).isSome).isSome then return false
  for v in objects do
    if (memoryAt? heap v.appArg!).isSome then return false
    if let some (_, _, mem) := vectorAt? heap v.appArg! then
      if (fillParts? mem.cells).isNone then return false
  let some n ← statementCount s f args | return false
  if n < 8 then return false
  if n ≤ 24 && objects.isEmpty && closed f && !(args.find? (·.isAppOf ``Val.str)).isSome then
    let some (r, _) ← dispatchLemma s heap f args | return false
    let key := mkApp (r.getArg! 2) f
    let scalar ← match (← get).scalars[key]? with
      | some scalar => pure scalar
      | none => do
        let code := mkApp3 (mkConst ``methodBody) (s.getArg! 0) (r.getArg! 2) (mkConst ``FrameCode.method)
        let scalar := (← kw (mkApp3 (mkConst ``scalarBody) (s.getArg! 0) code f)).isConstOf ``Bool.true
        modify fun st => { st with scalars := st.scalars.insert key scalar }
        pure scalar
    if scalar then return ← directCall s
  return true

/-- An arrival injects its variables into the alternative for its canonical state. -/
def arrival? (E : Expr) (loops : List Head) (known : Known) (T t : Expr) : M (Option (Expr × Expr × Expr × Expr)) := do
  let some site := site? t | return none
  let some (fr, _) := topFrame? t | return none
  let rec go (loops : List Head) (T : Expr) : M (Option (Expr × Expr × Expr × Expr)) := do
    let h :: loops := loops | return none
    let #[X, T'] := T.getAppArgs | throwError "loop heads and their type disagree"
    if h.site == site then
      let some (ssa, le) := restrict? h.ssa fr[4]! | do
        modify ({ · with reshaped := true })
        throwError "a loop needs an SSA value that a later pass does not have"
      let (t', le) ← atHead E t ssa le
      let (shape, ps) := (shapeOf t' (texts := true)).run #[]
      let some i := h.variants.findIdx? (·.shape == shape) | do
        -- A short loop on a fixed-size input can finish during the first passes.
        if h.variants.size == 1 && initializesSlots h.variants[0]!.shape shape &&
            !(← get).peeled.contains h.place then
          startAgain "a first pass has a different state" fun s => { s with peeled := s.peeled.push h.place }
        if h.variants.size ≥ 8 then
          modify ({ · with reshaped := true })
          throwError "a loop has more than eight different state shapes"
        let moved := (Array.range ps.size).filter fun j => ps[j]!.hasAnyFVar (!h.scope.contains ·)
        trace[julia.run] "loop has {h.variants.size + 1} shapes"
        h.learn h.variants.size { shape, payloads := ps } known t' ps (groups ps moved)
      let v := h.variants[i]!
      let moved := (Array.range ps.size).filter fun j => !v.vary.any (·.contains j) && ps[j]! != v.payloads[j]!
      let vary := v.vary.flatMap (groups ps) ++ (groups ps moved).flatMap (groups v.payloads)
      if vary.size != v.vary.size then return ← h.learn i v known t' ps vary
      let x := injectShape X h.variants.size i (tupleE (v.tys.zip (← v.values ps)))
      let holds := holding (v.invariants.map (atPayloads ps)) (← h.holds i known ps) t'
      modify fun s => { s with repeating := s.repeating.insert h.id }
      return some (mkApp3 (mkConst ``Sum.inl [0,0]) X T' x, t', holds, le)
    match ← go loops T' with
    | some (v, rest) => return some (mkApp3 (mkConst ``Sum.inr [0,0]) X T' v, rest)
    | none => return none
  go loops T

/-- Combine one function per shape, in the same order as `injectShape`. -/
def onShapes (X R : Expr) (fs : Array Expr) : Expr := go X 0 (fs.size - 1)
where go (X : Expr) (i : Nat) : Nat → Expr
  | 0 => fs[i]!
  | n + 1 =>
    let (A, B) := (X.getArg! 0, X.getArg! 1)
    mkAppN (mkConst ``Sum.elim [0,0,1]) #[A, B, R, fs[i]!, go B (i + 1) n]

/-- A proof of `∀ x, P x` by cases on the shape of `x`. -/
def byShape (P : Expr) (hs : Array Expr) : MetaM Expr := go P 0 (hs.size - 1)
where go (P : Expr) (i : Nat) : Nat → MetaM Expr
  | 0 => return hs[i]!
  | n + 1 => do
    let X := P.bindingDomain!
    let (A, B) := (X.getArg! 0, X.getArg! 1)
    let right ← withLocalDeclD `x B fun x => mkLambdaFVars #[x] (P.beta #[mkApp3 (mkConst ``Sum.inr [0,0]) A B x])
    return mkApp5 (mkConst ``Sum.rec [0,0,0]) A B P hs[i]! (← go right (i + 1) n)

/-- The variables of one shape, named after the slots or fields that hold them. -/
private def LoopVariant.info (v : LoopVariant) (t : Expr) (before? : Option Expr) : M LoopShape := do
  let slot₀ := firstSlotPosition t (texts := true)
  let slots := (slotPayloads t (texts := true)).toArray
  let counts := countPositions? v.shape
  let (heapShape, heapPayloads) := (shapeOf (t.getArg! 2) (texts := true)).run #[]
  let heapSize := if (← read).ownObjects then heapPayloads.size else 0
  let names ← v.vary.mapM fun g => do
    if counts.any (·.1 == g[0]!) then return some `muladds
    if counts.any (·.2 == g[0]!) then return some `nans
    let mine := g.filterMap fun i => if slot₀ ≤ i && i < slot₀ + slots.size then some slots[i - slot₀]!.1 else none
    let named ← mine.filterMapM fun (i, j) => do
      return ((← slotName? t i) <|> (← elementName? t i j)).map fun n => if j == 0 then n else n.appendAfter s!"_{j+1}"
    if named.isEmpty && g[0]! < heapSize then return ← fieldName? t g[0]!
    return named[0]?
  let old := (before?.map (slotPayloads · (texts := true))).getD []
  let oldHeap := (before?.map fun s => (shapeOf (s.getArg! 2) (texts := true)).run #[]).filter (·.1 == heapShape) |>.elim #[] (·.2)
  let init := v.vary.map fun g => g.findSome? fun i =>
    if counts.any (·.1 == i) then before?.map fun s => (choices s).1 else if counts.any (·.2 == i) then before?.map fun s => (choices s).2 else if i < heapSize then oldHeap[i]? else
    if slot₀ ≤ i && i < slot₀ + slots.size then old.lookup slots[i - slot₀]!.1 else none
  let types := (v.vary.toList.zip v.tys).toArray.map fun (g, ty) =>
    if position? v.shape g[0]! matches some (.object _) then mkApp (mkConst ``RawObject) ty
    else (typeAt v.shape g[0]!).getD (mkConst ``JType.bottom)
  return { types, names, init }

/-- A forward diamond followed by another branch. The two straight arms
can use their own SSA registers, but code after the join cannot use them. -/
private def branchJoin (body : CodeInfo) (pc : Nat) : Nat := Id.run do
  let some (.gotoIfNot _ other) := body.code[pc - 1]? | return 0
  if other ≤ pc + 1 then return 0
  let join := match body.code[other - 2]? with
    | some (.goto j) => j
    | _ => other
  if join < other || join > body.inbounds.size then return 0
  for i in [pc + 1:join] do
    match body.code[i - 1]? with
    | some (.goto j) => if j != join then return 0
    | some (.eval _) | some (.assign ..) | some .nop | some (.newvar _) => pure ()
    | _ => return 0
  for i in [join:body.inbounds.size + 1] do
    match body.code[i - 1]? with
    | some (.gotoIfNot _ dest) =>
      -- Keep the initial states distinct when this decision feeds the loop back edge.
      if dest ≤ pc then return 0
      if let some (.goto back) := body.code[i]? then
        if back ≤ pc then return 0
      return join
    | some (.goto _) | some (.ret _) | some .unreachable => return 0
    | _ => pure ()
  return 0

mutual

/-- Explore from a normal-form state. `path` has the number of undecided branches so far and,
for each place visited, how many there were at the last visit: a loop whose passes decide
every branch is simply run. -/
partial def explore (m : Goal) (known : Known) (path : Path) (s : Expr) : M Res := do
  let r ← onPath m s do
    exploreHere m known path s
  -- No step leading only to an undefined result is needed by the theorem. In particular,
  -- the post-proof check must not mistake the prefix of an abandoned SIMD pass for a run.
  return if !r.dead && undefinedOut r.out then m.unknown s else r

partial def exploreHere (m : Goal) (known : Known) (path : Path) (s : Expr) : M Res := do
  if let some v := innerView? (← read) s then
    if let some r ← Inner.settle? m known s v (explore m known path) then return r
  let control := s.getAppArgs[6]!
  match control.getAppFnArgs with
  | (``Control.finished, #[o]) =>
    match o.getAppFnArgs with
    | (``Outcome.gap, #[why]) =>
      if let some r ← impossible? known then return r
      refuseGap s why
    | (``Outcome.ub, #[why]) =>
      if let some r ← impossible? known then return r
      refuse s m!"it can reach undefined behaviour: {← evalString why}"
    | (``Outcome.returned, _) =>
      if let some v := innerView? (← read) s then
        return ← Inner.atEnd m s v fun s o => finishVectors m known s o
      return ← finishVectors m known s o
    | _ =>
      if let some v := innerView? (← read) s then Inner.checkUnchanged s v
      return m.done s o (mkConst ``True) (mkConst ``True.intro)
  | (``Control.call, #[f, args]) =>
    if !f.isAppOf ``Val.builtin then
      let depth := depth s
      let calls := path.calls.dropWhile (·.depth ≥ depth)
      let key := callKey control
      -- The theorem of a call would have to say what it does to the objects of the elements.
      if (← read).placement.isSome && (s.getArg! 4).isAppOf ``List.nil && args.hasFVar && (innerView? (← read) s).isNone then
        if calls.any (·.key == key) && !(← get).recursive.contains key then
          startAgain "recursion" fun s => { s with recursive := s.recursive.push key }
        let st ← get
        if !st.inlined.contains key && (st.recursive.contains key || st.described.contains key ||
            (st.start != s && (← largeCall known s f args))) &&
            (st.recursive.contains key || (← filledVectors known s args)) then
          if let some r ← byTheorem? m known path s key then return r
      let id ← modifyGet fun s => (s.ids, { s with ids := s.ids + 1, followed := s.followed.insert key })
      let small := !(args.find? (·.isAppOf ``Val.obj)).isSome && (← statementCount s f args).all (· < 8)
      let path := { path with calls := { depth, key, id, repetitions := path.repetitions, small } :: calls }
      if let some (t, h) ← after? s then return ← advance m known path s t h
      if let some (t, h) ← byPlace? s then return ← placed known path t h
      let (t, pf) ← callStep s
      trace[julia.run] "{(← get).explored} steps, {path.splits} splits, depth {depth}: {← currentMethod? t}"
      return ← segment m known path s t pf
    let op := f.appArg!
    if (← read).floatingArithmetic.contains op.constName! then
      if let some site ← simdAt? s then pathError site.reason
    -- After discovering a loop, give its allocations symbolic cells even if
    -- an earlier concrete pass had a constant capacity.
    unless op.isConstOf ``Builtin.memorynew && !(← get).heads.isEmpty do
      if let some (t, h) ← after? s then return ← advance m known path s t h
    if op.isConstOf ``Builtin.muladd_float then
      let some (t, pf) ← muladdStep? s args | refuse s "it calls `muladd` on numbers other than Float64 and Float32"
      return ← segment m known path s t pf
    if fastFloatOps.contains op.constName! then
      refuse s m!"{op.constName!.getString!}: @fastmath allows any rewriting that is right for real numbers, so no finite list of answers exists; write the formula without @fastmath"
    if let some (t, pf) ← floatStep? s op args then return ← segment m known path s t pf
    let before := known.length
    let next (known : Known) (path : Path) (r h : Expr) : M Res := do
      let (t, pf) ← builtinStep s op args r h
      segment m known path s t pf (split := known.length != before)
    if let some r ← vectorStep? m s op args known path next then return r
    if let some (t, h) ← byPlace? s then return ← placed known path t h
    if !special.contains op.constName! then
      let ty := mkApp (mkConst ``Result) (mkConst ``BuiltinAction)
      let e := builtinE s op args
      -- An unknown place in memory: go to each one that is possible.
      let places := (args.listLit?.map (·.2)).getD [] |>.zip (placeArguments op.constName!) |>.filterMap fun (x, isPlace) =>
        if isPlace && x.hasFVar then some x else none
      unless places.isEmpty do
        if let some r ← eachValue? m s ty e (mkAppN (mkConst `places) places.toArray) known path next then return r
      return ← resolve m s ty e known path next
  | (``Control.returning, _) =>
    let path ← comeBack path (depth s)
    if let some (t, h) ← after? s then return ← advance m known path s t h
    return ← step known path
  | (``Control.running, _) =>
    let before := known.length
    if let some r ← memoryStep? m s known path (fun known path t pf =>
        segment m known path s t pf (split := known.length != before)) then return r
  | _ => pure ()
  if let some (t, h) ← after? s then return ← advance m known path s t h
  step known path
where
  placed (known : Known) (path : Path) (t h : Expr) : M Res := do
    if let some r ← checkStep known s t then return r
    modify fun st => { st with next := st.next.insert s (t, h) }
    advance m known path s t h
  step (known : Known) (path : Path) : M Res := do
    if let some (t, h) ← byPlace? s then return ← placed known path t h
    let before := known.length
    let run (g : Goal) := resolve g s stateTy (runE 1 s) known path fun known path t pf =>
      segment g known path s t pf (split := known.length != before)
    if (s.getArg! 6).isConstOf ``Control.running then
      if let some (fr, rest) := topFrame? s then
        let pc ← kw (mkApp2 (mkConst ``branchJoin) fr[1]! fr[3]!)
        if let some j := pc.rawNatLit? then
          if j != 0 then
            if let some r ← joinAt? m known path s rest (mkNatLit j) (some fr[4]!) run then return r
    run m
  /-- `path` came back from the calls for which at least `depth` frames waited. -/
  comeBack (path : Path) (depth : Nat) : M Path := do
    let mut path := path
    for c in path.calls.takeWhile (·.depth ≥ depth) do
      let n := (← get).returns.getD c.id 0 + 1
      modify fun s => { s with returns := s.returns.insert c.id n }
      -- If the paths split in a call inside this one, that one is to blame.
      if n > 1 && path.repetitions == c.repetitions && !c.small then
        path := { path with repetitions := path.repetitions + 1 }
        unless (← get).inlined.contains c.key do modify fun s => { s with repeated := s.repeated.push c.key }
    let st ← get
    if st.repeated.size ≥ mostRepetitions then
      let described := st.repeated.foldl (init := st.described) fun ks k => if ks.contains k then ks else ks.push k
      if described.size == st.described.size then
        modify fun s => { s with repeated := #[] }
      else
        startAgain "too many paths" fun s => { s with repeated := #[], described }
    return { path with calls := path.calls.dropWhile (·.depth ≥ depth) }
  /-- The state after `s`, if an earlier run found it. -/
  after? (s : Expr) : M (Option (Expr × Expr)) := do
    let some (t, h) := (← get).next[s]? | return none
    return if ← inScope h then some (t, h) else none

/-- Go on at `t`, the state after `s`, by `pf`. `split` says that this is one of several paths from `s`. -/
partial def segment (m : Goal) (known : Known) (path : Path) (s t pf : Expr) (split := false) : M Res := do
  if let some r ← checkStep known s t then return r
  let claim := eqE stateTy (runE 1 s) t
  let h ← match ← (match (← get).steps[claim]? with | some h => return if ← inScope h then some h else none | none => return none : M (Option Expr)) with
    | some h => pure h
    | none => do
      countStep
      let h ← lemma_ claim pf
      modify fun s => { s with steps := s.steps.insert claim h }
      pure h
  unless split do modify fun st => { st with next := st.next.insert s (t, h) }
  let r ← advance m known path s t h
  if r.dead || r.steps < longestProof then return r
  return { r with proof := ← lemma_ (mkAppN (mkConst ``Does) #[m.T, m.E, m.final, m.q, m.heads, s, r.out]) r.proof, steps := 0 }

/-- Go on at `t`, the state after `s`, by `h`. -/
partial def advance (m : Goal) (known : Known) (path : Path) (s t h : Expr) : M Res := do
  if let some o := m.over then
    if let some (pc, before) := o.join then
      if t.getArg! 3 == o.frames then throwError "a branch leaves the frame before its join"
      if let some (fr, rest) := topFrame? t then
        if rest == o.frames && fr[3]! == pc && (t.getArg! 6).isConstOf ``Control.running then
          let some (ssa, le) := restrict? (before.getD fr[4]!) fr[4]! | throwError "a branch lost an earlier SSA value"
          return ← leave m o known s t h (some (← atHead m.E t ssa le))
    else if t.getAppArgs[3]! == o.frames then return ← leave m o known s t h
  let some p := place? t | return m.seg 1 s t h (← continue_ m known path s t)
  let some site := site? t | throwError "no place"
  let again := jumpedBack s t
  let (t, h) ← if !again && !(← get).heads.contains p then pure (t, h) else do
    let (own, same) ← withOwnElements known t
    let (now, equal) ← match m.loops.find? (·.site == site) with
      | some head => if again then withCounted head.variants head.ssa known own else pure (own, rflE stateTy own)
      | none => pure (own, rflE stateTy own)
    pure (if now == t then (t, h) else (now, transE stateTy (runE 1 s) t now h (transE stateTy t own now same equal)))
  let separate := (← get).separate
  if let some (v, t', holds, le) ← if again || !separate then arrival? m.E m.loops known m.T t else pure none then
    let holds := asProof (mkApp2 m.heads v t') holds
    return { out := mkApp2 (mkConst ``Option.some [0]) (sumE m.T endTy) (mkApp3 (mkConst ``Sum.inl [0,0]) m.T endTy v)
             proof := mkAppN (mkConst ``Does.arrive) #[m.T, m.E, m.final, m.q, m.heads, s, t, v, t', h, holds, le] }
  let peeled := (← get).peeled
  -- The passes of an inner loop count from its start in each pass of the outer one.
  let path := if again || !separate || !(← get).heads.contains p then path else { path with visits := path.visits.filter (·.1 != site) }
  if (← get).heads.contains p && (peeled.filter (· == p)).size ≤ (path.visits.filter (·.1 == site)).length then
    let revision := (← get).revision
    let some (fr, _) := topFrame? t | throwError "no frame"
    let some pc := fr[3]!.nat? <|> fr[3]!.rawNatLit? | throwError "no statement"
    let some (ssa, le) := restrict? (if separate || peeled.contains p then ssaBefore pc fr[4]! else fr[4]!) fr[4]! | throwError "these are not SSA values"
    let loop (head : Expr) : M Res := try loopFrom m known path head p site catch e =>
      -- A loop with a counter that is known may still end if it is run pass by pass.
      if fatal e || (← get).revision != revision || (← get).news.isSome || (← get).widen.isSome ||
          !(path.visits.lookup site).any (fun (_, before) => countsUp before t) then throw e
      startAgain "loop" fun s => { s with heads := s.heads.erase p, unrolled := s.unrolled.push p }
    let (head, le, r) ← if let some v := innerView? (← read) t then do
        let (head, le) := withSsa t ssa le
        pure (head, mkApp4 (mkConst ``PlaceLe.of_ssa) m.E head t le, ← Inner.atHead m head v loop)
      else do
        let (head, le) ← atHead m.E t ssa le
        pure (head, le, ← loop head)
    let r := if r.dead || head == t then r else { r with proof := mkAppN (mkConst ``Does.mono) #[m.T, m.E, m.final, m.q, m.heads, head, t, r.out, m.isOpen, le, r.proof] }
    return m.seg 1 s t h r
  -- A loop is described as one if a pass of it had an undecided branch, or changed nothing.
  if again && !(← get).heads.contains p && !(← get).unrolled.contains p && (path.visits.lookup site).any (fun (splits, before) => splits < path.splits || forgetCount before == forgetCount t) then
    startAgain "loop" fun s => { s with heads := s.heads.push p }
  m.seg 1 s t h <$> explore m known { path with visits := (site, path.splits, t) :: path.visits } t

/-- Explore from `t`, the state after `s`. If `t` returns a computed number, put it in readable
form, and explore the rest of the run for every number in its place, so that later steps never
evaluate the computation again. -/
partial def continue_ (m : Goal) (known : Known) (path : Path) (s t : Expr) : M Res := do
  let control := t.getAppArgs[6]!
  let (``Control.returning, #[v]) := control.getAppFnArgs | explore m known path t
  let (``Val.bits, #[type, _, b]) := v.getAppFnArgs | explore m known path t
  -- Naming only the bits of an enum would forget which instances its storage permits.
  if closed b || b.isFVar || b.isAppOf ``enumBits then return ← explore m known path t
  let returning (b : Expr) := mkAppN t.getAppFn (t.getAppArgs.set! 6 (mkApp control.appFn! (mkApp v.appFn! b)))
  let ty ← inferType b
  let (b', hb) ← readable? type b
  if b == b' && b.isAppOf ``ite then return ← explore m known path t
  let t' := returning b'
  let simple := b'.isFVar || !b'.hasFVar || b'.isAppOf ``ite || (b'.isApp && b'.appArg!.isFVar && b'.getAppNumArgs == 1)
  if !simple then
    -- The number may have a name already.
    if let some (x, _, hx) := (← namedNumbers).find? (·.2.1 == b') then
      let F ← withLocalDeclD `b ty fun x => mkLambdaFVars #[x] (returning x)
      let h := mkAppN (mkConst ``congrArg [1,1]) #[ty, stateTy, b, x, F, ← mkEqTrans hb (← mkEqSymm hx)]
      return m.at_ t (returning x) h (← explore m known path (returning x))
  let r ← if simple then explore m known path t' else
    withName `number `v ty b' fun x _ => explore m known path (returning x)
  if b == b' then return r
  let F ← withLocalDeclD `b ty fun x => mkLambdaFVars #[x] (returning x)
  let h := mkAppN (mkConst ``congrArg [1,1]) #[ty, stateTy, b, b', F, hb]
  return m.at_ t t' h r
where
  readable? (type b : Expr) : M (Expr × Expr) := do
    if let some r ← loaded? b then return r
    if let some r ← withoutChoice? b then return r
    let (b₁, h₁) ← match s.getAppArgs[6]!.getAppFnArgs with
      | (``Control.call, #[f, args]) => match f.getAppFnArgs, args.listLit? with
        | (``Val.builtin, #[op]), some (_, args) => pure ((← intrinsicForm? op.constName! args type b).getD (b, ← mkEqRefl b))
        | _, _ => pure (b, ← mkEqRefl b)
      | _ => pure (b, ← mkEqRefl b)
    if ← isBoolType type then
      let (b₂, h₂) ← boolByte b₁
      return (b₂, ← mkEqTrans h₁ h₂)
    if b₁.isAppOf ``ite then return (b₁, h₁)
    let r ← simpWith [] b₁
    return (r.expr, ← mkEqTrans h₁ (← r.getProof' b₁))
  /-- A Boolean is stored as a byte that is 1 when a condition holds: simplify the condition. -/
  boolByte (b : Expr) : M (Expr × Expr) := do
    let same : MetaM (Expr × Expr) := return (b, ← mkEqRefl b)
    let (``ite, #[_, q, inst, x, y]) := b.getAppFnArgs | same
    unless (← payload x) == byte 1 && (← payload y) == byte 0 do return ← same
    let r ← simpWith [] q
    let h ← mkAppM ``Iff.of_eq #[← r.getProof' q]
    let q' := r.expr
    if q'.isAppOfArity ``Eq 3 && q'.appArg!.isConstOf ``Bool.true then
      let b' := storedBool q'.appFn!.appArg!
      return (b', mkApp2 (mkConst ``id [0]) (← mkEq b b') (← mkAppOptM ``byte_congr #[some q, some q', some inst, some b'.getAppArgs[2]!, some h]))
    let inst' ← synthInstance (mkApp (mkConst ``Decidable) q')
    let b' ← if q'.isConstOf ``True then pure (byte 1) else if q'.isConstOf ``False then pure (byte 0)
      else pure (storedBool (mkApp2 (mkConst ``Decidable.decide) q' inst'))
    return (b', mkApp2 (mkConst ``id [0]) (← mkEq b b') (← mkAppOptM ``bool_byte #[some q, some q', some inst, some inst', some h]))

/-- Enter at `t` a loop that an earlier path to the same place has described already. -/
partial def enterSolved? (m : Goal) (known : Known) (t site : Expr) : M (Option Res) := do
  for l in (← get).solved.reverse do
    unless l.site == site && (← inScope l.proof) do continue
    let #[X, T, _] := l.run.getAppArgs | continue
    unless T == m.T && l.proof.getAppArgs.extract 1 7 == #[m.T, m.E, m.final, m.q, m.heads, m.isOpen] do continue
    let (own, equal) ← withCounted l.variants l.ssa known t
    let (shape, ps) := (shapeOf own (texts := true)).run #[]
    let v := l.variants[0]!
    unless shape == v.shape do continue
    let args ← v.values ps
    unless fillPositions v.vary v.held v.payloads args.toArray == ps do continue
    let claims := v.invariants.map (atPayloads ps)
    let proofs ← claims.mapM (proveInvariant? known)
    unless proofs.all (·.isSome) do continue
    let x₀ := injectShape X l.variants.size 0 (tupleE (v.tys.zip args))
    let start := asProof (l.invariant.beta #[x₀]) (conjoined (claims.zip (proofs.filterMap id)))
    let r : Res := { out := mkApp l.run x₀, proof := mkApp2 l.proof x₀ start }
    trace[julia.calls] "the loop has a theorem already"
    return some (if own == t then r else m.at_ t own equal r)
  return none

/-- Prove a pass for every shape of the loop head, starting at `t`. A new
shape or variable changes the domain of all the passes, so retry them together. -/
partial def loopFrom (m : Goal) (known : Known) (path : Path) (t : Expr) (place : Nat × Expr × Expr) (site : Expr) : M Res := do
  if let some r ← enterSolved? m known t site then return r
  let (shape, ps) := (shapeOf t (texts := true)).run #[]
  let some (fr, _) := topFrame? t | throwError "no frame"
  let before? := (path.visits.lookup site).map (·.2)
  let path := { path with visits := (site, path.splits, t) :: path.visits }
  let scope ← getLCtx
  let run (head : Head) : M Res := do
    let variants := head.variants
    let first := variants[0]!
    let args ← first.values ps
    let start ← head.holds 0 known (fillPositions first.vary first.held ps args.toArray)
    let domains := variants.map fun v => prodTy v.tys
    let X := domains.pop.foldr sumE domains.back!
    let states ← variants.mapIdxM fun i v => withLocalDeclD `x domains[i]! fun x => do
      let payloads := fillPositions v.vary v.held v.payloads (projections v.tys x).toArray
      let s := fillShape v.shape payloads
      let inv := conjunction (v.invariants.map (atPayloads payloads))
      let open_ := mkApp2 (mkConst ``unfinished_running) s (rflE (mkConst ``Control) (mkConst ``Control.running))
      return (← mkLambdaFVars #[x] s, ← mkLambdaFVars #[x] inv, ← mkLambdaFVars #[x] open_)
    let S := onShapes X stateTy (states.map (·.1))
    let I := onShapes X (.sort 0) (states.map (·.2.1))
    let hr ← withLocalDeclD `x X fun x => do
      byShape (← mkLambdaFVars #[x] (mkApp (mkConst ``Unfinished) (mkApp S x))) (states.map (·.2.2))
    let T' := sumE X m.T
    let here := mkApp3 (mkConst ``Holding) X I S
    let heads' := elimE X m.T here m.heads
    let isOpen := mkAppN (mkConst ``elim_open) #[X, m.T, here, m.heads, mkApp4 (mkConst ``holding_open) X I S hr, m.isOpen]
    let inner : Goal := { m with T := T', heads := heads', isOpen }
    let mut passes := #[]
    for v in variants, i in [:variants.size] do
      let key := mkApp2 (mkConst `loop) site (toExpr v.vary)
      let key := if i == 0 then key else mkApp key (mkNatLit i)
      let r ← withVariables key (named "x" v.tys) fun xs => do
        let payloads := fillPositions v.vary v.held v.payloads xs
        let m' := { inner with loops := { head with xs } :: m.loops }
        withStanding (v.invariants.map (atPayloads payloads)).toList fun hs => do
          let r ← explore m' known path (fillShape v.shape payloads)
          if r.dead then
            if i == 0 then
              let h ← mkLambdaFVars xs (← overConjunction hs r.proof)
              return { r with proof := mkApp (h.beta args.toArray) start }
            if r.proof.hasAnyFVar (!scope.contains ·) then throwError "a loop shape cannot be reached"
            return r
          return { r with out := ← overTuple v.tys xs r.out, proof := ← overTuple v.tys xs (← overConjunction hs r.proof) }
      if r.dead then return r
      -- What follows the loop is not a part of it if there is only one pass.
      if i == 0 && (← get).separate && !(← get).repeating.contains head.id then return ← explore m known path t
      passes := passes.push r
    let body := onShapes X inner.outTy (passes.map (·.out))
    let hb ← withLocalDeclD `x X fun x => do
      let claim ← mkArrow (I.beta #[x]) (mkAppN (mkConst ``Does) #[T', m.E, m.final, m.q, heads', S.beta #[x], body.beta #[x]])
      let proof ← byShape (← mkLambdaFVars #[x] claim) (passes.map (·.proof))
      lemma_ (← mkForallFVars #[x] claim) proof
    let infos ← variants.mapIdxM fun i v => if i == 0 then v.info t before? else v.info v.shape none
    let info : LoopInfo := { toLoopShape := infos[0]!, variants := if infos.size == 1 then #[] else infos }
    let number ← modifyGet fun s => (s.found.size, { s with found := s.found.push info })
    let x₀ := injectShape X variants.size 0 (tupleE (first.tys.zip args))
    let whole := mkAppN (mkConst ``loop) #[X, m.T, tagLoop number body]
    let proof := mkAppN (mkConst ``Does.loop) #[X, m.T, m.E, m.final, m.q, m.heads, m.isOpen, I, S, body, hr, hb]
    modify fun s => { s with solved := s.solved.push { site, ssa := head.ssa, variants, invariant := I, run := whole, proof } }
    return { out := mkApp whole x₀, proof := mkApp2 proof x₀ (asProof (I.beta #[x₀]) start) }
  let key := mkAppN t ((known.map (·.2.2) ++ (← standing)).toArray ++ (← namedNumbers).map (·.2.2))
  let rec attempt (variants : Array LoopVariant) : M Res := do
    let id ← modifyGet fun s => (s.ids, { s with ids := s.ids + 1, widen := none })
    try run { id, site, place, ssa := fr[4]!, variants, scope, known } catch e =>
      let some (owner, variants) := (← get).widen | throw e
      if owner != id then throw e
      modify fun s => { s with learnt := s.learnt.insert key variants }
      attempt variants
  attempt ((← get).learnt.getD key #[{ shape, payloads := ps }])

/-- The call that `m` describes is over at `t`, one step after `s`. -/
partial def leave (m : Goal) (o : Over) (known : Known) (s actual h : Expr) (restricted : Option (Expr × Expr) := none) : M Res := do
  let (actual, h) ← if restricted.isSome then pure (actual, h) else do
    let (own, he) ← withOwnElements known actual
    let (sized, hs) ← withFixedSizes known own
    let globals := (← read).globals
    let (related, hr) ← relatedStorage sized ((Array.range' globals (heapLength own - globals)).map mkNatLit) known
    let (stored, hm) ← withMemorySizes related known
    let (plain, hp) ← withoutNames m.root stored
    if plain == actual then pure (actual, h) else
      let equal := transE stateTy actual own plain he (transE stateTy own sized plain hs
        (transE stateTy sized related plain hr (transE stateTy related stored plain hm hp)))
      pure (plain, transE stateTy (runE 1 s) actual plain h equal)
  let restricted ← if restricted.isSome then pure restricted else reachable? m.E actual
  let (t, le) := restricted.getD (actual, mkApp2 (mkConst ``PlaceLe.refl) m.E actual)
  let (shape, ps) := (shapeOf t).run #[]
  let storage := storagePositions shape (← read).globals
  let stop (n : News) : M Res := do
    modify fun s => { s with news := some (o.id, n) }
    throwError "news about a call"
  -- What the call decided about its arguments on the way: that an index is in range, or that no element was asked for.
  let decided := known.toArray.filterMap fun (q, sign, _) =>
    let p := if sign then q else neg q
    if p.hasAnyFVar (!m.root.contains ·) then none else some p
  -- Positions in `fixed` have variables already and keep them.
  let ret (vary : Array Nat) (fixed : Array Nat := #[]) : M Ret := do
    let full ← storage.filterMapM fun v => do
      let some i := v.hidden[0]? | return none
      unless ps[i]!.hasFVar do return none
      return (← prove? known (mkIntEq (natToInt ps[i]!) (toIntE ps[v.size]!))).map fun _ => i
    let (pattern, vary) := storagePattern storage ps vary fixed full
    let (pattern, vary) := memoryPattern shape (← read).globals ps pattern vary
    -- As for a pointer argument, keep the caller's relation between the pointer and the memory it indexes.
    if let (``Control.returning, #[v]) := (shape.getArg! 6).getAppFnArgs then
      -- A string's initialized bytes and length must stay related to the caller's inputs.
      -- Abstracting them independently loses that equality when the caller reads the result.
      if let (``Val.obj, #[a]) := v.getAppFnArgs then
        if let some mem := memoryAt? (t.getArg! 2) a then
          if !vary.isEmpty && (← isJuliaType (← read).world (mem.o.getArg! 0) ``WellKnown.string) &&
              !(← get).recursive.contains (callKey (m.active.head!.shape.getArg! 6)) then
            throwError "the call returns a string whose storage depends on the caller"
      if let (``Val.pointer, #[_, _, p]) := v.getAppFnArgs then
        if let some i := p.appArg!.rawNatLit? then
          if vary.contains i && !(← get).recursive.contains (callKey (m.active.head!.shape.getArg! 6)) then
            throwError "the call returns a pointer into its argument"
    let args := vary.foldl (fun ps i => ps.set! i (atPosition i)) pattern
    -- A fact about the inputs alone can hold only on this return path.
    -- For example, a fresh one-element array can mean the input was empty.
    let holds (p : Expr) := return (← proveInvariant? known (atPayloads ps p)).isSome
    let claims ← (← storageFacts (fillShape shape args) holds).filterM holds
    let objects ← (Array.range ps.size).filterMapM (goodClaim? known shape ps)
    let isError := t.getAppArgs[6]!.isAppOf ``Control.unwinding
    let sizes := (← equalSizes known).toArray.filterMap fun (xs, ys, h) =>
      let E := xs.getAppArgs[0]!.appArg!
      let same := mkNatEq (mkApp2 (mkConst ``Array.size [0]) E xs) (mkApp2 (mkConst ``Array.size [0]) E ys)
      if h.hasAnyFVar (!m.root.contains ·) && !same.hasAnyFVar (!m.root.contains ·) then some same else none
    let conditions := sizes ++ (← conditionsOfBooleans known shape ps m.root)
    return { shape, payloads := pattern, vary, claims := claims ++ objects ++ conditions ++ (if isError then #[] else decided)
             held := ← heldAt shape vary, isError }
  let some i := o.rets.findIdx? (·.shape == shape) | do
    -- A payload that is not a function of the arguments gets a variable. So does a changed number of NaN choices, which
    -- differs from path to path.
    let counts := countPositions? shape
    stop (.ret none (← ret ((Array.range ps.size).filter fun j =>
      ps[j]!.hasAnyFVar (!m.root.contains ·) || counts.any (·.2 == j) && !ps[j]!.isFVar)))
  let r := o.rets[i]!
  let moved := (Array.range ps.size).filter fun j => !r.vary.contains j && ps[j]! != atPayloads ps r.payloads[j]!
  unless moved.isEmpty do
    let related := moved.filter fun j => (r.payloads[j]!.find? (·.isAppOf `position)).isSome
    let new ← ret ((r.vary ++ moved).qsort (· < ·)) (r.vary ++ related)
    let before := r.claims.filter fun p => p.isAppOf ``OnlyIf && !new.claims.contains p
    return ← stop (.ret (some i) { new with claims := new.claims ++ before })
  let x := tupleE (r.tys.zip (← loadAll r.vary r.held ps).toList)
  -- Past the enclosing loops, then past the other ways to be over.
  let rec inject (n : Nat) (T : Expr) : Expr :=
    let (X, T') := (T.getArg! 0, T.getArg! 1)
    match n with
    | 0 => mkApp3 (mkConst ``Sum.inl [0,0]) X T' x
    | n+1 => mkApp3 (mkConst ``Sum.inr [0,0]) X T' (inject n T')
  let v := inject (m.loops.length + i) m.T
  let claims := r.claims.map (atPayloads ps)
  let facts ← claims.filterMapM fun p => return (← proveInvariant? known p).map (p, ·)
  -- What holds only after some of the ways here is no promise.
  if facts.size < claims.size then
    let kept := (r.claims.zip claims).filterMap fun (claim, p) => if facts.any (·.1 == p) then some claim else none
    return ← stop (.ret (some i) { r with claims := kept })
  let isHead := asProof (mkApp2 m.heads v t) (holding claims (conjoined facts) t)
  return { out := mkApp2 (mkConst ``Option.some [0]) (sumE m.T endTy) (mkApp3 (mkConst ``Sum.inl [0,0]) m.T endTy v)
           proof := mkAppN (mkConst ``Does.arrive) #[m.T, m.E, m.final, m.q, m.heads, s, actual, v, t, h, isHead, le] }

/-- Describe a call in a heap containing only the session and its arguments. -/
partial def byTheorem? (m : Goal) (known : Known) (path : Path) (s key : Expr) : M (Option Res) := do
  let cfg ← read
  unless cfg.placement.isSome && (s.getArg! 4).isAppOf ``List.nil do return none
  let (coded, equal) ← encodedSizes s known
  let some (small, addresses) := canonical? coded cfg.globals #[] true (← fixedFacts) | return none
  -- References in a memory are a part of the shape of a state, with the number of its slots.
  if !(← get).recursive.contains key && ((small.getArg! 2).find? fun e => e.isAppOfArity ``MemoryData.mk 6 &&
      (e.getArg! 3).isAppOf ``refCells && (e.getArg! 2).isAppOf ``count && (e.getArg! 2).appArg!.isAppOf ``Array.size).isSome then return none
  let use (c : Callee) (args : Actual) : M (Option Res) := do
    let a ← transport small coded addresses true
    let r ← resume m known path a c args
    return some (if s == coded then r else m.at_ s coded equal r)
  let (shape, ps) := (shapeOf small).run #[]
  let simdCaller ← simdAt? s
  let catching ← hasCatch s
  for c in m.active do
    if c.simdCaller != simdCaller || c.catching != catching then continue
    if let some args ← fits? c known shape ps true then
      if c.rets.isEmpty && !c.neverOver then
        modify fun s => { s with news := some (c.id, .unknown) }
        throwError "it always calls itself"
      return ← use c args
  if m.active.any fun c => callKey (c.shape.getArg! 6) == key then
    throwError "the recursive call changes its reachable objects"
  let lctx ← getLCtx
  -- A straight chain shares one allowance. After a split keep a quarter for what the caller does next, and half if the other side waits.
  let limit := cfg.stepEnd.getD (julia.stepLimit.get (← getOptions))
  let remaining := limit - (← get).explored
  let budget := if path.splits == 0 then remaining else if path.waiting then remaining / 2 else remaining * 3 / 4
  -- Prefer a later, fuller proof. Retry a partial proof only with twice its allowance.
  let callees := (← get).callees
  for i in [:callees.size] do
    let c := callees[callees.size - 1 - i]!
    if c.simdCaller != simdCaller || c.catching != catching then continue
    if c.cutAt.any (fun n => budget > n && budget ≥ 2 * n) then continue
    unless c.prove.hasAnyFVar (!lctx.contains ·) do
      if let some args ← fits? c known shape ps false then
        if c.cutAt.isSome then modify fun s => { s with cuts := s.cuts + 1 }
        return ← use c args
  -- A cached size is part of its vector, not another unknown input.
  let control := small.getArg! 6
  let nums := ((shapeOf control).run #[]).2
  unless nums.any (fun v => v.hasFVar && !v.isAppOf ``sizeBits) || (← get).recursive.contains key || (← directCall small) do return none
  let revision := (← get).revision
  let start ← IO.monoMsNow
  let count := (← get).explored
  let stepEnd := some (count + budget)
  let cuts := (← get).cuts
  let c ← try withTheReader Cfg ({ · with simdCaller, catching, stepEnd }) (describeAgain m known small shape ps) catch e =>
    if fatal e || (← get).revision != revision || (← get).news.isSome || (← get).recursive.contains key then throw e
    trace[julia.calls] "description failed after {(← IO.monoMsNow) - start} ms and {(← get).explored - count} steps: {e.toMessageData}"
    modify fun s => { s with inlined := s.inlined.push key }
    return none
  trace[julia.calls] "described {(← get).called[c.info]!.name}, {(← IO.monoMsNow) - start} ms, {(← get).explored - count} steps, {c.rets.size} returns"
  let c := if (← get).cuts == cuts then c else { c with cutAt := some budget }
  modify fun s => { s with callees := s.callees.push c }
  let some args ← fits? c known shape ps false | return none
  use c args

/-- Check the shape and the facts required by the call's theorem. -/
partial def fits? (c : Callee) (known : Known) (shape : Expr) (ps : Array Expr) (active : Bool) : M (Option Actual) := do
  unless shape == c.shape do return none
  let moved := (Array.range ps.size).filter fun j => atPayloads ps c.pattern[j]! != ps[j]!
  unless moved.isEmpty do
    unless active do return none
    modify fun s => { s with news := some (c.id, .arguments ((c.vary ++ moved).qsort (· < ·))) }
    throwError "news about a call"
  let xs ← loadAll c.vary c.held ps
  let claims := c.claims.map (atPayloads ps)
  let mut proofs := #[]
  for p in claims do
    let some h ← proveInvariant? known p | return none
    proofs := proofs.push (p, h)
  return some { xs, valid := conjoined proofs }

/-- Go on after the call, once for each kind of return from it. -/
partial def resume (m : Goal) (known : Known) (path : Path) (a : Transport) (c : Callee) (args : Actual) : M Res := do
  let s := a.large
  let x := tupleE (c.tys.zip args.xs.toList)
  let r := c.run.beta #[x]
  -- Most functions are only mentioned by name here, and some are large.
  let r ← if c.run.isLambda && !r.isAppOf ``ite && (onlyEnd? r).isNone then pure r else reduceTuples r
  let way? ← if c.run.isLambda && r.isAppOf ``ite then onlyWay? known r else pure none
  let r := (way?.map (·.1)).getD <|
    if c.run.isLambda && (onlyEnd? r).isNone then mkApp4 (mkConst ``applied) (prodTy c.tys) c.T c.run x else r
  let (R, proof) ← a.call m c x args.valid r (way?.map (·.2))
  let run (g : Goal) := follow g known path s c.T c.rets c.info R r proof c.simdCaller.isSome
  -- Once placed, a callee's old backing store can be garbage. Only the
  -- caller knows whether another object or frame still refers to it.
  if c.rets.size > 1 && !c.rets.any (·.isError) && c.rets.any (heapLength ·.shape != heapLength c.rets[0]!.shape) then
    if let some (fr, rest) := topFrame? s then
      if let some i := fr[3]!.nat? <|> fr[3]!.rawNatLit? then
        let pc := mkNatLit (i + 1)
        if let some result ← joinAt? m known path s rest pc none run then return result
  run m

/-- A split and its join are a call whose result is the payload of the common state. -/
partial def joinAt? (m : Goal) (known : Known) (path : Path) (s rest pc : Expr) (ssa : Option Expr) (run : Goal → M Res) : M (Option Res) := do
  let id ← modifyGet fun s => (s.ids, { s with ids := s.ids + 1 })
  let rev := (← get).revision
  let root ← getLCtx
  let rec attempt (rets : Array Ret) : M (Option Res) := do
    let (T, heads, isOpen) ← overStates rets.toList
    let goal : Goal := {
      q := m.q, E := m.E, T, heads, isOpen, active := m.active, root
      over := some { id, frames := rest, rets, join := some (pc, ssa) } }
    let r ← try run goal catch e =>
      let st ← get
      if fatal e || st.revision != rev || st.widen.isSome then throw e
      let some (owner, news) := st.news | return none
      if owner != id then throw e
      modify fun st => { st with news := none }
      match news with
      | .ret none r => if rets.isEmpty then return ← attempt #[r] else return none
      | .ret (some _) r => return ← attempt #[r]
      | _ => throw e
    unless rets.size == 1 && !r.dead && (r.out.isAppOf ``ite || r.out.isAppOf ``after) do return none
    let ret := rets[0]!
    let types := ret.vary.map fun i => (typeAt ret.shape i).getD (mkConst ``JType.bottom)
    let info : CallInfo := { name := "branch", names := #[], types := #[], rets := #[(types, none)] }
    let tag ← modifyGet fun st => (st.called.size, { st with called := st.called.push info })
    trace[julia.calls] "joined at {pc} with {types.size} payloads"
    some <$> follow m known { path with splits := path.splits + 1 } s T rets tag heads r.out r.proof false
  attempt #[]

/-- Continue once per shape, whether a method returned or two branches met. -/
partial def follow (m : Goal) (known : Known) (path : Path) (s T : Expr) (rets : Array Ret) (info : Nat)
    (R r proof : Expr) (simd : Bool) : M Res := do
  let stateAfter (S t : Expr) : M Expr := do
    let (u, stuck) ← nfState (← reduceTuples (S.beta #[t]))
    if stuck.isSome then throwError "the state after a call depends on a payload"
    return u
  let exploreAfter (path : Path) (u : Expr) : M Res := do
    let (asked, equal) ← withAskedLengths known u
    let r ← explore m known path asked
    return if asked == u then r else m.at_ u asked equal r
  if let some (i, t) := onlyEnd? r then
    let here := (i.repeat (·.getArg! 4) R).getArg! 3
    let I := here.getArg! 1
    let claims ← reduceTuples (I.beta #[t])
    return ← withStanding (parts claims) fun hs => do
      let next ← exploreAfter path (← stateAfter here.appArg! t)
      if next.dead then throwError "the only return contradicts the caller's assumptions"
      let P ← withLocalDeclD `s stateTy fun s => mkLambdaFVars #[s] (mkAppN (mkConst ``Does) #[m.T, m.E, m.final, m.q, m.heads, s, next.out])
      let hk := mkAppN (mkConst ``resume_holding) #[here.getArg! 0, I, here.appArg!, t, P, ← overConjunction hs next.proof]
      return { next with proof := mkAppN (mkConst ``Does.resume) #[T, m.T, m.E, m.final, m.q, m.heads, R, s, r.appArg!.appArg!, next.out, m.isOpen, proof, hk] }
  let path := if rets.size > 1 then { path with splits := path.splits + 1 } else path
  let dead ← IO.mkRef (none : Option Res)
  let rec ways (i : Nat) (T R : Expr) : M (Expr × Expr) := do
    if h : i < rets.size then
      let tys := rets[i].tys
      let (X, T') := (T.getArg! 0, T.getArg! 1)
      let (S, R') := ((R.getArg! 3).appArg!, R.getArg! 4)
      let I := (R.getArg! 3).getArg! 1
      let (k, hk) ← withVariables (mkApp2 (mkConst `result) s (mkNatLit i)) (named "r" tys) fun ts => do
        let payload := tupleE (tys.zip ts.toList)
        let claims ← reduceTuples (I.beta #[payload])
        withStanding (parts claims) fun hs => do
        let next ← exploreAfter { path with waiting := path.waiting || i + 1 < rets.size } (← stateAfter S payload)
        if next.dead then
          if ts.any fun t => next.proof.containsFVar t.fvarId! then throwError "a result that the call cannot have"
          dead.set next
        return (← overTuple tys ts next.out, ← overTuple tys ts (← overConjunction hs next.proof))
      let (k', hk') ← ways (i + 1) T' R'
      return (mkAppN (mkConst ``Sum.elim [0,0,1]) #[X, T', m.outTy, k, k'],
        mkAppN (mkConst ``elim_holding) #[X, T', m.T, m.E, m.final, m.q, m.heads, I, S, R', k, k', hk, hk'])
    let k := mkApp (mkConst ``Empty.elim [1]) m.outTy
    return (k, mkAppN (mkConst ``noHeads_does) #[m.T, m.E, m.final, m.q, m.heads, k])
  let (k, hk) ← ways 0 T R
  if let some r ← dead.get then return r
  if simd && (undefinedOut r || (!rets.isEmpty && undefinedReturns k)) then
    return m.unknown s
  return { out := mkAppN (mkConst ``after) #[T, m.T, r, tagCall info k]
           proof := mkAppN (mkConst ``Does.call) #[T, m.T, m.E, m.final, m.q, m.heads, R, s, r, k, m.isOpen, proof, hk] }

/-- What a description finds out about its own loops and calls matters for no run around it: only the description starts
again. A choice that the whole run depends on is not its own, nor is a call that a run around it has followed already. -/
partial def describeAgain (m : Goal) (known : Known) (s shape : Expr) (ps : Array Expr) : M Callee := do
  let { revision, needsLater, described, followed, .. } ← get
  try
    let c ← describe m known s shape ps
    modify ({ · with followed })
    return c
  catch e =>
    let now ← get
    if fatal e || now.revision == revision || now.needsLater != needsLater ||
        (now.described.extract described.size now.described.size).any followed.contains then
      modify ({ · with followed })
      throw e
    trace[julia.calls] "{now.explored} steps: this call starts again, {e.toMessageData}"
    set { now with revision, followed, news := none, widen := none, repeated := #[] }
    describeAgain m known s shape ps

/-- Abstract the independent inputs, keeping relations between the fields of a vector. -/
partial def describe (m : Goal) (known : Known) (s shape : Expr) (ps : Array Expr) : M Callee := do
  let id ← modifyGet fun s => (s.ids, { s with ids := s.ids + 1 })
  let (template, initial) := inputPattern shape ps ((shapeOf (s.getArg! 2)).run #[]).2.size
  -- Only the caller knows that a text is not longer than memory can be.
  let short (text : Expr) := mkNatLT (mkApp2 (mkConst ``List.length [0]) (mkConst ``UInt8) text) (mkNatLit (2 ^ 41))
  let texts ← (positions shape).toList.zipIdx.filterMapM fun (holds, i) => do
    unless holds matches some .text && ps[i]!.hasFVar && (← prove? known (short ps[i]!)).isSome do return none
    return some i
  let E := toExpr (Array.range (heapLength s))
  let rec attempt (vary : Array Nat) : M Callee := do
    let pattern := vary.foldl (fun ps i => ps.set! i (atPosition i)) template
    let held ← heldAt shape vary
    let holds := positions shape
    let tys := (vary.zip held).toList.map fun (i, held) => held.type shape holds[i]?.join
    let onCaller (p : Expr) := return (← prove? known (atPayloads ps p)).isSome
    let claims := (← storageFacts (fillShape shape pattern) onCaller) ++ (← fillingFacts shape pattern onCaller) ++
      texts.map fun i => short pattern[i]!
    let r ← withCall m shape tys fun v => do
      let inputs := fillInputs pattern vary held v.xs
      let start := fillShape shape inputs
      let facts := claims.map (atPayloads inputs)
      let I ← v.over (conjunction facts)
      let c : Callee := { (default : Callee) with
        id, simdCaller := (← read).simdCaller, catching := (← read).catching
        shape, pattern, vary, held, tys, E, I, claims, S := ← v.over start }
      withStanding facts.toList fun hs => do
        let (t, first) ← callStep start
        ends m v hs c start t first #[] false
    match r with
    | .ok c => return c
    | .error vary => attempt vary
  attempt initial

/-- A recursive method may reveal new kinds of return before the induction hypothesis is complete. -/
partial def ends (m : Goal) (v : Variables) (hs : Array Expr) (c : Callee) (start t first : Expr) (rets : Array Ret) (neverOver : Bool) :
    M (Except (Array Nat) Callee) := do
  let (T, heads, isOpen) ← overStates rets.toList
  let c := { c with rets, neverOver, T, R := ← v.over heads }
  let r? ← withVariable c.shape `self (← mkArrow v.X (mkApp (mkConst ``Option [0]) (sumE T endTy))) fun self => do
    let ihTy ← withLocalDeclD `x v.X fun x => do mkForallFVars #[x] (← mkArrow (c.I.beta #[x]) (c.does v.q x (mkApp self x)))
    withVariable c.shape `ih ihTy fun ih => do
      let info ← modifyGet fun s => (s.called.size, { s with called := s.called.push default })
      let prove ← withLocalDeclD `q boundTy fun q => withLocalDeclD `x v.X fun x => withLocalDeclD `h (c.I.beta #[x]) fun h =>
        mkLambdaFVars #[q, x, h] (mkApp2 ih x h)
      let c := { c with run := self, info, prove }
      let inner : Goal := {
        q := v.q, E := c.E, T, heads, isOpen, over := some { id := c.id, frames := start.getArg! 3, rets }
        active := c :: (← m.active.mapM (·.weaken m.q v.q v.less)), root := ← getLCtx }
      let r ← try explore inner [] {} t catch e =>
        match (← get).news with
        | some (id, _) => if id == c.id then return none else throw e
        | none => throw e
      if r.dead then throwError "nothing can call it"
      let out ← v.over r.out
      let prove (run proof : Expr) : M Callee := do
        let prove ← withLocalDeclD `x v.X fun x => withLocalDeclD `h (c.I.beta #[x]) fun h => do
          let l ← lemma_ (c.does m.q x (run.beta #[x])) (proof.beta #[x, h])
          mkLambdaFVars #[m.q, x, h] l
        let summary ← callInfo t v.xs c
        modify fun s => { s with called := s.called.set! info summary }
        return { c with run, prove }
      if !r.out.containsFVar self.fvarId! then
        let proof := r.proof.replaceFVars #[v.q, v.less] #[m.q, mkApp (mkConst ``no_less) m.q]
        return some (← prove out (← v.proof hs (mkAppN (mkConst ``Does.seg) #[T, c.E, toExpr false, m.q, heads, start, t, r.out, mkNatLit 1, first, proof])))
      for r in rets, i in [0:rets.size] do
        if !r.isError && r.vary.isEmpty then
          if let some j := r.returned? then
            let held ← heldAt r.shape #[j]
            modify fun s => { s with news := some (c.id, .ret (some i) { r with vary := #[j], held }) }
            return none
      let body ← mkLambdaFVars #[self] out
      let mono ← monotoneProof v.X (sumE T endTy) body
      let call := start.getAppArgs[6]!
      let pending := mkApp4 (mkConst ``unfinished_call) start call.appFn!.appArg! call.appArg! (rflE (mkConst ``Control) call)
      let step ← mkLambdaFVars #[v.q, v.less, self, ih] (← v.proof hs r.proof)
      return some (← prove (mkApp4 (mkConst ``recursion) v.X (sumE T endTy) body mono) <|
        mkAppN (mkConst ``Does.recursion) #[v.X, T, c.E, m.q, body, mono, c.I, c.S, ← v.over t, c.R,
          ← v.proof hs pending, ← v.proof hs first, step])
  if let some c := r? then return .ok c
  let some (_, news) := (← get).news | throwError "no news"
  modify fun s => { s with news := none }
  match news with
  | .arguments vary => return .error vary
  | .unknown => ends m v hs c start t first rets true
  | .ret (some i) r => ends m v hs c start t first (rets.set! i r) false
  | .ret none r =>
    if rets.size ≥ 16 then throwError "its calls end in too many ways"
    let k := if r.isError then rets.size else (rets.findIdx? (·.isError)).getD rets.size
    ends m v hs c start t first (rets.extract 0 k ++ #[r] ++ rets.extract k rets.size) false

end

/-- The start of a call with the objects of the session as `Shared.lean` has evaluated them, and a proof that it is the
start `s₀`. Without that file, `s₀` itself. -/
def evaluatedStart (world config f args : Expr) (heap : Option Expr) (s₀ : Expr) : MetaM (Expr × Expr) := do
  let name := world.constName.getPrefix ++ `startHeap
  let some (_, _, r) := ((← getEnv).find? name).bind (·.type.eq?) | return (s₀, rflE stateTy s₀)
  let session := r.appArg!
  let start (heap : Expr) := mkAppN (mkConst ``startWith) #[world, config, heap, f, args]
  let some heap := heap | return (start session, mkAppN (mkConst ``startState_session) #[world, session, mkConst name, config, f, args])
  let change ← withLocalDeclD `heap (mkConst ``Heap) fun x =>
    mkLambdaFVars #[x] (heap.replace fun e => if e == mkApp (mkConst ``sessionHeap) world then some x else none)
  return (start (change.beta #[session]), mkAppN (mkConst ``startIn_session) #[world, session, mkConst name, config, f, args, change])

/-- An argument whose elements have objects: where these are, and how the machine stores the array. -/
structure InnerStart where
  home : Expr
  /-- `Beyond (sessionHeap w) home` -/
  beyond : Expr
  /-- `JuliaVector w α` -/
  α : Expr
  inst : Expr
  /-- The machine's type for the elements, their coding as a function of the addresses, and the claim about one element as a
  function of the number of objects in front. -/
  E : Expr
  family : Expr
  good : Expr
  storage : Expr
  zeroinit : Expr
  /-- The elements, what is around them, and where they are. -/
  xs : Expr
  around : Expr
  first : Expr
  length : Expr
  /-- The size field of the array. -/
  size : Expr
  /-- `Cells.Inside home` for all cells, and the claim about every element. -/
  inside : Expr
  claim : Expr
  deriving Inhabited

open Certify in
/-- Go on with `k` from the start state where the objects of the elements are behind those of the argument. `start` gives the
start with a heap and with the address of the argument. -/
def Inner.fromStart (m : Goal) (i : InnerStart) (start : Expr → Expr → Expr) (k : Expr → M Res) : M Res := do
  let cfg ← read
  let w := cfg.world
  let some (plain, closed) := cfg.placement | throwError "arguments whose elements have objects need a run that can move objects"
  let name := w.constName.getPrefix ++ `startHeap
  let some (_, _, r) := ((← getEnv).find? name).bind (·.type.eq?) | throwError "the objects of the session are not known"
  let (session, _) ← (nf (mkConst ``Heap) r.appArg!).run none
  let some known := knownObjects? session | throwError "the objects of the session are not known"
  let n := known.length
  let before := mkApp (mkConst ``sessionHeap) w
  let same := mkApp3 (mkConst ``session_eq) w session (asProof (← mkEq (mkApp (mkConst ``initialHeap) w) (mkApp2 (mkConst ``Result.ok) (mkConst ``Heap) session)) (mkConst name))
  let sizeOf := mkApp (mkConst ``Array.size [0]) objectTy
  let hsize := asProof (mkNatEq (mkApp sizeOf before) (mkNatLit n)) (← mkCongrArg sizeOf same)
  let s ← applyTo ``Start.mk [(`w, w), (`before, before), (`home, i.home), (`n, mkNatLit n), (`beyond, i.beyond), (`size, hsize)]
  let H := mkApp sizeOf i.home
  let header (a : Expr) := mkAppN (mkConst ``arrayObject) #[w, i.α, i.inst, a,
    mkApp2 (mkConst ``Offset.mk) (mkApp2 (mkConst ``Coding.size) i.E (i.family.beta #[mkApp (mkConst ``id [1]) (mkConst ``Nat)])) i.first, mkApp (mkConst ``ArrayShape.vector) i.size]
  let memory (a cells : Expr) := mkAppN (mkConst ``arrayMemory) #[w, i.α, i.inst, a, i.storage, i.zeroinit, mkApp (mkConst ``count) i.length, cells]
  let fill (C c : Expr) := mkAppN (mkConst ``Coding.fill) #[i.E, C, c, i.first, i.xs]
  let identity := mkApp (mkConst ``id [1]) (mkConst ``Nat)
  let next := mkNatAdd H (mkNatLit 1)
  let objects := #[header next, memory next (fill (mkApp i.family identity) i.around)]
  let objectsE := partOf?.mkList objectTy objects.toList
  let given := [(`w, w), (`before, before), (`home, i.home), (`n, mkNatLit n), (`objects, objectsE), (`s, s)]
  let v : InnerView := { (default : InnerView) with home := i.home, session := n, own := 2 }
  let p := mkApp3 (mkConst ``startPlacement) i.home (mkNatLit n) objectsE
  let f := mkApp (mkConst ``Placement.addr) p
  let viewTy := mkApp2 (mkConst ``View) i.home (v.keysWith #[])
  withView v #[] (asProof viewTy (← applyTo ``Start.view given)) fun v => do
    let here (o : Expr) : M Expr := do
      let (o, stuck) ← (nf objectTy (← Core.betaReduce o)).run none
      if stuck.isSome then throwError "an array of the start is not known"
      return o
    let at_ := mkNatLit (n + 1)
    let own := #[← here (header at_), ← here (memory at_ (fill (i.family.beta #[v.address]) (mkApp2 (mkConst ``Cells.move) v.address i.around)))]
    let heap := mkApp2 (mkConst ``Array.mk [0]) objectTy
      ((known.toArray ++ own).foldr (fun o rest => mkApp3 (mkConst ``List.cons [0]) objectTy o rest) v.tail)
    let (u, stuck) ← nfState (start heap (mkNatLit n))
    if stuck.isSome then throwError "the start state depends on a payload"
    let keys := mkApp2 (mkConst ``startKeys) (mkNatLit n) (mkApp2 (mkConst ``List.length [0]) objectTy objectsE)
    let hσ := asProof (eqE addressesTy v.address (mkApp2 (mkConst ``Inner.addr) i.home keys)) v.addressEq
    let hT := asProof (eqE objectsTy v.tail (mkApp2 (mkConst ``Inner.tail) i.home keys)) v.tailEq
    let addresses ← applyTo ``Start.addresses (given ++ [(`σ, v.address), (`hσ, hσ)]) (last := `hσ)
    let (_, hfixed) ← prove do
      let mut out := #[]
      for o in known, j in [0:n] do out := out.push (← object w heap f j o)
      return partOf?.mkList objectTy out.toList
    let knownE := partOf?.mkList objectTy known
    let map (xs : Expr) := mkApp4 (mkConst ``List.map [0,0]) objectTy objectTy (mkApp (mkConst ``HeapObject.move) f) xs
    let h₀ ← lemma_ (eqE objectsTy (map knownE) knownE) (asProof (eqE objectsTy (map knownE) knownE) hfixed)
    let move (o : Expr) := mkApp2 (mkConst ``HeapObject.move) f o
    let h₁ ← mkAppOptM ``move_arrayObject #[some f, some w, some i.α, some i.inst, some at_, some ((header at_).getArg! 4), some ((header at_).getArg! 5)]
    let h₂ ← applyTo ``start_memory <| [(`w, w), (`α, i.α), (`E, i.E), (`C, i.family), (`st, i.storage), (`z, i.zeroinit), (`home, i.home), (`f, f), (`g, v.address),
      (`j, at_), (`c, i.around), (`first, i.first), (`n, mkApp (mkConst ``count) i.length), (`xs, i.xs), (`inside, i.inside), (`hf, addresses)] ++ (← codingFields i.E i.family)
    let cons := mkApp (mkConst ``List.cons [0]) objectTy
    let h ← mkCongr (← mkCongrArg cons (asProof (eqE objectTy (move own[0]!) objects[0]!) h₁))
      (← mkCongr (← mkCongrArg cons (asProof (eqE objectTy (move own[1]!) objects[1]!) h₂)) (← mkEqRefl (mkApp (mkConst ``List.nil [0]) objectTy)))
    let more := given ++ [(`known, knownE), (`next, partOf?.mkList objectTy own.toList), (`T, v.tail), (`hT, hT),
      (`hk, asProof (← mkEq knownE (← mkAppM ``Array.toList #[before])) (← mkCongrArg (mkApp (mkConst ``Array.toList [0]) objectTy) (← mkEqSymm same))),
      (`h₀, h₀)]
    let hheap ← applyTo ``Start.heap (more ++ [(`h, h)])
    let hheap ← mkEqTrans hheap (← mkAppM ``push_two #[i.home, objects[0]!, objects[1]!])
    let some (_, _, heap₀) := (← inferType hheap).eq? | throwError "expected a movement equality"
    let real := start heap₀ H
    let good ← applyTo ``Start.good given
    let fits ← applyTo ``Start.fits ((more.filter (·.1 != `hk)) ++ [(`hk, rflE (mkConst ``Nat) (mkNatLit n)), (`h, rflE (mkConst ``Nat) (mkNatLit 2))])
    let he ← placedState real u p f good hheap none
    let le := mkAppN (mkConst ``PlaceLe.of_eq) #[m.E, u, real, p, good,
      mkApp3 (mkConst ``Placement.fixes_of_check) p m.E (rflE (mkConst ``Bool) (toExpr true)),
      asProof (mkNatLE (mkApp (mkConst ``Placement.n) p) (heapSize u)) fits, plain, closed, he]
    modify ({ · with start := u, fixed := #[] })
    let claimOf ← withLocalDeclD `lo (mkConst ``Nat) fun lo => do
      let all ← withLocalDeclD `i (mkConst ``Nat) fun j => do
        withLocalDeclD `h (mkNatLT j (mkApp2 (mkConst ``Array.size [0]) i.E i.xs)) fun h => do
          mkForallFVars #[j, h] ((i.good.beta #[lo]).beta #[mkApp4 (mkConst ``Array.getInternal [0]) i.E i.xs j h])
      mkLambdaFVars #[lo] all
    let claim ← mkEqMP (← mkCongrArg claimOf hsize) (asProof (claimOf.beta #[mkApp sizeOf before]) i.claim)
    let facts := [claimOf.beta #[mkNatLit n]]
    let innerObjects := own.map fun o => Expr.lam `g addressesTy (o.abstract #[v.address]) .default
    let r ← withStanding facts fun hs => do
      let r ← withReader (fun c => { c with innerObjects, innerFacts := [(i.xs, i.good.beta #[mkNatLit n], hs[0]!)] }) (k u)
      return { r with proof := mkAppN (← mkLambdaFVars hs r.proof) #[claim] }
    return if r.dead then r else
      { r with proof := mkAppN (mkConst ``Does.mono) #[m.T, m.E, m.final, m.q, m.heads, u, real, r.out, m.isOpen, le, r.proof] }

/-- Object arguments, including those in the immutable fields of other arguments. -/
def fixedRoots (args : Expr) : MetaM (Array Nat) := do
  let objects ← subterms args (·.isAppOfArity ``Val.obj 1)
  return (objects.filterMap fun v => v.appArg!.nat? <|> v.appArg!.rawNatLit?).qsort (· < ·)

theorem plain_choices (w : World) (choice : NaNChoice) (negative : Bool) (fused : Nat → Bool)
    (text : Option (Nat → List Val → List UInt8)) (sizes : MemcmpSizes) :
    (localConfig (withChoices w choice negative fused none text sizes)).Plain :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- Run the call `f args`, for unknown arguments `params`. Retry nonlocal operations
in the ordinary interpreter only before learning loops or proving calls. -/
partial def execute (base : Name) (params : Array Expr) (world config f args : Expr)
    (later : Option (Expr × Expr) := none) (heap : Option Expr := none) (leanType : Expr → MetaM (Option Expr) := fun _ => pure none)
    (before : St := {}) (rawType : Expr → MetaM (Option Expr) := fun _ => pure none) (inner : Option InnerStart := none) : MetaM (Res × St × Expr) := do
  let start (config : Expr) := match heap with
    | none => mkAppN (mkConst ``startState) #[world, config, f, args]
    | some heap => mkAppN (mkConst ``startIn) #[world, config, heap, f, args]
  let .lit (.natVal globals) ← kw (mkApp (mkConst ``globalObjects) world) | throwError "Julia's global objects cannot be counted"
  -- Argument cases are nested in the elaborator. A run may use only its own hypotheses,
  -- both when reusing steps and when proving bounds from the standing assumptions.
  let outer ← getLCtx
  let scope := outer.foldl (init := outer) fun scope d => if params.contains d.toExpr then scope else scope.erase d.fvarId
  withLCtx scope (← getLocalInstances) <| withLocalDeclD `q boundTy fun q => do
    let T := mkConst ``Empty
    let heads := mkConst ``noHeads
    let root ← getLCtx
    let once (config : Expr) : M Res := do
      let restricted := (← read).placement.isSome
      let actual := if restricted then mkApp (mkConst ``localConfig) config else config
      withReader ({ · with config := actual }) do
        let s₀ := start config
        let (s, h) ← evaluatedStart world config f args heap s₀
        let localize (s : Expr) := if restricted then mkApp (mkConst ``localState) s else s
        let h := if restricted then mkAppN (mkConst ``congrArg [1,1]) #[stateTy, stateTy, s₀, s, mkConst ``localState, h] else h
        if let some i := inner then
          let goal : Goal := { q, E := toExpr (#[] : Array Nat), T, heads, isOpen := mkConst ``noHeads_open, root }
          let address := mkApp2 (mkConst ``Array.size [0]) (mkConst ``HeapObject) i.home
          let from_ (heap a : Expr) := localize (mkAppN s.getAppFn #[world, config, heap, f, args.replace fun e => if e == address then some a else none])
          let real := localize s
          let r ← Inner.fromStart goal i from_ (explore goal [] {})
          if r.dead then throwError "no path is possible"
          return goal.seg 0 (localize s₀) real h r
        let (t, stuck) ← nfState (localize s)
        if stuck.isSome then throwError "the start state depends on a payload"
        let fixed ← fixedRoots (t.getArg! 6)
        modify ({ · with start := t, fixed })
        let goal : Goal := { q, E := toExpr fixed, T, heads, isOpen := mkConst ``noHeads_open, root }
        let r ← explore goal [] {} t
        if r.dead then throwError "no path is possible"
        return goal.seg 0 (localize s₀) t h r
    let rec tries (revision : Nat) (config : Expr) : M (Res × Expr) := do
      try return (← once config, config) catch e =>
        if e matches .internal .. then throw (runError e)
        let now := (← get).revision
        if now == revision then
          if (← get).separate || !(← get).reshaped then throw e
          trace[julia.run] "{(← get).explored} steps: each way into a loop is a loop of its own now, {e.toMessageData}"
          modify fun s => { s with
            separate := true, heads := #[], peeled := #[], unrolled := #[], described := #[], inlined := #[]
            widen := none, news := none, returns := {}, repeated := #[], followed := {} }
          return ← tries now config
        trace[julia.run] "{(← get).explored} steps, {← IO.monoMsNow} ms: start again, {e.toMessageData}"
        modify fun s => { s with news := none, returns := {}, repeated := #[], followed := {} }
        let some (x, v) := later | tries now config
        unless (← get).needsLater && config.containsFVar x.fvarId! do return ← tries now config
        modify (·.instantiate x v)
        tries now (config.replaceFVar x v)
    let run : M (Res × Expr × Bool) := do
      let closedName := world.constName.getPrefix ++ `worldClosed
      if let (``withChoices, #[_, choice, negative, fused, same, text, sizes]) := config.getAppFnArgs then
        let basic := mkAppN (mkConst ``withChoices) #[world, choice, negative, fused, ← mkNone (← inferType same).appArg!, text, sizes]
        let plain := mkApp6 (mkConst ``plain_choices) world choice negative fused text sizes
        let closed ← if (← getEnv).contains closedName then pure (mkConst closedName) else
          lemma_ (mkApp (mkConst ``World.Closed) world) (rflE (mkConst ``Bool) (toExpr true))
        try
          let (r, cfg) ← withReader ({ · with placement := some (plain, closed), later := none }) (tries 0 basic)
          return (r, cfg, true)
        catch e =>
          let .internal id _ := e | throw e
          unless id == nonlocalOp do throw e
          trace[julia.run] "a nonlocal operation needs the ordinary interpreter"
          modify fun st => { count := st.count, native := st.native, tables := st.tables, fuel := st.fuel, explored := st.explored }
      let (r, cfg) ← tries 0 config
      return (r, cfg, false)
    let (simdBodies, floatingArithmetic) ← simdTables world
    let cfg : Cfg := {
      world, ownObjects := heap.isSome, config, later, base, globals, tables := ← constantTables world
      leanType, rawType, simdBodies, floatingArithmetic, numberRules := some (← NumberRules.make false) }
    let ((r, config, restricted), st) ← checkedInBackground base <| (run.run cfg).run (before.forOthers root)
    trace[julia.run] "placement={restricted}, {st.callees.size} callees, {st.undefined.size} undefined sites"
    trace[julia.run] "DONE {st.explored} explored, {st.count} lemmas, {st.callees.size} described calls, {st.inlined.size} inlined, {st.revision} restarts"
    let args := #[T, toExpr st.fixed, heads, start config, r.out]
    let type ← mkForallFVars params (mkAppN (mkConst ``Runs) args)
    let proof := mkAppN (mkConst (if restricted then ``Runs.restricted else ``Runs.normal)) (args.push (← mkLambdaFVars #[q] r.proof))
    let value ← mkLambdaFVars params proof
    withOptions (Elab.async.set · false) do
      addDecl (.thmDecl { name := base, levelParams := [], type, value })
    return (r, st, config)

end J2L.Import
