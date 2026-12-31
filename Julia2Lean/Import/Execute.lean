import Lean.Elab.Tactic.Monotonicity
import Julia2Lean.Import.Arith
import Julia2Lean.Import.Does
import Julia2Lean.Import.Dispatch
import Julia2Lean.Import.Payloads
import Julia2Lean.Import.Bits
import Julia2Lean.Import.FloatExtrema
import Julia2Lean.Import.FloatSigns
import Julia2Lean.Import.FloatCompare
import Julia2Lean.Import.FloatConvert
import Julia2Lean.Import.Result
import Julia2Lean.Import.FloatMuladd
import Julia2Lean.Import.Result

/-!
# Running the machine on unknown arguments

An untrusted program (in `MetaM`) runs `J2L.step` on states whose payloads are variables,
using the kernel's own evaluator. Every claim it makes becomes a theorem the kernel
checks: each machine step `run 1 s = s'` is proved by evaluation, and the lemmas of
`Does.lean` join the steps, the branches, the loops and the calls.

Most calls are followed step by step. A method that calls itself gets a theorem of its own, for all
arguments and callers, and every call of it uses that theorem.
-/

namespace J2L.Import

open Lean Meta

/-- The number of objects on the heap before a call: Julia's global state. -/
def globalObjects (w : World) : Nat := w.heap.length

/-- An empty memory has nothing to change, and no Julia code can change a `String`. -/
def neverChanges (w : World) : Option HeapObject → Bool
  | some { memory := some m, ty, .. } => m.length == 0 || typeEgal [] ty (stringType w)
  | _ => false

structure Cfg where
  world : Expr
  config : Expr := mkApp (mkConst ``Config.forWorld) world
  /-- A variable in `config`, and the value it gets once the run depends on it. -/
  later : Option (Expr × Expr) := none
  /-- The theorems about single steps are named `base.1`, `base.2`, ... -/
  base : Name
  /-- Objects on the heap before the call: Julia's global state. -/
  globals : Nat
  /-- Those that are numeric tables of Base or a standard library. Runs may read them. -/
  tables : List Nat := []
  maxSteps : Nat
  /-- States may contain variables for whole parts of the machine, such as the heap. -/
  unknownParts : Bool := false

/-- What the readable version of a loop needs to know. -/
structure LoopInfo where
  /-- For each variable: its Julia type, its slot's name if it has one, and its payload
  one pass earlier, if that pass was explored on its own. -/
  types : Array Expr
  names : Array (Option Name)
  init : Array (Option Expr)

/-- One way in which a call can be over. -/
structure Ret where
  /-- The state, with every payload replaced by its position. -/
  shape : Expr
  payloads : Array Expr
  /-- The positions of the payloads that are not the same function of the arguments on every path. -/
  vary : Array Nat
  /-- Which of these hold a `Bool`. -/
  isBool : Array Bool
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

/-- What a call does, whoever makes it. Every expression is a function of the heap, the arguments, the frames that wait
and the exceptions that are being handled; `prove` takes the bound for runs that never end first. -/
structure Callee where
  id : Nat
  /-- The state that makes the call, with every payload replaced by its position. -/
  shape : Expr
  payloads : Array Expr
  vary : Array Nat
  isBool : Array Bool
  tys : List Expr
  /-- Does the theorem hold for every heap? -/
  anyHeap : Bool
  /-- For a call that is being described: the variable that stands for its heap. -/
  heap : Option Expr
  rets : Array Ret
  /-- No way in which the call can be over was found. -/
  neverOver : Bool := false
  T : Expr
  S : Expr
  R : Expr
  /-- The states in which the call is over, as functions of their payloads too. -/
  states : Array Expr
  /-- What the call does, as a function of the arguments. -/
  run : Expr
  prove : Expr
  info : Nat
  deriving Inhabited

/-- What the description of a call lacked. -/
inductive News where
  /-- Another way in which the call can be over, or a more general form of number `i`. -/
  | ret (i : Option Nat) (r : Ret)
  /-- Arguments that are different in a call inside. -/
  | arguments (vary : Array Nat)
  /-- A call of itself, before anything is known about how it can be over. -/
  | unknown

structure St where
  nfs : Std.HashMap Expr Expr := {}
  /-- The method that Julia chooses, and its lemma, by the choice to make. -/
  dispatches : Std.HashMap Expr (Expr × Expr) := {}
  /-- For each method table used so far: the constant with the names in its signatures, and a proof. -/
  tables : Std.HashMap Expr (Expr × Expr) := {}
  /-- What `getglobal` does with its arguments, and a proof, both as functions of the heap and the configuration. -/
  globalReads : Std.HashMap Expr (Option (Expr × Expr)) := {}
  /-- `relationFuel world` and the proof of its value, shared by every choice. -/
  fuel : Option (Expr × Expr) := none
  count : Nat := 0
  explored : Nat := 0
  /-- Step lemmas by the step they prove. -/
  steps : Std.HashMap Expr Expr := {}
  /-- The state after a state, and the lemma, for steps that did not split the run. -/
  next : Std.HashMap Expr (Expr × Expr) := {}
  /-- By the place of a run without its numbers and callers: the state after it, as a function of these, and the lemma. -/
  general : Std.HashMap Expr (Option (Expr × Expr)) := {}
  /-- The statements and calls whose steps depend on the heap. -/
  onHeap : Std.HashSet Expr := {}
  /-- Comparisons on a path that were decided or found undecided. -/
  decided : Std.HashMap Expr (Option (Bool × Expr)) := {}
  /-- The variables of `withVariable`. -/
  variables : Std.HashMap Expr FVarId := {}
  found : Array LoopInfo := #[]
  /-- Finer groups of positions to retry the loop with this head with. -/
  widen : Option ((Nat × Expr × Expr) × Array (Array Nat)) := none
  /-- Loop heads found so far, by their place: code after them ran again after an undecided branch. -/
  heads : Array (Nat × Expr × Expr) := #[]
  /-- Passes to run before describing a loop: one per time its first visit lacked a local
  variable that later passes have. -/
  peeled : Array (Nat × Expr × Expr) := #[]
  /-- Loops that are run pass by pass, and why they cannot be described as one. -/
  unrolled : Array ((Nat × Expr × Expr) × Exception) := #[]
  /-- Calls that get a theorem of their own, with their payloads abstracted, and those of them that cannot do without. -/
  described : Array Expr := #[]
  /-- Calls that cannot have one. -/
  inlined : Array Expr := #[]
  /-- How often each call returned: the run goes on once for each path through it. -/
  returns : Std.HashMap Nat Nat := {}
  /-- The calls that returned more than once, one entry for each time. -/
  repeated : Array Expr := #[]
  recursive : Array Expr := #[]
  callees : Array Callee := #[]
  called : Array CallInfo := #[]
  /-- News about the call with this number. -/
  news : Option (Nat × News) := none
  ids : Nat := 0
  /-- How often something was found out that every run has to know from its start. -/
  revision : Nat := 0
  /-- Does the run depend on `Cfg.later`? -/
  needsLater : Bool := false

/-- What was found out, with `v` in the place of the variable `x`. -/
def St.instantiate (s : St) (x v : Expr) : St :=
  let r (e : Expr) := e.replaceFVar x v
  { s with
    nfs := {}, steps := {}, decided := {}, found := #[], callees := #[], called := #[]
    next := s.next.fold (init := {}) fun m k (t, h) => m.insert (r k) (r t, r h)
    general := s.general.fold (init := {}) fun m k found => m.insert (r k) (found.map fun (t, h) => (r t, r h))
    variables := s.variables.fold (init := {}) fun m k x => m.insert (r k) x }

/-- After how many repetitions of what follows a call the calls get theorems, so that every path through them leads to one place. -/
def mostRepetitions : Nat := 32

abbrev M := ReaderT Cfg (StateRefT St MetaM)

/-- Something was found out that the run has to know from its start. -/
def startAgain (why : String) (change : St → St) : M α := do
  modify fun s => let s := change s; { s with revision := s.revision + 1 }
  throwError why

initialize registerTraceClass `julia.run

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
  return (Kernel.isDefEq (← getEnv) (← getLCtx) k (mkApp (mkConst ``WellKnown.bool) (mkApp (mkConst ``World.wk) (← read).world))) matches .ok true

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
      -- Where an element is does not depend on what the memory holds, though its index can mention that.
      if e.isAppOfArity ``refPointer 3 && closed (e.getArg! 1) then
        if let some n := (← kw e).rawNatLit? then return mkNatLit n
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
        if v.isFVar then return v
        let (v, a) ← expose v unknownParts ((← read).later.map (·.1))
        let a ← a.filterM fun a => return !(← whnfR (← inferType a)).isConstOf ``Nat
        if a.isNone then payload e else set a; return if unknownParts then markStuck v else v
    | .keep => if ty.isConstOf ``Int then payload e else return e
    | .data =>
      let unknownParts := (← read).unknownParts
      if unknownParts && ty.isConstOf ``Heap then return ← heapNf e
      let v ← kw e
      -- What is around a call.
      if v.isFVar && (unknownParts || ty.isAppOf ``List) then return v
      let some (c, args) ← isCtorApp? v | do
        let (v, a) ← expose v unknownParts ((← read).later.map (·.1))
        set (some (a.getD v))
        return if unknownParts then markStuck v else v
      let fn := v.getAppFn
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
      let some e' ← unfoldDefinition? e | throwError "unsupported change to the heap:{indentExpr e}"
      heapNf e'

end

def stateTy := mkConst ``State
def nfState (e : Expr) : M (Expr × Option Expr) := (nf stateTy e).run none
def runE (k : Nat) (s : Expr) : Expr := mkApp2 (mkConst ``run) (mkNatLit k) s

def eqE (ty a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) ty a b
def rflE (ty a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty a
def transE (ty a b c p q : Expr) : Expr := mkAppN (mkConst ``Eq.trans [1]) #[ty, a, b, c, p, q]

/-! ## Branch conditions -/

/-- Comparisons already decided on this path, with their proofs: `q` or `¬q`. -/
abbrev Known := List (Expr × Bool × Expr)

theorem only_true {q p : Prop} (h₁ : q → p) (h₂ : ¬q → False) : p := h₁ (Classical.byContradiction h₂)
theorem only_false {q p : Prop} (h₁ : q → False) (h₂ : ¬q → p) : p := h₂ h₁

structure Branch where
  p : Expr
  d : Expr
  /-- `F d` is the stuck term. -/
  F : Expr
  /-- A readable form of `p`, and a proof of `p = q`. -/
  q : Expr
  hq : Expr

def neg (p : Expr) : Expr := mkApp (mkConst ``Not) p

private theorem object_egal_self (w : World) (heap : Heap) (cfg : Config) (a : Nat) :
    egal (canonicalVal w heap cfg (.obj a)) (canonicalVal w heap cfg (.obj a)) = true := by
  cases h : stringBytes w heap cfg (.obj a) <;> simp [canonicalVal, h, egal]

/-- Lemmas that turn machine payloads into readable ones. -/
def readable : List Name := [``read64_binary, ``read32_binary, ``read64_sqrt, ``read32_sqrt,
  ``read64_extreme, ``read32_extreme, ``read64_abs, ``read32_abs, ``read64_neg, ``read32_neg,
  ``read64_round, ``read32_round, ``read64_fpext, ``read32_fptrunc, ``read64_fma, ``read32_fma, ``read64_muladd, ``read32_muladd,
  ``float_lt_false_of_le, ``float_lt_false_of_le32,
  ``read64_xor_sign, ``read32_xor_sign, ``float_lt_or_eq, ``float_lt_or_eq32,
  ``read64_copy, ``read32_copy, ``read64_copy_self, ``read32_copy_self,
  ``abs_read64_copy, ``abs_read32_copy, ``isNaN_read64_copy, ``isNaN_read32_copy,
  ``read64_copy_abs_rhs, ``read32_copy_abs_rhs, ``read64_copy_int, ``read32_copy_int,
  ``read64_copy_nan, ``read32_copy_nan, ``object_egal_self,
  ``float_ne_self, ``float_ne_self32, ``float_finite, ``float_finite32,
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
  for (_, _, h) in known do extra ← extra.addTheorem (.fvar h.fvarId!) h
  let ctx ← Simp.mkContext (simpTheorems := extra) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp e ctx (simprocs := #[← Simp.getSimprocs])
  return r

def branchOn (known : Known) (t d : Expr) : M Branch := do
  let ty ← whnfR (← inferType d)
  let F ← withLocalDeclD `d ty fun x => do
    mkLambdaFVars #[x] (t.replace fun e => if (marked? e).isSome then some x else none)
  -- A Boolean `b` is handled as the comparison `b = true`.
  let (p, d, F) ← if ty.isAppOfArity ``Decidable 1 then pure (ty.appArg!, d, F) else
    if ty.isConstOf ``Bool then do
      let p := eqE ty d (mkConst ``true)
      let inst := mkApp2 (mkConst ``instDecidableEqBool) d (mkConst ``true)
      let F' ← withLocalDeclD `d (mkApp (mkConst ``Decidable) p) fun x => do
        mkLambdaFVars #[x] (F.beta #[mkApp2 (mkConst ``Decidable.decide) p x])
      pure (p, inst, F')
    else throwError "the next step depends on the arguments in a way that cannot be split into cases. A common reason is an \
      array whose length depends on an argument"
  let r ← simpWith known p
  let hq ← r.getProof' p
  -- Branch on `q`, never on `¬q`.
  return { p, d, F, q := r.expr, hq }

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
      Lean.Elab.Tactic.Omega.omega (← facts.filterM fun f => do isProp (← inferType f)) g' {}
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
where find : MetaM (Option (Bool × Expr)) := do
  if b.q.isConstOf ``True then return some (true, mkConst ``True.intro)
  if b.q.isConstOf ``False then return some (false, mkConst ``not_false)
  if let some (_, sign, h) := known.find? (·.1 == b.q) then return some (sign, h)
  if let some h ← arith known b.q then return some (true, h)
  if let some h ← arith known (neg b.q) then return some (false, h)
  -- With what the numbers stand for.
  let facts := known.map (·.2.2)
  if let some h ← arithmetic? facts b.q (products := false) then return some (true, h)
  if let some h ← arithmetic? facts (neg b.q) (products := false) then return some (false, h)
  return none

/-- `e : ty` as one normal form, if every way of deciding its comparisons gives the same
one, with a proof of `e = result`. -/
partial def settle (ty : Expr) (known : Known) (e : Expr) : M (Option (Expr × Expr)) := do
  let (t, atom) ← (nf ty e).run none
  let some d := atom | return some (t, rflE ty t)
  if (← whnfR (← inferType d)).isConstOf ``Nat || (← read).later.any (·.1 == d) then return none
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
  let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) e sum | return none
  unless ← isDefEq (← inferType x.appArg!) (← inferType b) do return none
  let le ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HPow.hPow #[mkNatLit 2, n], ← mkAppM ``HPow.hPow #[mkNatLit 256, k]])
  let h := mkAppN (mkConst ``load_stored) #[n, k, le, x.appArg!]
  return some (x.appArg!, mkApp2 (mkConst ``id [0]) (eqE (← inferType b) b x.appArg!) h)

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
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) payload lhs | return none
    return some (rhs, mkApp2 (mkConst ``id [0]) (← mkEq payload rhs) h)
  let bits? (e : Expr) : Option Expr := if e.isAppOfArity ``Val.bits 3 then some e.appArg! else none
  let isSigned : M Bool := do
    let k := type.getAppArgs[0]!
    let wk := mkApp (mkConst ``World.wk) (← read).world
    [``WellKnown.int8, ``WellKnown.int16, ``WellKnown.int32, ``WellKnown.int64].anyM fun f =>
      return (Kernel.isDefEq (← getEnv) (← getLCtx) k (mkApp (mkConst f) wk)) matches .ok true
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
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) payload lhs | return none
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

/-- An enclosing loop: its head state with every payload replaced by its position, the
groups of positions that vary together, and the payloads at the other positions. -/
structure Head where
  site : Expr
  shape : Expr
  payloads : Array Expr
  vary : Array (Array Nat)
  /-- Which groups hold a `Bool`. -/
  isBool : Array Bool
  /-- The loop's variables, and their type `X`. -/
  xs : Array Expr
  X : Expr
  place : Nat × Expr × Expr
  ssa : Expr

/-- The call that a run describes. -/
structure Over where
  id : Nat
  /-- Variables for the frames that wait. -/
  frames : Expr
  rets : Array Ret

/-- What a result says: `Does q heads s out`, relative to the enclosing `loops`, innermost first. -/
structure Goal where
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

structure Path where
  splits : Nat := 0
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
  deriving Inhabited

def outcomeTy := mkConst ``Outcome
def sumE (a b : Expr) : Expr := mkApp2 (mkConst ``Sum [0,0]) a b

def Goal.outTy (g : Goal) : Expr := mkApp (mkConst ``Option [0]) (sumE g.T outcomeTy)

def Goal.done (g : Goal) (s o : Expr) : Res where
  out := mkApp2 (mkConst ``Option.some [0]) (sumE g.T outcomeTy) (mkApp3 (mkConst ``Sum.inr [0,0]) g.T outcomeTy o)
  proof := mkAppN (mkConst ``Does.done) #[g.T, g.q, g.heads, s, o, rflE (mkConst ``Control) (mkApp (mkConst ``Control.finished) o)]

def Goal.seg (g : Goal) (k : Nat) (s t h : Expr) (r : Res) : Res := if r.dead then r else
  { r with proof := mkAppN (mkConst ``Does.seg) #[g.T, g.q, g.heads, s, t, r.out, mkNatLit k, h, r.proof] }

/-- `s = t`, by `h`. -/
def Goal.at_ (g : Goal) (s t h : Expr) (r : Res) : Res := if r.dead then r else
  { r with proof := mkAppN (mkConst ``Does.at_) #[g.T, g.q, g.heads, s, t, r.out, h, r.proof] }

/-- `r₁` and `r₂` are what happens under `q` and `¬q`, each with a proof that takes that condition. -/
def Goal.split (g : Goal) (s q : Expr) (r₁ r₂ : Res) : MetaM Res := do
  if r₁.dead && r₂.dead then return { r₁ with proof := mkApp r₂.proof r₁.proof }
  if r₁.dead || r₂.dead then
    let r := if r₁.dead then r₂ else r₁
    return { r with proof := mkAppN (mkConst (if r₁.dead then ``only_false else ``only_true)) #[q, mkAppN (mkConst ``Does) #[g.T, g.q, g.heads, s, r.out], r₁.proof, r₂.proof] }
  let inst ← synthInstance (mkApp (mkConst ``Decidable) q)
  return { out := mkAppN (mkConst ``ite [1]) #[g.outTy, q, inst, r₁.out, r₂.out]
           proof := mkAppN (mkConst ``Does.split) #[g.T, g.q, g.heads, s, r₁.out, r₂.out, q, inst, r₁.proof, r₂.proof] }

/-- `f(x::Int64) @ Main /folder/file.jl:3` for the reader: the folder is not interesting. -/
def methodLabel (name : String) : String :=
  match name.splitOn " @ " with
  | signature :: place => s!"`{signature}`, {((" @ ".intercalate place).splitOn "/").getLast!}"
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

/-- Stop: the method cannot be imported, because of what happens in state `s`. -/
def refuse (s : Expr) (reason : MessageData) : M α := do
  if ← buildsText s then
    throwError "it turns values into text while it runs, which is not supported. In an error message, leave the values out"
  match ← currentMethod? s with
  | some m => throwError "{reason} (in {m})"
  | none => throwError reason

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
      refuse s m!"it needs something julia2lean does not model: {why}"
  missingBodies.modify (·.push { name, call })
  refuse s m!"it calls {methodLabel name}, whose code was not exported"

/-- If the conditions on this path exclude each other: a result for it. -/
def impossible? (known : Known) : M (Option Res) := do
  return (← arithmetic? (known.map (·.2.2)) (mkConst ``False)).map fun proof => { out := default, proof, dead := true }

mutual

/-- Decide the comparisons `e : ty` is stuck on, one path at a time, and go on with `k`
from each normal form. `s` is the state the results are about. -/
partial def resolve (m : Goal) (s ty e : Expr) (known : Known) (path : Path)
    (k : Known → Path → Expr → Expr → M Res) : M Res := go known path e (rflE ty e)
where
  /-- Go on with `e'`, which is `e` with some comparisons decided, by `eq : e = e'`. -/
  go (known : Known) (path : Path) (e' eq : Expr) : M Res := do
    if let some (t, pf) ← (try settle ty known e' catch e => refuse s e.toMessageData) then return ← k known path t (transE ty e e' t eq pf)
    let (t, atom) ← (nf ty e').run none
    let some d := atom | throwError "not stuck"
    if (← read).later.any (·.1 == d) then
      startAgain "the run depends on a choice" fun s => { s with needsLater := true }
    if (← whnfR (← inferType d)).isConstOf ``Nat then
      -- `e'` has proofs about the unknown number in it, and `e` has not.
      if let some r ← eachValue? m s ty e d known path k then return r
      refuse s "it computes an index, for example into a table, that can have too many values"
    let b ← branchOn known t d
    let side (known : Known) (path : Path) (sign : Bool) (h : Expr) : M Res := do
      let (e'', pf) ← b.decide ty sign h
      go known path e'' (transE ty e e' e'' eq pf)
    if let some (sign, h) ← b.known? known then return ← side known path sign h
    if ← buildsText s then refuse s "it turns a number into text"
    trace[julia.run] "{(← get).explored} steps: undecided {b.q}"
    let under (sign : Bool) : M Res :=
      withVariable (mkConst `h) `h (if sign then b.q else neg b.q) fun h => do
        let r ← side ((b.q, sign, h) :: known) { path with splits := path.splits + 1 } sign h
        if !r.dead && r.out.containsFVar h.fvarId! then throwError "the result mentions a path hypothesis"
        return { r with proof := ← mkLambdaFVars #[h] r.proof }
    let some x ← (try some <$> under true catch e => do
        let some (_, .unknown) := (← get).news | throw e
        pure none)
      | do
        -- The other path can say how the call is over.
        let news := (← get).news
        modify fun s => { s with news := none }
        discard <| under false
        modify fun s => { s with news }
        throwError "it always calls itself"
    m.split s b.q x (← under false)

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
            let r ← next ((q, sign, h) :: known) { path with splits := path.splits + 1 } h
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
  withOptions (Elab.async.set · false) do
    addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkAppN (mkConst name) xs


/-! ## Calls -/

/-- The names in the signatures of the methods `ids`, as a constant, and a proof. -/
def headTableLemma (ids : Expr) : M (Expr × Expr) := do
  if let some r := (← get).tables[ids]? then return r
  let w := (← read).world
  let e := mkApp2 (mkConst ``headTable) w ids
  let ty ← inferType e
  let some (_, all) := ids.listLit? | throwError "the methods of a function are not known"
  let rows ← all.mapM fun id => do
    let m ← kw (← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``World.methods) w, id])
    let (``Option.some, #[_, m]) := m.getAppFnArgs | throwError "missing method declaration"
    -- Evaluate the signature first, because every name comes from it.
    let sig ← kw (mkApp (mkConst ``MethodDef.sig) m)
    mkAppM ``Prod.mk #[id, (← (nf (mkConst ``Heads) (mkApp2 (mkConst ``headsOf) w sig)).run none).1]
  let value ← mkListLit (← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Heads]) rows
  let name := .num ((← read).base ++ `methods) ((← get).tables.size + 1)
  addDecl (.defnDecl { name, levelParams := [], type := ty, value, hints := .abbrev, safety := .safe })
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
  let chains ← normal (← mkAppM ``List.map #[mkApp2 (mkConst ``headChainAt) w fuel, ts])
  let few ← normal (← mkAppM ``List.map #[← mkAppOptM ``Prod.fst #[mkConst ``Nat, mkConst ``Heads],
    ← mkAppM ``List.filter #[mkApp (mkConst ``mayMatchRow) chains, table]])
  let ok ← normal (mkApp4 (mkConst ``mostSpecificAt) w few ts fuel)
  if let (``Result.gap, #[_, why]) := ok.getAppFnArgs then
    refuse s m!"Julia's choice of a method for a call depends on {← evalString why}, which is not supported"
  let (``Result.ok, #[_, some_]) := ok.getAppFnArgs | return none
  if some_.isAppOf ``Option.none then
    refuse s "it makes a call that no method fits, or several fit equally well. Julia throws a `MethodError` there, which is not supported"
  let (``Option.some, #[_, r]) := some_.getAppFnArgs | return none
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
  let frameTy := mkApp (mkConst ``Result) (mkConst ``Frame)
  let (fr, stuck) ← (nf frameTy (mkAppN (mkConst ``makeFrame) #[a[0]!, a[2]!, id, f, args, params])).run none
  if let (``Result.gap, #[_, why]) := fr.getAppFnArgs then refuseGap s why (some (a[2]!, f, args))
  if stuck.isSome || !fr.isAppOf ``Result.ok then throwError "no frame for the called method:{indentExpr fr}"
  let frame := fr.appArg!
  let frames := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Frame) frame a[3]!
  let next := mkAppN (mkConst ``State.mk) ((a.set! 3 frames).set! 6 (mkConst ``Control.running))
  let true_ := rflE (mkConst ``Bool) (mkConst ``true)
  let false_ := rflE (mkConst ``Bool) (mkConst ``false)
  let pf := mkAppN (mkConst ``step_call) (a[:6].toArray ++ #[f, args] ++ a[7:].toArray ++
    #[id, params, frame, true_, hd, false_, rflE frameTy fr])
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

/-- What the plain builtin `op` does with `args` in the state `s`. -/
def builtinE (s op args : Expr) : Expr :=
  mkAppN (mkConst ``builtin) #[s.getArg! 0, s.getArg! 2, s.getArg! 1, op, args, mkApp (mkConst ``Option.none [0]) (mkConst ``Bool), s.getArg! 9]

/-- The state after a plain builtin returned `r`, and the proof from `h : builtin ... = r`. -/
def builtinStep (s op args r h : Expr) : M (Expr × Expr) := do
  let a := s.getAppArgs
  let pre := a[:6].toArray ++ #[op, args] ++ a[7:].toArray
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
  let cfg := st[1]!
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
      (mkAppN (mkConst ``fp_result) #[heap, tag, cfg, op, width, inputs, raw])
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
    if (Kernel.isDefEq (← getEnv) (← getLCtx) r0 r) matches .ok true then return ← complete v (← mkEqRefl r)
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
  let (``withChoices, #[_, _, _, fused, _]) := st[1]!.getAppFnArgs | throwError "no choice for a `muladd`"
  let count := st[7]!
  -- `count + 1` in normal form.
  let next := match count.nat?, count.getAppFnArgs with
    | some k, _ => mkNatLit (k + 1)
    | none, (``HAdd.hAdd, #[_, _, _, _, x, k]) => match k.nat? with | some k => mkNatAdd x (mkNatLit (k + 1)) | none => mkNatAdd count (mkNatLit 1)
    | none, _ => mkNatAdd count (mkNatLit 1)
  let v := mkApp3 (mkConst ``Val.bits) tag width
    (mkAppN (mkConst (if n == 64 then ``muladd64 else ``muladd32)) #[st[1]!, mkApp fused count, a, b, c])
  let t := mkAppN (mkConst ``State.mk) ((st.set! 6 (mkApp (mkConst ``Control.returning) v)).set! 7 next)
  let some_ := mkApp2 (mkConst ``Option.some [0]) (← mkArrow (mkConst ``Nat) (← mkArrow (← mkListPair) (mkConst ``Bool)))
    (.lam `n (mkConst ``Nat) (.lam `site (← mkListPair) (mkApp fused (.bvar 1)) .default) .default)
  let hc ← mkEqRefl some_
  return some (t, mkAppN (mkConst (if n == 64 then ``step_muladd64 else ``step_muladd32))
    #[st[0]!, st[1]!, fused, st[2]!, st[3]!, st[4]!, st[5]!, count, st[8]!, st[9]!, tag, a, b, c, hc,
      rflE (mkConst ``Bool) (mkConst ``true)])
where mkListPair : MetaM Expr := return mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkConst ``Nat))

/-! ## Loops -/

/-- The field of `State` with the number of `muladd`s so far. -/
def countField : Nat := 7

def forgetCount (s : Expr) : Expr := mkAppN s.getAppFn (s.getAppArgs.set! countField (mkNatLit 0))

/-- `e` with each payload replaced by its position, and the payloads. The number of `muladd`s that a state counts is one too. -/
partial def shapeOf (e : Expr) : StateM (Array Expr) Expr := do
  let payload (p : Expr) : StateM (Array Expr) Expr := do
    let i := (← get).size
    modify (·.push p)
    return .lit (.natVal i)
  if e.isAppOfArity ``Val.bits 3 then return mkApp e.appFn! (← payload e.appArg!)
  if e.isAppOfArity ``State.mk 10 then
    return mkAppN e.getAppFn (← e.getAppArgs.mapIdxM fun i a => if i == countField then payload a else shapeOf a)
  if e.isApp && !e.getAppFn.isConstOf ``JType.dt && !e.getAppFn.isConstOf ``methodBody then
    return mkAppN e.getAppFn (← e.getAppArgs.mapM shapeOf)
  return e

partial def fillShape (e : Expr) (ps : Array Expr) : Expr :=
  if e.isAppOfArity ``Val.bits 3 then
    match e.appArg! with
    | .lit (.natVal i) => mkApp e.appFn! ps[i]!
    | _ => e
  else if e.isAppOfArity ``State.mk 10 then
    mkAppN e.getAppFn (e.getAppArgs.mapIdx fun i a => match i == countField, a with
      | true, .lit (.natVal k) => ps[k]!
      | true, a => a
      | false, a => fillShape a ps)
  else if e.isApp && !e.getAppFn.isConstOf ``JType.dt && !e.getAppFn.isConstOf ``methodBody then
    mkAppN e.getAppFn (e.getAppArgs.map (fillShape · ps))
  else e

/-- The position of the number of `muladd`s in the shape of a state. -/
def countPosition? (shape : Expr) : Option Nat := do
  guard (shape.isAppOfArity ``State.mk 10)
  let .lit (.natVal i) := shape.getArg! countField | none
  return i

/-- The Julia type of the payload at a position of a shape, or `Nat` for the number of `muladd`s. -/
def typeAt (shape : Expr) (i : Nat) : Option Expr :=
  if countPosition? shape == some i then some (mkConst ``Nat) else
  (shape.find? fun e => e.isAppOfArity ``Val.bits 3 && e.appArg! == .lit (.natVal i)).map (·.getAppArgs[0]!)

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

/-- `e`, which uses the variables `xs` of types `tys`, as a function of their tuple. -/
def overTuple (tys : List Expr) (xs : Array Expr) (e : Expr) : MetaM Expr := withLocalDeclD `x (prodTy tys) fun x => do
  mkLambdaFVars #[x] ((← mkLambdaFVars xs e).beta (projections tys x).toArray)

def topFrame? (s : Expr) : Option (Array Expr × Expr) :=
  match s.getAppArgs[3]!.getAppFnArgs with
  | (``List.cons, #[_, fr, rest]) => some (fr.getAppArgs, rest)
  | _ => none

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
def slotPayloads (s : Expr) : List ((Nat × Nat) × Expr) := Id.run do
  let some (fr, _) := topFrame? s | return []
  let mut out := []
  for (slot, v) in trieEntries fr[5]! do
    let ps := ((shapeOf v).run #[]).2
    for h : j in [0:ps.size] do out := ((slot, j), ps[j]) :: out
  return out.reverse

/-- Position (as `shapeOf` counts) of the first payload in the top frame's slots. -/
def firstSlotPosition (s : Expr) : Nat :=
  let a := s.getAppArgs
  match topFrame? s with
  | some (fr, _) => ((shapeOf a[2]!).run #[]).2.size + ((shapeOf (mkAppN (mkConst ``Frame.mk) (fr.extract 0 5))).run #[]).2.size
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

/-- `t` as a visit to one of the enclosing loop heads: the value of `T` it stands for, and
a proof that `t` is that head, up to extra SSA values. -/
def arrival? (loops : List Head) (T t : Expr) : M (Option (Expr × Expr)) := do
  let some site := site? t | return none
  let some place := place? t | return none
  let some (fr, rest) := topFrame? t | return none
  let rec go (loops : List Head) (T : Expr) : M (Option (Expr × Expr)) := do
    let h :: loops := loops | return none
    let #[X, T'] := T.getAppArgs | throwError "loop heads and their type disagree"
    if h.site == site then
      let some (ssa, le) := restrict? h.ssa fr[4]! | throwError "a loop needs an SSA value that a later pass does not have"
      let a := t.getAppArgs
      let frame := mkAppN (mkConst ``Frame.mk) (fr.set! 4 ssa)
      let t' := mkAppN (mkConst ``State.mk) (a.set! 3 (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Frame) frame rest))
      let (shape, ps) := (shapeOf t').run #[]
      unless shape == h.shape do
        let why := "the machine's state changes shape between two passes of a loop"
        if ((← get).peeled.filter (· == place)).size < 4 then startAgain why fun s => { s with peeled := s.peeled.push place }
        throwError why
      let fixed := (Array.range ps.size).filter fun i => !h.vary.any (·.contains i)
      let moved := fixed.filter fun i => ps[i]! != h.payloads[i]!
      let vary := h.vary.flatMap (groups ps) ++ (groups ps moved).flatMap (groups h.payloads)
      if vary.size != h.vary.size then
        modify fun s => { s with widen := some (place, vary) }
        throwError "loop variable missed"
      let args ← (h.vary.toList.zip h.isBool.toList).mapM fun (g, isBool) => do
        let p := ps[g[0]!]!
        if !isBool then return p
        let some b := loadedBool? p | throwError "a Boolean loop variable is not a condition"
        return b
      let tys ← args.mapM fun a => inferType a
      let le := mkAppN (mkConst ``stateLe) #[a[0]!, a[1]!, a[2]!, frame, fr[4]!, rest, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, le]
      return some (mkApp3 (mkConst ``Sum.inl [0,0]) X T' (tupleE (tys.zip args)), le)
    match ← go loops T' with
    | some (v, le) => return some (mkApp3 (mkConst ``Sum.inr [0,0]) X T' v, le)
    | none => return none
  go loops T

/-- `a`, a call `Control.call f args`, with its payloads abstracted. -/
def callKey (call : Expr) : Expr := ((shapeOf call).run #[]).1

/-- The addresses that the translator lists next to `world` as `constantTables`. -/
def constantTables (world : Expr) : MetaM (List Nat) := do
  let some info := (← getEnv).find? (world.constName.getPrefix ++ `constantTables) | return []
  let some (_, addresses) := (info.value?.getD world).listLit? | return []
  return addresses.filterMap fun a => a.nat? <|> a.rawNatLit?

/-- The object at the address `a` of a heap in normal form. -/
def objectAt? (heap : Expr) (a : Nat) : Option Expr := do
  let (``Array.mk, #[_, objects]) := heap.getAppFnArgs | none
  let rec go (objects : Expr) : Nat → Option Expr
    | 0 => match objects.getAppFnArgs with | (``List.cons, #[_, o, _]) => some o | _ => none
    | a + 1 => match objects.getAppFnArgs with | (``List.cons, #[_, _, rest]) => go rest a | _ => none
  go objects a

/-- Does the step from `s` to `t` change a table that is a constant of Julia's own code? -/
def changesTable (s t : Expr) : M Bool := do
  let (old, new) := (s.getAppArgs[2]!, t.getAppArgs[2]!)
  if old == new then return false
  return (← read).tables.any fun a => (objectAt? old a).isNone || objectAt? old a != objectAt? new a

/-- Does `v` hold an object that existed before the call and is not empty? Its contents are
Julia's global state, which other calls can change. -/
def readsGlobalState (s v : Expr) : M Bool := do
  let { globals, tables, .. } ← read
  let objects ← subterms v (·.isAppOfArity ``Val.obj 1) (sealed := (·.isAppOfArity ``Val.bits 3))
  let addresses := objects.filterMap fun e => e.appArg!.nat? <|> e.appArg!.rawNatLit?
  addresses.filter (fun a => a < globals && !tables.contains a) |>.anyM fun a => do
    let object ← mkAppM ``GetElem?.getElem? #[s.getAppArgs[2]!, mkNatLit a]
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

/-- Calls carry their number in `St.called` as metadata on what happens after them. -/
def tagCall (k : Nat) (next : Expr) : Expr := .mdata (.insert {} `julia_call k) next
def callTag? : Expr → Option Nat
  | .mdata d _ => d.get? `julia_call
  | _ => none

/-- The state `s` without the frames that wait, the exceptions that are being handled and, if `anyHeap`, the heap. -/
def forgetCaller (s : Expr) (anyHeap : Bool) : Expr :=
  let a := (s.getAppArgs.set! 3 (mkConst `frames)).set! 4 (mkConst `exceptions)
  mkAppN s.getAppFn (if anyHeap then a.set! 2 (mkConst `heap) else a)

def isBoolAt (shape : Expr) (i : Nat) : M Bool := do
  let some tag := typeAt shape i | return false
  isBoolType tag

/-- The Lean type of the payload at a position of a shape. -/
def payloadType (shape : Expr) (i : Nat) (isBool : Bool) : Expr :=
  if isBool then mkConst ``Bool else if countPosition? shape == some i then mkConst ``Nat else
    let width := (shape.find? fun e => e.isAppOfArity ``Val.bits 3 && e.appArg! == .lit (.natVal i)).map (·.getAppArgs[1]!)
    mkApp (mkConst ``BitVec) (width.getD (mkNatLit 0))

/-- The payloads at the positions `vary`, with Booleans loaded. -/
def loadAll (vary : Array Nat) (isBool : Array Bool) (ps : Array Expr) : MetaM (Array Expr) :=
  (vary.zip isBool).mapM fun (i, isBool) => do
    if !isBool then return ps[i]!
    let some b := loadedBool? ps[i]! | throwError "a Boolean is not a condition"
    return b

/-- `ps` with `xs` at the positions `vary`. -/
def storeAll (vary : Array Nat) (isBool : Array Bool) (ps xs : Array Expr) : Array Expr :=
  (vary.zip (isBool.zip xs)).foldl (init := ps) fun ps (i, isBool, x) => ps.set! i (if isBool then storedBool x else x)

def named (base : String) (tys : List Expr) : Array (Name × Expr) :=
  tys.toArray.mapIdx fun i ty => (Name.mkSimple s!"{base}{i+1}", ty)

/-- The `n` components of a tuple. -/
def untupled (n : Nat) (e : Expr) : Array Expr :=
  if n = 0 then #[] else go n e
where go : Nat → Expr → Array Expr
  | n+2, e => #[e.getArg! 2] ++ go (n+1) (e.getArg! 3)
  | _, e => #[e]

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

def Ret.tys (r : Ret) : List Expr := (r.vary.zip r.isBool).toList.map fun (i, isBool) => payloadType r.shape i isBool
def Ret.state (r : Ret) (ts : Array Expr) : Expr := fillShape r.shape (storeAll r.vary r.isBool r.payloads ts)

/-- The position of the number that the call returns, if it is one. -/
def Ret.returned? (r : Ret) : Option Nat := match (r.shape.getArg! 6).appArg!.getAppFnArgs with
  | (``Val.bits, #[_, _, .lit (.natVal i)]) => some i
  | _ => none

/-- For the ways `rets` in which a call can be over: their type `T`, the states `T → State`, and a proof that none has finished. -/
def overStates : List Ret → MetaM (Expr × Expr × Expr)
  | [] => return (mkConst ``Empty, mkConst ``noHeads, mkConst ``noHeads_open)
  | r :: rets => do
    let (T, heads, isOpen) ← overStates rets
    let X := prodTy r.tys
    let (S, h) ← withLocalDeclD `t X fun t => do
      let s := r.state (projections r.tys t).toArray
      let control := s.getArg! 6
      let h := mkApp3 (mkConst (if r.isError then ``unfinished_unwinding else ``unfinished_returning)) s control.appArg! (rflE (mkConst ``Control) control)
      return (← mkLambdaFVars #[t] s, ← mkLambdaFVars #[t] h)
    return (sumE X T, mkAppN (mkConst ``Sum.elim [0,0,1]) #[X, T, stateTy, S, heads], mkAppN (mkConst ``elim_open) #[X, T, S, heads, h, isOpen])

/-- The variables of a description. -/
structure Variables where
  /-- The bound for runs that never end, and the proof that it is not above that of the description. -/
  q : Expr
  less : Expr
  heap : Expr
  tys : List Expr
  xs : Array Expr
  /-- What waits for the call. -/
  frames : Expr
  exceptions : Expr

def boundTy : Expr := mkApp (mkConst ``Option [0]) (mkConst ``Nat)
def framesTy : Expr := mkApp (mkConst ``List [0]) (mkConst ``Frame)
def valsTy : Expr := mkApp (mkConst ``List [0]) (mkConst ``Val)

theorem no_less (q : Option Nat) : ∀ n, q = some n → ∃ m, q = some m ∧ n ≤ m := fun n h => ⟨n, h, Nat.le_refl n⟩

/-- Declare the variables of a description that `m` needs, for arguments of types `tys`. -/
def withCall [Inhabited α] (m : Goal) (call : Expr) (tys : List Expr) (k : Variables → M α) : M α := do
  withLCtx m.root (← getLocalInstances) <| withVariable call `q boundTy fun q => do
    let less := (← inferType (mkConst ``no_less)).bindingBody!
    -- `no_less` for two different bounds.
    let less := less.replace fun e => match e.eq? with
      | some (ty, .bvar i, n) => if i == 1 then some (mkApp3 (mkConst ``Eq [1]) ty q n) else some (mkApp3 (mkConst ``Eq [1]) ty m.q n)
      | _ => none
    withVariable call `less less fun less => withVariable call `heap (mkConst ``Heap) fun heap =>
      withVariables call (named "x" tys) fun xs => withVariable call `frames framesTy fun frames =>
        withVariable call `exceptions valsTy fun exceptions => k { q, less, heap, tys, xs, frames, exceptions }

namespace Variables

def X (v : Variables) : Expr := prodTy v.tys

/-- `e` as a function of the arguments, the frames and the exceptions. -/
def overCallers (v : Variables) (e : Expr) : MetaM Expr := do overTuple v.tys v.xs (← mkLambdaFVars #[v.frames, v.exceptions] e)
def over (v : Variables) (e : Expr) : MetaM Expr := do mkLambdaFVars #[v.heap] (← v.overCallers e)

def forCallersFun (v : Variables) (k : Expr → Expr → Expr → M Expr) : M Expr :=
  withLocalDeclD `x v.X fun x => withLocalDeclD `frames framesTy fun fs => withLocalDeclD `exceptions valsTy fun es => k x fs es
def forCallers (v : Variables) (k : Expr → Expr → Expr → M Expr) : M Expr :=
  v.forCallersFun fun x fs es => do mkForallFVars #[x, fs, es] (← k x fs es)

end Variables

/-- `Does q ...` for this call with the heap, the arguments, the frames and the exceptions in `around`: it does `r`. -/
def Callee.does (c : Callee) (q : Expr) (around : Array Expr) (r : Expr) : Expr :=
  mkAppN (mkConst ``Does) #[c.T, q, c.R.beta around, c.S.beta around, r]

/-- What `c` says about runs up to `q` also holds up to `q'`, by `less`. -/
def Callee.weaken (c : Callee) (q q' less : Expr) : MetaM Callee := do
  let prove ← lambdaBoundedTelescope c.prove 5 fun ps proof => do
    let around := ps.extract 1 5
    let r := c.run.beta #[ps[2]!]
    mkLambdaFVars ps (mkAppN (mkConst ``Does.weaken) #[c.T, q, c.R.beta around, c.S.beta around, r, q', less, proof])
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
          let (r, stuck) ← (nf ty e).run none
          let (``Result.ok, #[_, act]) := r.getAppFnArgs | return none
          unless stuck.isNone && act.isAppOf ``BuiltinAction.value do return none
          let h ← lemma_ (eqE ty e r) (rflE ty r)
          return some (← mkLambdaFVars #[heap, cfg] r, ← mkLambdaFVars #[heap, cfg] h)
      modify fun s => { s with globalReads := s.globalReads.insert key r }
      pure r
  let some (r, h) := found | return none
  let around := #[s.getArg! 2, s.getArg! 1]
  return some (← builtinStep s op args (r.beta around) (h.beta around))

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
        let (r, stuck) ← (nf ty (builtinE s f.appArg! args)).run none
        if stuck.isSome then throwError "it depends on a number"
        return ← builtinStep s f.appArg! args r (rflE ty r)
    let (t, stuck) ← nfState (runE 1 s)
    if stuck.isSome then throwError "it depends on a number"
    return (t, rflE stateTy t)
  let (t, pf) ← step
  if (t.getArg! 6).isAppOf ``Control.finished || (anyHeap && t.getArg! 2 != s.getArg! 2) then return none
  modify fun s => { s with explored := s.explored + 1 }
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
    let vary := (Array.range ps.size).filter fun i => ps[i]!.hasFVar || countPosition? shape == some i
    let isBool ← vary.mapM fun i => return (← isBoolAt shape i) && (loadedBool? ps[i]!).isSome
    let key := fillShape shape (vary.foldl (init := ps) fun ps i => ps.set! i (mkApp (mkConst `number) (toExpr isBool[0]?)))
    let use (t h : Expr) : MetaM (Option (Expr × Expr)) := do
      let around := (← loadAll vary isBool ps) ++ #[rest, a[4]!, a[2]!]
      return some (t.beta around, h.beta around)
    match (← get).general[key]? with
    | some none => continue
    | some (some (t, h)) => return ← use t h
    | none => pure ()
    let tys := (vary.zip isBool).toList.map fun (i, isBool) => payloadType shape i isBool
    let found ← try
        withLocalDeclsDND (named "x" tys) fun xs => withLocalDeclD `frames framesTy fun frames =>
          withLocalDeclD `exceptions valsTy fun exceptions => withLocalDeclD `heap (mkConst ``Heap) fun heap => do
            let filled := fillShape shape (storeAll vary isBool ps xs)
            let filled := filled.replace fun e => if e.isConstOf `frames then some frames else if e.isConstOf `exceptions then some exceptions else
              if e.isConstOf `heap then some heap else none
            let some (t, h) ← generalStep filled anyHeap | pure none
            let around := xs ++ #[frames, exceptions, heap]
            let (t, h) := (← mkLambdaFVars around t, ← mkLambdaFVars around h)
            pure (if t.hasAnyFVar (!config.containsFVar ·) || h.hasAnyFVar (!config.containsFVar ·) then none else some (t, h))
      catch e => if e.isRuntime then throw e else pure none
    modify fun s => { s with general := s.general.insert key found, onHeap := if anyHeap && found.isNone then s.onHeap.insert statement else s.onHeap }
    if let some (t, h) := found then return ← use t h
  return none

mutual

/-- Explore from a normal-form state. `path` has the number of undecided branches so far and,
for each place visited, how many there were at the last visit: a loop whose passes decide
every branch is simply run. -/
partial def explore (m : Goal) (known : Known) (path : Path) (s : Expr) : M Res := do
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
    | _ => return m.done s o
  | (``Control.call, #[f, args]) =>
    if !f.isAppOf ``Val.builtin then
      let depth := depth s
      let calls := path.calls.dropWhile (·.depth ≥ depth)
      let key := callKey control
      if args.hasFVar then
        if calls.any (·.key == key) && !(← get).recursive.contains key then
          startAgain "recursion" fun s => { s with recursive := s.recursive.push key }
        if (← get).recursive.contains key || (← get).described.contains key then
          if let some r ← byTheorem? m known path s key then return r
      let id ← modifyGet fun s => (s.ids, { s with ids := s.ids + 1 })
      let path := { path with calls := { depth, key, id, repetitions := path.repetitions } :: calls }
      if let some (t, h) ← after? s then return ← advance m known path s t h
      if let some (t, h) ← byPlace? s then return ← placed known path t h
      let (t, pf) ← callStep s
      trace[julia.run] "{(← get).explored} steps, {path.splits} splits, depth {depth}: {← currentMethod? t}"
      return ← segment m known path s t pf
    if let some (t, h) ← after? s then return ← advance m known path s t h
    let op := f.appArg!
    if op.isConstOf ``Builtin.muladd_float then
      let some (t, pf) ← muladdStep? s args | refuse s "it calls `muladd` on numbers other than Float64 and Float32"
      return ← segment m known path s t pf
    if fastFloatOps.contains op.constName! then
      refuse s m!"{op.constName!.getString!}: @fastmath allows any rewriting that is right for real numbers, so no finite list of answers exists; write the formula without @fastmath"
    if let some (t, pf) ← floatStep? s op args then return ← segment m known path s t pf
    if let some (t, h) ← byPlace? s then return ← placed known path t h
    if !special.contains op.constName! then
      let ty := mkApp (mkConst ``Result) (mkConst ``BuiltinAction)
      let e := builtinE s op args
      let before := known.length
      let next (known : Known) (path : Path) (r h : Expr) : M Res := do
        let (t, pf) ← builtinStep s op args r h
        segment m known path s t pf (split := known.length != before)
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
    resolve m s stateTy (runE 1 s) known path fun known path t pf => segment m known path s t pf (split := known.length != before)
  /-- `path` came back from the calls for which at least `depth` frames waited. -/
  comeBack (path : Path) (depth : Nat) : M Path := do
    let mut path := path
    for c in path.calls.takeWhile (·.depth ≥ depth) do
      let n := (← get).returns.getD c.id 0 + 1
      modify fun s => { s with returns := s.returns.insert c.id n }
      -- If the paths split in a call inside this one, that one is to blame.
      if n > 1 && path.repetitions == c.repetitions then
        path := { path with repetitions := path.repetitions + 1 }
        unless (← get).inlined.contains c.key do modify fun s => { s with repeated := s.repeated.push c.key }
    if (← get).repeated.size ≥ mostRepetitions then
      startAgain "too many paths" fun s => { s with
        repeated := #[], described := s.repeated.foldl (init := s.described) fun ks k => if ks.contains k then ks else ks.push k }
    return { path with calls := path.calls.dropWhile (·.depth ≥ depth) }
  /-- The state after `s`, if an earlier run found it. -/
  after? (s : Expr) : M (Option (Expr × Expr)) := do
    let some (t, h) := (← get).next[s]? | return none
    return if ← inScope h then some (t, h) else none

/-- Go on at `t`, the state after `s`, by `pf`. `split` says that this is one of several paths from `s`. -/
partial def segment (m : Goal) (known : Known) (path : Path) (s t pf : Expr) (split := false) : M Res := do
  if (← get).explored ≥ (← read).maxSteps then
    if let some (_, e) := (← get).unrolled.back? then throw e
    refuse s m!"it takes more than {(← read).maxSteps} interpreter steps"
  if let some r ← checkStep known s t then return r
  let claim := eqE stateTy (runE 1 s) t
  let h ← match ← (match (← get).steps[claim]? with | some h => return if ← inScope h then some h else none | none => return none : M (Option Expr)) with
    | some h => pure h
    | none => do
      -- Only new steps count: a run that starts again finds the first ones done.
      modify fun s => { s with explored := s.explored + 1 }
      let h ← lemma_ claim pf
      modify fun s => { s with steps := s.steps.insert claim h }
      pure h
  unless split do modify fun st => { st with next := st.next.insert s (t, h) }
  advance m known path s t h

/-- Go on at `t`, the state after `s`, by `h`. -/
partial def advance (m : Goal) (known : Known) (path : Path) (s t h : Expr) : M Res := do
  if let some o := m.over then
    if t.getAppArgs[3]! == o.frames then return ← leave m o s t h
  let some p := place? t | return m.seg 1 s t h (← continue_ m known path s t)
  let some site := site? t | throwError "no place"
  if let some (v, le) ← arrival? m.loops m.T t then
    return { out := mkApp2 (mkConst ``Option.some [0]) (sumE m.T outcomeTy) (mkApp3 (mkConst ``Sum.inl [0,0]) m.T outcomeTy v)
             proof := mkAppN (mkConst ``Does.arrive) #[m.T, m.q, m.heads, s, t, v, h, le] }
  let peeled := (← get).peeled
  if (← get).heads.contains p && (peeled.filter (· == p)).size ≤ (path.visits.filter (·.1 == site)).length then
    let revision := (← get).revision
    let r ← try loopFrom m known path t p site catch e =>
      -- A loop with a counter that is known may still end if it is run pass by pass.
      if (← get).revision != revision || (← get).news.isSome || !(path.visits.lookup site).any (fun (_, before) => countsUp before t) then throw e
      startAgain "loop" fun s => { s with heads := s.heads.erase p, unrolled := s.unrolled.push (p, e) }
    return m.seg 1 s t h r
  -- A loop is described as one if a pass of it had an undecided branch, or changed nothing.
  if jumpedBack s t && !(← get).heads.contains p && !(← get).unrolled.any (·.1 == p) && (path.visits.lookup site).any (fun (splits, before) => splits < path.splits || forgetCount before == forgetCount t) then
    startAgain "loop" fun s => { s with heads := s.heads.push p }
  m.seg 1 s t h <$> explore m known { path with visits := (site, path.splits, t) :: path.visits } t

/-- Explore from `t`, the state after `s`. If `t` returns a computed number, put it in readable
form, and explore the rest of the run for every number in its place, so that later steps never
evaluate the computation again. -/
partial def continue_ (m : Goal) (known : Known) (path : Path) (s t : Expr) : M Res := do
  let control := t.getAppArgs[6]!
  let (``Control.returning, #[v]) := control.getAppFnArgs | explore m known path t
  let (``Val.bits, #[type, _, b]) := v.getAppFnArgs | explore m known path t
  if closed b || b.isFVar then return ← explore m known path t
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
    withVariable (.app (mkConst `number) b') `v ty fun x => do withVariable (mkConst `named) standsFor (← mkEq x b') fun hx => do
      let r ← explore m known path (returning x)
      let put (e : Expr) : Expr := e.replaceFVar x b'
      modify fun s => { s with found := s.found.map fun i => { i with init := i.init.map (·.map put) } }
      return { r with out := put r.out, proof := mkApp2 (← mkLambdaFVars #[x, hx] r.proof) b' (← mkEqRefl b') }
  if b == b' then return r
  let F ← withLocalDeclD `b ty fun x => mkLambdaFVars #[x] (returning x)
  let h := mkAppN (mkConst ``congrArg [1,1]) #[ty, stateTy, b, b', F, hb]
  return m.at_ t t' h r
where
  readable? (type b : Expr) : M (Expr × Expr) := do
    if let some r ← loaded? b then return r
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

/-- `t` is at a loop head. Prove what one pass does for all values of the loop's variables. -/
partial def loopFrom (m : Goal) (known : Known) (path : Path) (t : Expr) (place : Nat × Expr × Expr) (site : Expr) : M Res := do
  let (shape, ps) := (shapeOf t).run #[]
  let some (fr, _) := topFrame? t | throwError "no frame"
  let rec attempt (vary : Array (Array Nat)) : M Res := do
    let isBool ← vary.mapM fun g => do
      let some tag := typeAt shape g[0]! | return false
      isBoolType tag
    let load (k : Nat) (p : Expr) : M Expr := do
      if !isBool[k]! then return p
      let some b := loadedBool? p | throwError "a Boolean loop variable is not a condition"
      return b
    let tys ← vary.toList.zipIdx.mapM fun (g, k) => do inferType (← load k ps[g[0]!]!)
    let X := prodTy tys
    let decls := tys.toArray.mapIdx fun i ty => (Name.mkSimple s!"x{i+1}", ty)
    let r ← withVariables (mkApp2 (mkConst `loop) site (toExpr vary)) decls fun xs => do
      let fill (vals : List Expr) := fillShape shape <| (vary.toList.zip (isBool.toList.zip vals)).foldl (init := ps) fun ps (g, isBool, v) =>
        g.foldl (·.set! · (if isBool then storedBool v else v)) ps
      let S ← withLocalDeclD `x X fun x => do mkLambdaFVars #[x] (fill (projections tys x))
      let T' := sumE X m.T
      let heads' := mkAppN (mkConst ``Sum.elim [0,0,1]) #[X, m.T, stateTy, S, m.heads]
      let hr ← withLocalDeclD `x X fun x => mkLambdaFVars #[x]
        (mkApp2 (mkConst ``unfinished_running) (S.beta #[x]) (rflE (mkConst ``Control) (mkConst ``Control.running)))
      let isOpen := mkAppN (mkConst ``elim_open) #[X, m.T, S, m.heads, hr, m.isOpen]
      let m' : Goal := { m with T := T', heads := heads', isOpen
                                loops := { shape, payloads := ps, vary, isBool, xs, X, site, place, ssa := fr[4]! } :: m.loops }
      modify fun s => { s with widen := none }
      let r ← try some <$> explore m' known { path with visits := (site, path.splits, t) :: path.visits } (fill xs.toList) catch e => do
        match (← get).widen with
        | some (p, _) => if p == place then pure none else throw e
        | none => throw e
      let some r := r | return none
      let x₀ ← vary.toList.zipIdx.mapM fun (g, k) => load k ps[g[0]!]!
      if r.dead then return some { r with proof := (← mkLambdaFVars xs r.proof).beta x₀.toArray }
      let body ← overTuple tys xs r.out
      let hb ← overTuple tys xs r.proof
      let slot₀ := firstSlotPosition t
      let slots := (slotPayloads t).toArray
      let count := countPosition? shape
      let names ← vary.mapM fun g => do
        if count == some g[0]! then return some `muladds
        let mine := g.filterMap fun i => if slot₀ ≤ i && i < slot₀ + slots.size then some slots[i - slot₀]!.1 else none
        let named ← mine.filterMapM fun (i, j) => do
          return (← slotName? t i).map fun n => if j == 0 then n else n.appendAfter s!"_{j+1}"
        return named[0]?
      let old := ((path.visits.lookup site).map fun (_, s) => slotPayloads s).getD []
      let init := vary.map fun g => g.findSome? fun i =>
        if count == some i then (path.visits.lookup site).map (·.2.getArg! countField) else if slot₀ ≤ i && i < slot₀ + slots.size then old.lookup slots[i - slot₀]!.1 else none
      let types := vary.map fun g => (typeAt shape g[0]!).getD (mkConst ``JType.bottom)
      let number := (← get).found.size
      modify fun s => { s with found := s.found.push { types, names, init } }
      let hbTy ← withLocalDeclD `x X fun x => do
        mkForallFVars #[x] (mkAppN (mkConst ``Does) #[T', m.q, heads', S.beta #[x], body.beta #[x]])
      let hb ← lemma_ hbTy hb
      let x₀ := tupleE (tys.zip x₀)
      return some { out := mkAppN (mkConst ``loop) #[X, m.T, tagLoop number body, x₀]
                    proof := mkAppN (mkConst ``Does.loop) #[X, m.T, m.q, m.heads, m.isOpen, S, body, hr, hb, x₀] }
    if let some r := r then return r
    let some (_, finer) := (← get).widen | throwError "no loop variables"
    attempt finer
  attempt #[]

/-- The call that `m` describes is over at `t`, one step after `s`. -/
partial def leave (m : Goal) (o : Over) (s t h : Expr) : M Res := do
  let (shape, ps) := (shapeOf t).run #[]
  let stop (n : News) : M Res := do
    modify fun s => { s with news := some (o.id, n) }
    throwError "news about a call"
  let ret (vary : Array Nat) : M Ret := do
    return { shape, payloads := ps, vary, isBool := ← vary.mapM (isBoolAt shape), isError := t.getAppArgs[6]!.isAppOf ``Control.unwinding }
  let some i := o.rets.findIdx? (·.shape == shape) | do
    -- A payload that is not a function of the arguments gets a variable.
    stop (.ret none (← ret ((Array.range ps.size).filter fun j => ps[j]!.hasAnyFVar (!m.root.contains ·))))
  let r := o.rets[i]!
  let moved := (Array.range ps.size).filter fun j => !r.vary.contains j && ps[j]! != r.payloads[j]!
  unless moved.isEmpty do return ← stop (.ret (some i) (← ret ((r.vary ++ moved).qsort (· < ·))))
  let x := tupleE (r.tys.zip (← loadAll r.vary r.isBool ps).toList)
  -- Past the enclosing loops, then past the other ways to be over.
  let rec inject (n : Nat) (T : Expr) : Expr :=
    let (X, T') := (T.getArg! 0, T.getArg! 1)
    match n with
    | 0 => mkApp3 (mkConst ``Sum.inl [0,0]) X T' x
    | n+1 => mkApp3 (mkConst ``Sum.inr [0,0]) X T' (inject n T')
  let v := inject (m.loops.length + i) m.T
  return { out := mkApp2 (mkConst ``Option.some [0]) (sumE m.T outcomeTy) (mkApp3 (mkConst ``Sum.inl [0,0]) m.T outcomeTy v)
           proof := mkAppN (mkConst ``Does.arrive) #[m.T, m.q, m.heads, s, t, v, h, mkApp (mkConst ``StateLe.refl) t] }

/-- Run the call that `s` makes by a theorem about it. -/
partial def byTheorem? (m : Goal) (known : Known) (path : Path) (s key : Expr) : M (Option Res) := do
  for c in m.active do
    if let some xs ← fits? c s then
      if c.rets.isEmpty && !c.neverOver then
        modify fun s => { s with news := some (c.id, .unknown) }
        throwError "it always calls itself"
      return some (← resume m known path s c xs)
  if m.active.any fun c => callKey c.shape.getAppArgs[6]! == key then
    refuse s "it calls itself with more objects on the heap each time, which is not supported yet"
  let lctx ← getLCtx
  for c in (← get).callees do
    unless c.prove.hasAnyFVar (!lctx.contains ·) do
      if let some xs ← fits? c s then return some (← resume m known path s c xs)
  let revision := (← get).revision
  let mut reason := none
  for anyHeap in [true, false] do
    match ← (try .ok <$> describe m s anyHeap catch e => pure (.error e) : M (Except Exception Callee)) with
    | .ok c =>
      modify fun s => { s with callees := s.callees.push c }
      let some xs ← fits? c s | throwError "a call does not fit its own description"
      return some (← resume m known path s c xs)
    | .error e =>
      if (← get).revision != revision || (← get).news.isSome then throw e
      reason := some e
  if (← get).recursive.contains key then if let some e := reason then throw e
  modify fun s => { s with described := s.described.erase key, inlined := s.inlined.push key }
  return none

/-- The arguments of the call that `s` makes, if `c` is about such calls. -/
partial def fits? (c : Callee) (s : Expr) : M (Option (Array Expr)) := do
  let (shape, ps) := (shapeOf (forgetCaller s c.anyHeap)).run #[]
  unless shape == c.shape && c.heap.all (· == s.getAppArgs[2]!) do return none
  let moved := (Array.range ps.size).filter fun j => !c.vary.contains j && ps[j]! != c.payloads[j]!
  if moved.isEmpty then return some (← loadAll c.vary c.isBool ps)
  -- A description that is not finished can become more general.
  if c.heap.isNone then return none
  modify fun s => { s with news := some (c.id, .arguments ((c.vary ++ moved).qsort (· < ·))) }
  throwError "news about a call"

/-- Go on after the call that `s` makes, by `c` with the arguments `xs`. -/
partial def resume (m : Goal) (known : Known) (path : Path) (s : Expr) (c : Callee) (xs : Array Expr) : M Res := do
  let a := s.getAppArgs
  let around := #[a[2]!, tupleE (c.tys.zip xs.toList), a[3]!, a[4]!]
  let R := c.R.beta around
  let r ← reduceTuples (c.run.beta #[around[1]!])
  let proof := c.prove.beta (#[m.q] ++ around)
  let stateAfter (i : Nat) (ts : Array Expr) : M Expr := do
    let (t, stuck) ← nfState (c.states[i]!.beta (#[a[2]!] ++ xs ++ #[a[3]!, a[4]!] ++ ts))
    if stuck.isSome then throwError "the state after a call depends on a payload"
    return t
  if let some (i, t) := onlyEnd? r then
    let next ← explore m known path (← stateAfter i (untupled c.rets[i]!.vary.size t))
    if next.dead then return next
    return { next with proof := mkAppN (mkConst ``Does.resume) #[c.T, m.T, m.q, m.heads, R, s, r.appArg!.appArg!, next.out, m.isOpen, proof, next.proof] }
  let path := if c.rets.size > 1 then { path with splits := path.splits + 1 } else path
  let dead ← IO.mkRef (none : Option Res)
  let rec ways (i : Nat) (T R : Expr) : M (Expr × Expr) := do
    if h : i < c.rets.size then
      let tys := c.rets[i].tys
      let (k, hk) ← withVariables (mkApp2 (mkConst `result) s (mkNatLit i)) (named "r" tys) fun ts => do
        let next ← explore m known path (← stateAfter i ts)
        if next.dead then
          if ts.any fun t => next.proof.containsFVar t.fvarId! then throwError "a result that the call cannot have"
          dead.set next
        return (← overTuple tys ts next.out, ← overTuple tys ts next.proof)
      let (X, T') := (T.getArg! 0, T.getArg! 1)
      let (S, R') := (R.getArg! 3, R.getArg! 4)
      let (k', hk') ← ways (i + 1) T' R'
      return (mkAppN (mkConst ``Sum.elim [0,0,1]) #[X, T', m.outTy, k, k'],
        mkAppN (mkConst ``elim_does) #[X, T', m.T, m.q, m.heads, S, R', k, k', hk, hk'])
    let k := mkApp (mkConst ``Empty.elim [1]) m.outTy
    return (k, mkApp4 (mkConst ``noHeads_does) m.T m.q m.heads k)
  let (k, hk) ← ways 0 c.T R
  if let some r ← dead.get then return r
  return { out := mkAppN (mkConst ``after) #[c.T, m.T, r, tagCall c.info k]
           proof := mkAppN (mkConst ``Does.call) #[c.T, m.T, m.q, m.heads, R, s, r, k, m.isOpen, proof, hk] }

/-- Prove what the call that `s` makes does, for all arguments and callers, and for every heap if `anyHeap`. -/
partial def describe (m : Goal) (s : Expr) (anyHeap : Bool) : M Callee := do
  let (shape, ps) := (shapeOf (forgetCaller s anyHeap)).run #[]
  let id ← modifyGet fun s => (s.ids, { s with ids := s.ids + 1 })
  let rec attempt (vary : Array Nat) : M Callee := do
    let isBool ← vary.mapM (isBoolAt shape)
    let tys := (vary.zip isBool).toList.map fun (i, isBool) => payloadType shape i isBool
    let r ← withCall m shape tys fun v => do
      let a := (fillShape shape (storeAll vary isBool ps v.xs)).getAppArgs
      let start := mkAppN s.getAppFn (((if anyHeap then a.set! 2 v.heap else a).set! 3 v.frames).set! 4 v.exceptions)
      let c : Callee := { (default : Callee) with
        id, shape, payloads := ps, vary, isBool, tys, anyHeap, heap := some start.getAppArgs[2]!, S := ← v.over start }
      withTheReader Cfg (fun cfg => { cfg with unknownParts := cfg.unknownParts || anyHeap }) do
        let (t, first) ← callStep start
        ends m v c start t first #[] false
    match r with
    | .ok c => return c
    | .error vary => attempt vary
  attempt ((Array.range ps.size).filter fun i => ps[i]!.hasFVar)

/-- `describe` for the variables `v`, when the call that `start` makes can be over in the ways `rets`, or in none if `neverOver`.
`t` is the state after the first step. The result is a description, or the positions of the arguments that have to vary. -/
partial def ends (m : Goal) (v : Variables) (c : Callee) (start t first : Expr) (rets : Array Ret) (neverOver : Bool) :
    M (Except (Array Nat) Callee) := do
  let (T, heads, isOpen) ← overStates rets.toList
  let states ← rets.mapM fun r => withLocalDeclsDND (named "t" r.tys) fun ts =>
    mkLambdaFVars (#[v.heap] ++ v.xs ++ #[v.frames, v.exceptions] ++ ts) (r.state ts)
  let c := { c with rets, neverOver, T, R := ← v.over heads, states }
  let r? ← withVariable c.shape `self (← mkArrow v.X (mkApp (mkConst ``Option [0]) (sumE T outcomeTy))) fun self => do
    withVariable c.shape `ih (← v.forCallers fun x fs es => return c.does v.q #[v.heap, x, fs, es] (mkApp self x)) fun ih => do
      let info ← modifyGet fun s => (s.called.size, { s with called := s.called.push default })
      let prove ← withLocalDeclD `q boundTy fun q => v.forCallersFun fun x fs es => mkLambdaFVars #[q, v.heap, x, fs, es] (mkApp3 ih x fs es)
      let c := { c with run := self, info, prove }
      let inner : Goal := {
        q := v.q, T, heads, isOpen, over := some { id := c.id, frames := v.frames, rets }
        active := c :: (← m.active.mapM (·.weaken m.q v.q v.less)), root := ← getLCtx }
      let r ← try explore inner [] {} t catch e =>
        match (← get).news with
        | some (id, _) => if id == c.id then return none else throw e
        | none => throw e
      if r.dead then throwError "nothing can call it"
      let out ← overTuple c.tys v.xs r.out
      let prove (run proof : Expr) : M Callee := do
        let prove ← v.forCallersFun fun x fs es => do
          let l ← lemma_ (c.does m.q #[v.heap, x, fs, es] (run.beta #[x])) (proof.beta #[x, fs, es])
          mkLambdaFVars #[m.q, v.heap, x, fs, es] l
        let summary ← callInfo t v.xs c
        modify fun s => { s with called := s.called.set! info summary }
        return { c with heap := none, run, prove }
      if !r.out.containsFVar self.fvarId! then
        let proof := r.proof.replaceFVars #[v.q, v.less] #[m.q, mkApp (mkConst ``no_less) m.q]
        return some (← prove out (← v.overCallers (mkAppN (mkConst ``Does.seg) #[T, m.q, heads, start, t, r.out, mkNatLit 1, first, proof])))
      -- The reader wants to see the number that it returns, even if that is always the same.
      for r in rets, i in [0:rets.size] do
        if !r.isError && r.vary.isEmpty then
          if let some j := r.returned? then
            let isBool ← isBoolAt r.shape j
            modify fun s => { s with news := some (c.id, .ret (some i) { r with vary := #[j], isBool := #[isBool] }) }
            return none
      let body ← mkLambdaFVars #[self] out
      let mono ← monotoneProof v.X (sumE T outcomeTy) body
      let call := start.getAppArgs[6]!
      let pending := mkApp4 (mkConst ``unfinished_call) start call.appFn!.appArg! call.appArg! (rflE (mkConst ``Control) call)
      let step ← mkLambdaFVars #[v.q, v.less, self, ih] (← v.overCallers r.proof)
      return some (← prove (mkApp4 (mkConst ``recursion) v.X (sumE T outcomeTy) body mono) <|
        mkAppN (mkConst ``Does.recursion) #[v.X, T, m.q, body, mono, c.S.beta #[v.heap], ← v.overCallers t, c.R.beta #[v.heap],
          ← v.overCallers pending, ← v.overCallers first, step])
  if let some c := r? then return .ok c
  let some (_, news) := (← get).news | throwError "no news"
  modify fun s => { s with news := none }
  match news with
  | .arguments vary => return .error vary
  | .unknown => ends m v c start t first rets true
  | .ret (some i) r => ends m v c start t first (rets.set! i r) false
  | .ret none r =>
    if rets.size ≥ 16 then throwError "its calls end in too many ways"
    -- First the ways to return, then the ways to throw.
    let k := if r.isError then rets.size else (rets.findIdx? (·.isError)).getD rets.size
    ends m v c start t first (rets.extract 0 k ++ #[r] ++ rets.extract k rets.size) false

end

/-- Run the call `f args` of `world` for unknown arguments `params`. The theorem `base` says,
for every `params`, what the machine does. The result has the configuration too: if the run depends on the variable
`later.1` of `config`, it goes on with the value `later.2`. -/
partial def execute (base : Name) (params : Array Expr) (world config f args : Expr) (maxSteps : Nat)
    (later : Option (Expr × Expr) := none) : MetaM (Res × St × Expr) := do
  let start (config : Expr) := mkAppN (mkConst ``startState) #[world, config, f, args]
  let .lit (.natVal globals) ← kw (mkApp (mkConst ``globalObjects) world) | throwError "Julia's global objects cannot be counted"
  withLocalDeclD `q (mkApp (mkConst ``Option [0]) (mkConst ``Nat)) fun q => do
    let goal : Goal := { q, T := mkConst ``Empty, heads := mkConst ``noHeads, isOpen := mkConst ``noHeads_open, root := ← getLCtx }
    let once (config : Expr) : M Res := withReader ({ · with config }) do
      let s₀ := start config
      let (t, stuck) ← nfState s₀
      if stuck.isSome then throwError "the start state depends on a payload"
      let r ← explore goal [] {} t
      if r.dead then throwError "no path is possible"
      return goal.seg 0 s₀ t (rflE stateTy t) r
    -- Each failed try finds a loop head, a call that needs a theorem or a choice, so this ends.
    let rec tries (revision : Nat) (config : Expr) : M (Res × Expr) := do
      try return (← once config, config) catch e =>
        let now := (← get).revision
        if now == revision then throw e
        trace[julia.run] "{(← get).explored} steps, {← IO.monoMsNow} ms: start again, {e.toMessageData}"
        modify fun s => { s with news := none, returns := {}, repeated := #[] }
        let some (x, v) := later | tries now config
        unless (← get).needsLater && config.containsFVar x.fvarId! do return ← tries now config
        modify (·.instantiate x v)
        tries now (config.replaceFVar x v)
    let ((r, config), st) ← ((tries 0 config).run { world, config, later, base, globals, tables := ← constantTables world, maxSteps }).run {}
    let type ← mkForallFVars params (mkAppN (mkConst ``Runs) #[goal.T, goal.heads, start config, r.out])
    let value ← mkLambdaFVars (params.push q) r.proof
    withOptions (Elab.async.set · false) do
      addDecl (.thmDecl { name := base, levelParams := [], type, value })
    return (r, st, config)

end J2L.Import
