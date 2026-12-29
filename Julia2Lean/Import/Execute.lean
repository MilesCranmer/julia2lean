import Lean.Elab.Tactic.Omega
import Julia2Lean.Import.Does
import Julia2Lean.Import.Payloads
import Julia2Lean.Import.FloatExtrema
import Julia2Lean.Import.FloatSigns
import Julia2Lean.Import.FloatCompare
import Julia2Lean.Import.FloatConvert

/-!
# Running the machine on unknown arguments

An untrusted program (in `MetaM`) runs `J2L.step` on states whose payloads are variables,
using the kernel's own evaluator. Every claim it makes becomes a theorem the kernel
checks: each machine step `run 1 s = s'` is proved by evaluation, and the lemmas of
`Does.lean` join the steps, the branches and the loops.
-/

namespace J2L.Import

open Lean Meta

/-- The number of objects on the heap before a call: Julia's global state. -/
def globalObjects (w : World) : Nat := w.heap.length

def isEmptyMemory : Option HeapObject → Bool
  | some { memory := some m, .. } => m.length == 0
  | _ => false

structure Cfg where
  world : Expr
  config : Expr := mkApp (mkConst ``Config.forWorld) world
  /-- The theorems about single steps are named `base.1`, `base.2`, ... -/
  base : Name
  /-- Objects on the heap before the call: Julia's global state. -/
  globals : Nat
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

structure St where
  nfs : Std.HashMap Expr Expr := {}
  /-- Dispatch results and their lemmas, keyed by the call with its payloads abstracted. -/
  dispatches : Std.HashMap Expr (Expr × Expr) := {}
  count : Nat := 0
  explored : Nat := 0
  /-- Step lemmas by the step they prove. -/
  steps : Std.HashMap Expr Expr := {}
  found : Array LoopInfo := #[]
  /-- Finer groups of positions to retry the loop with this head with. -/
  widen : Option ((Nat × Expr × Expr) × Array (Array Nat)) := none
  /-- Loop heads found so far, by their place: code after them ran again after an undecided branch. -/
  heads : Array (Nat × Expr × Expr) := #[]
  /-- Passes to run before describing a loop: one per time its first visit lacked a local
  variable that later passes have. -/
  peeled : Array (Nat × Expr × Expr) := #[]

abbrev M := ReaderT Cfg (StateRefT St MetaM)

def kw (e : Expr) : MetaM Expr := do
  ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)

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

/-- Mark the comparison, or the read from an unknown heap, that blocks evaluation of `e`. -/
partial def expose (e : Expr) (unknownParts := false) : MetaM (Expr × Option Expr) := do
  let e ← kw e
  let fn := e.getAppFn
  match fn with
  | .proj n i s => do
    let (s, a) ← expose s unknownParts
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
      let (major', a) ← expose major unknownParts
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
  if b.isAppOfArity ``egal 2 then
    let val (e : Expr) := (nf (mkConst ``Val) e).run' none
    return (← egalNf (← val b.appFn!.appArg!) (← val b.appArg!)).getD b
  return b

/-- Tidy an open payload: literals for its closed parts, nothing else changed. -/
partial def payload (e : Expr) : M Expr := do
  if let some r := (← get).nfs[e]? then return r
  let r ← go e
  modify fun s => { s with nfs := s.nfs.insert e r }
  return r
where
  go (e : Expr) : M Expr := do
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
      if closed e then payload e else
        let unknownParts := (← read).unknownParts
        if unknownParts then
          if let (``Array.size, #[α, h]) := e.headBeta.getAppFnArgs then
            if α.isConstOf ``HeapObject then return mkApp2 e.headBeta.getAppFn α (← heapNf h)
        let v ← kw e
        if let some n := v.rawNatLit? then return mkNatLit n
        if unknownParts && v.isFVar then return v
        let (v, a) ← expose v unknownParts
        if a.isNone then payload e else set a; return if unknownParts then markStuck v else v
    | .keep => if ty.isConstOf ``Int then payload e else return e
    | .data =>
      let unknownParts := (← read).unknownParts
      if unknownParts && ty.isConstOf ``Heap then return ← heapNf e
      let v ← kw e
      if unknownParts && v.isFVar then return v
      let some (c, args) ← isCtorApp? v | do
        let (v, a) ← expose v unknownParts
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
  ``read64_round, ``read32_round, ``float_lt_false_of_le, ``float_lt_false_of_le32,
  ``read64_xor_sign, ``read32_xor_sign, ``float_lt_or_eq, ``float_lt_or_eq32,
  ``read64_copy, ``read32_copy, ``object_egal_self,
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
    else throwError "stuck on something that is not a comparison:{indentExpr (← kw d)}"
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
      let facts := (known.map (·.2.2)) ++ ((← getLCtx).foldl (init := []) fun fs d => if d.isImplementationDetail then fs else d.toExpr :: fs)
      Lean.Elab.Tactic.Omega.omega (← facts.filterM fun f => do isProp (← inferType f)) g' {}
    return some (← instantiateMVars g)
  catch _ => return none

/-- Is the comparison already decided on this path? -/
def Branch.known? (b : Branch) (known : Known) : MetaM (Option (Bool × Expr)) := do
  if b.q.isConstOf ``True then return some (true, mkConst ``True.intro)
  if b.q.isConstOf ``False then return some (false, mkConst ``not_false)
  if let some (_, sign, h) := known.find? (·.1 == b.q) then return some (sign, h)
  if known.isEmpty then return none
  if let some h ← arith known b.q then return some (true, h)
  if let some h ← arith known (neg b.q) then return some (false, h)
  return none

/-- `e : ty` as one normal form, if every way of deciding its comparisons gives the same
one, with a proof of `e = result`. -/
partial def settle (ty : Expr) (known : Known) (e : Expr) : M (Option (Expr × Expr)) := do
  let (t, atom) ← (nf ty e).run none
  let some d := atom | return some (t, rflE ty t)
  let b ← branchOn known t d
  let side (known : Known) (sign : Bool) (h : Expr) : M (Option (Expr × Expr)) := do
    let (e', pf) ← b.decide ty sign h
    let some (s, pf') ← settle ty known e' | return none
    return some (s, transE ty e e' s pf pf')
  if let some (sign, h) ← b.known? known then return ← side known sign h
  let under (sign : Bool) : M (Option (Expr × Expr)) :=
    withLocalDeclD `h (if sign then b.q else neg b.q) fun h => do
      let some (s, pf) ← side ((b.q, sign, h) :: known) sign h | return none
      if s.containsFVar h.fvarId! then return none
      return some (s, ← mkLambdaFVars #[h] pf)
  let some (s₁, h₁) ← under true | return none
  let some (s₂, h₂) ← under false | return none
  if s₁ != s₂ then return none
  return some (s₁, mkAppN (mkConst ``join) #[ty, b.q, e, s₁, h₁, h₂])

/-- Is `b` a number read back from the bytes it was written as? If so, the number `x`, and
a proof of `b = x`. -/
def loaded? (b : Expr) : MetaM (Option (Expr × Expr)) := do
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

/-- What a result says: `Does heads s out`, relative to the enclosing `loops`, innermost first. -/
structure Goal where
  T : Expr
  heads : Expr
  running : Expr
  loops : List Head

structure Path where
  splits : Nat := 0
  visits : List ((Nat × Expr × Expr) × Nat × Expr) := []
  /-- The Julia calls being run: their depth and the call with its payloads abstracted. -/
  calls : List (Nat × Expr) := []

structure Res where
  out : Expr
  proof : Expr

def outcomeTy := mkConst ``Outcome
def sumE (a b : Expr) : Expr := mkApp2 (mkConst ``Sum [0,0]) a b

def Goal.outTy (g : Goal) : Expr := mkApp (mkConst ``Option [0]) (sumE g.T outcomeTy)

def Goal.done (g : Goal) (s o : Expr) : Res where
  out := mkApp2 (mkConst ``Option.some [0]) (sumE g.T outcomeTy) (mkApp3 (mkConst ``Sum.inr [0,0]) g.T outcomeTy o)
  proof := mkAppN (mkConst ``Does.done) #[g.T, g.heads, s, o, rflE (mkConst ``Control) (mkApp (mkConst ``Control.finished) o)]

def Goal.seg (g : Goal) (k : Nat) (s t h : Expr) (r : Res) : Res :=
  { r with proof := mkAppN (mkConst ``Does.seg) #[g.T, g.heads, s, t, r.out, mkNatLit k, h, r.proof] }

def Goal.split (g : Goal) (s q : Expr) (r₁ r₂ : Res) : MetaM Res := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) q)
  return { out := mkAppN (mkConst ``ite [1]) #[g.outTy, q, inst, r₁.out, r₂.out]
           proof := mkAppN (mkConst ``Does.split) #[g.T, g.heads, s, r₁.out, r₂.out, q, inst, r₁.proof, r₂.proof] }

/-- Where the machine is: the method the top frame of `s` runs. -/
def currentMethod? (s : Expr) : M (Option String) := do
  let (``List.cons, #[_, fr, _]) := s.getAppArgs[3]!.getAppFnArgs | return none
  let methods := mkApp (mkConst ``World.methods) (← read).world
  let m ← mkAppM ``GetElem?.getElem? #[methods, fr.getAppArgs[0]!]
  let some name ← evalString? (← mkAppM ``Option.map #[mkConst ``MethodDef.name, m]) | return none
  -- `f(x::Int64) @ Main /folder/file.jl:3`: the folder is not interesting.
  let signature :: place := name.splitOn " @ " | return name
  return s!"`{signature}`, {((" @ ".intercalate place).splitOn "/").getLast!}"

/-- Stop: the method cannot be imported, because of what happens in state `s`. -/
def refuse (s : Expr) (reason : MessageData) : M α := do
  match ← currentMethod? s with
  | some m => throwError "{reason} (in {m})"
  | none => throwError reason

/-- Decide the comparisons `e : ty` is stuck on, one path at a time, and go on with `k`
from each normal form. `s` is the state the results are about. -/
partial def resolve (m : Goal) (s ty e : Expr) (known : Known) (path : Path)
    (k : Known → Path → Expr → Expr → M Res) : M Res := do
  if let some (t, pf) ← settle ty known e then return ← k known path t pf
  let (t, atom) ← (nf ty e).run none
  let some d := atom | throwError "not stuck"
  let b ← branchOn known t d
  let side (known : Known) (path : Path) (sign : Bool) (h : Expr) : M Res := do
    let (e', pf) ← b.decide ty sign h
    resolve m s ty e' known path fun known path t pf' => k known path t (transE ty e e' t pf pf')
  if let some (sign, h) ← b.known? known then return ← side known path sign h
  let under (sign : Bool) : M Res :=
    withLocalDeclD `h (if sign then b.q else neg b.q) fun h => do
      let r ← side ((b.q, sign, h) :: known) { path with splits := path.splits + 1 } sign h
      if r.out.containsFVar h.fvarId! then throwError "the result mentions a path hypothesis"
      return { r with proof := ← mkLambdaFVars #[h] r.proof }
  m.split s b.q (← under true) (← under false)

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

/-- Replace every payload in `e` by a fresh variable and run `k` on the result, the
variables and the payloads. -/
partial def withPayloadVars (e : Expr) (k : Expr → Array Expr → Array Expr → M α) : M α :=
  go e.getAppArgs.toList (fun args xs bs => k (mkAppN e.getAppFn args) xs bs) #[] #[] #[]
where
  go (todo : List Expr) (k : Array Expr → Array Expr → Array Expr → M α) (args xs bs : Array Expr) : M α := do
    match todo with
    | [] => k args xs bs
    | a :: todo =>
      if a.isAppOfArity ``Val.bits 3 then
        withLocalDeclD `x (← inferType a.appArg!) fun x =>
          go todo k (args.push (mkApp a.appFn! x)) (xs.push x) (bs.push a.appArg!)
      else if a.isApp && !a.getAppFn.isConstOf ``JType.dt && (a.find? (·.isAppOfArity ``Val.bits 3)).isSome then
        go a.getAppArgs.toList (fun args' xs bs => go todo k (args.push (mkAppN a.getAppFn args')) xs bs) #[] xs bs
      else go todo k (args.push a) xs bs

/-- `dispatch world heap f args = result`, proved once per function and argument types:
the lemma holds for every payload and, when no argument is a heap object, every heap. -/
def dispatchLemma (heap f args : Expr) : M (Option (Expr × Expr)) := do
  let w := (← read).world
  let resultTy := mkApp (mkConst ``Result) (mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkApp (mkConst ``List [0]) (mkConst ``Val)))
  withLocalDeclD `heap (mkConst ``Heap) fun hv => do
    let onHeap := (args.find? (·.isConstOf ``Val.obj)).isSome || (f.find? (·.isConstOf ``Val.obj)).isSome
    let h := if onHeap then heap else hv
    withPayloadVars (mkAppN (mkConst ``dispatch) #[w, h, f, args]) fun e xs bs => do
      let xs := if onHeap then xs else #[hv] ++ xs
      let bs := if onHeap then bs else #[heap] ++ bs
      let key ← mkLambdaFVars xs e
      if let some (r, thm) := (← get).dispatches[key]? then return some (r, mkAppN thm bs)
      let (r, stuck) ← (nf resultTy e).run none
      if stuck.isSome || !r.isAppOf ``Result.ok || r.hasFVar then return none
      let l ← lemma_ (mkApp3 (mkConst ``Eq [1]) resultTy e r) (mkApp2 (mkConst ``Eq.refl [1]) resultTy r)
      let thm ← mkLambdaFVars xs l
      modify fun s => { s with dispatches := s.dispatches.insert key (r, thm) }
      return some (r, (mkAppN thm bs).headBeta)

/-- One machine step that calls a Julia function: the next state, and a proof. -/
def callStep (s : Expr) : M (Expr × Expr) := do
  let a := s.getAppArgs
  let #[f, args] := a[6]!.getAppArgs | throwError "not a call"
  let some (r, hd) ← dispatchLemma a[2]! f args | throwError "dispatch depends on a payload:{indentExpr a[6]!}"
  let pair := r.appArg!.getAppArgs
  let (id, params) := (pair[2]!, pair[3]!)
  let frameTy := mkApp (mkConst ``Result) (mkConst ``Frame)
  let (fr, stuck) ← (nf frameTy (mkAppN (mkConst ``makeFrame) #[a[0]!, a[2]!, id, f, args, params])).run none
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
  ``Builtin.invoke_in_world, ``Builtin.applicable, ``Builtin._apply_iterate, ``Builtin._typevar, ``Builtin.invoke]

/-- The state after a plain builtin returned `r`, and the proof from `h : builtin ... = r`. -/
def builtinStep (s op args r h : Expr) : M (Expr × Expr) := do
  let a := s.getAppArgs
  let pre := a[:6].toArray ++ #[op, args] ++ a[7:].toArray
  let hp := rflE (mkConst ``Bool) (mkConst ``true)
  let finished (c m : Expr) := mkAppN (mkConst ``State.mk) (a.set! 6 (mkApp (mkConst ``Control.finished) (mkApp c m)))
  match r.getAppFnArgs with
  | (``Result.ok, #[_, act]) =>
    let (``BuiltinAction.value, #[v, heap]) := act.getAppFnArgs | throwError "unsupported builtin result:{indentExpr act}"
    let t := mkAppN (mkConst ``State.mk) ((a.set! 2 heap).set! 6 (mkApp (mkConst ``Control.returning) v))
    return (t, mkAppN (mkConst ``step_value) (pre ++ #[v, heap, hp, h]))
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
        ``Builtin.copysign_float] then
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
  let [_, b] := vs | return none
  let (``Val.bits, #[_, _, y]) := b.getAppFnArgs | return none
  if opName == ``Builtin.copysign_float then
    let bits := mkApp3 (mkConst ``copySignBits) width x y
    let v := mkApp3 (mkConst ``Val.bits) tag width bits
    let r := mkApp2 (mkConst ``Result.ok) (mkConst ``BuiltinAction) (mkApp2 (mkConst ``BuiltinAction.value) v heap)
    return ← complete v (← mkEqRefl r)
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

/-! ## Loops -/

/-- `e` with each payload replaced by its position, and the payloads. -/
partial def shapeOf (e : Expr) : StateM (Array Expr) Expr := do
  if e.isAppOfArity ``Val.bits 3 then
    let i := (← get).size
    modify (·.push e.appArg!)
    return mkApp e.appFn! (.lit (.natVal i))
  if e.isApp && !e.getAppFn.isConstOf ``JType.dt && !e.getAppFn.isConstOf ``methodBody then
    return mkAppN e.getAppFn (← e.getAppArgs.mapM shapeOf)
  return e

partial def fillShape (e : Expr) (ps : Array Expr) : Expr :=
  if e.isAppOfArity ``Val.bits 3 then
    match e.appArg! with
    | .lit (.natVal i) => mkApp e.appFn! ps[i]!
    | _ => e
  else if e.isApp && !e.getAppFn.isConstOf ``JType.dt && !e.getAppFn.isConstOf ``methodBody then
    mkAppN e.getAppFn (e.getAppArgs.map (fillShape · ps))
  else e

/-- The Julia type of the payload at a position of a shape. -/
def typeAt (shape : Expr) (i : Nat) : Option Expr :=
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
  let some place := place? t | return none
  let some (fr, rest) := topFrame? t | return none
  let rec go (loops : List Head) (T : Expr) : M (Option (Expr × Expr)) := do
    let h :: loops := loops | return none
    let #[X, T'] := T.getAppArgs | throwError "loop heads and their type disagree"
    if h.place == place then
      let some (ssa, le) := restrict? h.ssa fr[4]! | throwError "a loop needs an SSA value that a later pass does not have"
      let a := t.getAppArgs
      let frame := mkAppN (mkConst ``Frame.mk) (fr.set! 4 ssa)
      let t' := mkAppN (mkConst ``State.mk) (a.set! 3 (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Frame) frame rest))
      let (shape, ps) := (shapeOf t').run #[]
      unless shape == h.shape do
        if ((← get).peeled.filter (· == place)).size < 4 then modify fun s => { s with peeled := s.peeled.push place }
        throwError "the machine's state changes shape between two passes of a loop"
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

/-- Does `v` hold an object that existed before the call and is not empty? Its contents are
Julia's global state, which other calls can change. -/
def readsGlobalState (s v : Expr) : M Bool := do
  let globals := (← read).globals
  let mut addresses := #[]
  for e in (v.foldlM (m := StateM (Array Expr)) (init := ()) fun _ e => do if e.isAppOfArity ``Val.obj 1 then modify (·.push e.appArg!)) |>.run #[] |>.2 do
    if let some a := e.nat? <|> e.rawNatLit? then addresses := addresses.push a
  addresses.filter (· < globals) |>.anyM fun a => do
    let object ← mkAppM ``GetElem?.getElem? #[s.getAppArgs[2]!, mkNatLit a]
    return !(← kw (mkApp (mkConst ``isEmptyMemory) object)).isConstOf ``Bool.true

mutual

/-- Explore from a normal-form state. `path` has the number of undecided branches so far and,
for each place visited, how many there were at the last visit: a loop whose passes decide
every branch is simply run. -/
partial def explore (m : Goal) (known : Known) (path : Path) (s : Expr) : M Res := do
  let control := s.getAppArgs[6]!
  match control.getAppFnArgs with
  | (``Control.finished, #[o]) =>
    match o.getAppFnArgs with
    | (``Outcome.gap, #[why]) => refuse s m!"it needs something julia2lean does not model: {← evalString why}"
    | (``Outcome.ub, #[why]) => refuse s m!"it can reach undefined behaviour: {← evalString why}"
    | _ => return m.done s o
  | (``Control.call, #[f, args]) =>
    if !f.isAppOf ``Val.builtin then
      let depth := depth s
      let calls := path.calls.dropWhile (·.1 ≥ depth)
      let key := callKey control
      if args.hasFVar && calls.any (·.2 == key) then refuse s "it is recursive, and recursion is not supported yet"
      let (t, pf) ← callStep s
      return ← segment m known { path with calls := (depth, key) :: calls } s t pf
    let op := f.appArg!
    if op.isConstOf ``Builtin.muladd_float then
      refuse s "Julia may fuse muladd or round twice at each call site; the import has no fixed rounding rule"
    if let some (t, pf) ← floatStep? s op args then return ← segment m known path s t pf
    if !special.contains op.constName! then
      let a := s.getAppArgs
      let ty := mkApp (mkConst ``Result) (mkConst ``BuiltinAction)
      let siteTy := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkConst ``Nat)
      let e := mkAppN (mkConst ``builtin) #[a[0]!, a[2]!, a[1]!, op, args, mkApp (mkConst ``List.nil [0]) siteTy]
      return ← resolve m s ty e known path fun known path r h => do
        let (t, pf) ← builtinStep s op args r h
        segment m known path s t pf
  | _ => pure ()
  resolve m s stateTy (runE 1 s) known path fun known path t pf => segment m known path s t pf

partial def segment (m : Goal) (known : Known) (path : Path) (s t pf : Expr) : M Res := do
  if (← get).explored ≥ (← read).maxSteps then
    refuse s m!"it takes more than {(← read).maxSteps} interpreter steps"
  modify fun s => { s with explored := s.explored + 1 }
  -- Whatever a method gets hold of is returned to it or passed to a call.
  if ← readsGlobalState t t.getAppArgs[6]! then refuse s "it uses a mutable global object"
  let e := runE 1 s
  let h ← match (← get).steps[e]? with
    | some h => pure h
    | none => do
      let h ← lemma_ (eqE stateTy e t) pf
      if !known.any fun (_, _, hyp) => h.containsFVar hyp.fvarId! then
        modify fun s => { s with steps := s.steps.insert e h }
      pure h
  let some p := place? t | return m.seg 1 s t h (← continue_ m known path s t)
  if let some (v, le) ← arrival? m.loops m.T t then
    return { out := mkApp2 (mkConst ``Option.some [0]) (sumE m.T outcomeTy) (mkApp3 (mkConst ``Sum.inl [0,0]) m.T outcomeTy v)
             proof := mkAppN (mkConst ``Does.arrive) #[m.T, m.heads, s, t, v, h, le] }
  let peeled := (← get).peeled
  if (← get).heads.contains p && (peeled.filter (· == p)).size ≤ (path.visits.filter (·.1 == p)).length then
    return m.seg 1 s t h (← loopFrom m known path t p)
  -- A loop is described as one if a pass of it had an undecided branch, or changed nothing.
  if jumpedBack s t && !(← get).heads.contains p && (path.visits.lookup p).any (fun (splits, before) => splits < path.splits || before == t) then
    modify fun s => { s with heads := s.heads.push p }
    throwError "loop"
  m.seg 1 s t h <$> explore m known { path with visits := (p, path.splits, t) :: path.visits } t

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
  let r ← if simple then explore m known path t' else
    withLocalDeclD `v ty fun x => do
      let r ← explore m known path (returning x)
      let put (e : Expr) : Expr := e.replaceFVar x b'
      modify fun s => { s with found := s.found.map fun i => { i with init := i.init.map (·.map put) } }
      return { out := put r.out, proof := mkApp (← mkLambdaFVars #[x] r.proof) b' }
  if b == b' then return r
  let F ← withLocalDeclD `b ty fun x => mkLambdaFVars #[x] (returning x)
  let h := mkAppN (mkConst ``congrArg [1,1]) #[ty, stateTy, b, b', F, hb]
  return { r with proof := mkAppN (mkConst ``Does.at_) #[m.T, m.heads, t, t', r.out, h, r.proof] }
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
partial def loopFrom (m : Goal) (known : Known) (path : Path) (t : Expr) (place : Nat × Expr × Expr) : M Res := do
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
    let r ← withLocalDeclsDND decls fun xs => do
      let fill (vals : List Expr) := fillShape shape <| (vary.toList.zip (isBool.toList.zip vals)).foldl (init := ps) fun ps (g, isBool, v) =>
        g.foldl (·.set! · (if isBool then storedBool v else v)) ps
      let S ← withLocalDeclD `x X fun x => do mkLambdaFVars #[x] (fill (projections tys x))
      let T' := sumE X m.T
      let heads' := mkAppN (mkConst ``Sum.elim [0,0,1]) #[X, m.T, stateTy, S, m.heads]
      let hr ← withLocalDeclD `x X fun x => mkLambdaFVars #[x] (rflE (mkConst ``Control) (mkConst ``Control.running))
      let running' := mkAppN (mkConst ``elim_running) #[X, m.T, S, m.heads, hr, m.running]
      let m' : Goal := { T := T', heads := heads', running := running',
                         loops := { shape, payloads := ps, vary, isBool, xs, X, place, ssa := fr[4]! } :: m.loops }
      modify fun s => { s with widen := none }
      let r ← try some <$> explore m' known { path with visits := (place, path.splits, t) :: path.visits } (fill xs.toList) catch e => do
        match (← get).widen with
        | some (p, _) => if p == place then pure none else throw e
        | none => throw e
      let some r := r | return none
      let close (e : Expr) : MetaM Expr := withLocalDeclD `x X fun x => do
        mkLambdaFVars #[x] ((← mkLambdaFVars xs e).beta (projections tys x).toArray)
      let body ← close r.out
      let hb ← close r.proof
      let slot₀ := firstSlotPosition t
      let slots := (slotPayloads t).toArray
      let names ← vary.mapM fun g => do
        let mine := g.filterMap fun i => if slot₀ ≤ i && i < slot₀ + slots.size then some slots[i - slot₀]!.1 else none
        let named ← mine.filterMapM fun (i, j) => do
          return (← slotName? t i).map fun n => if j == 0 then n else n.appendAfter s!"_{j+1}"
        return named[0]?
      let old := ((path.visits.lookup place).map fun (_, s) => slotPayloads s).getD []
      let init := vary.map fun g => g.findSome? fun i =>
        if slot₀ ≤ i && i < slot₀ + slots.size then old.lookup slots[i - slot₀]!.1 else none
      let types := vary.map fun g => (typeAt shape g[0]!).getD (mkConst ``JType.bottom)
      let number := (← get).found.size
      modify fun s => { s with found := s.found.push { types, names, init } }
      let hbTy ← withLocalDeclD `x X fun x => do
        mkForallFVars #[x] (mkAppN (mkConst ``Does) #[T', heads', S.beta #[x], body.beta #[x]])
      let hb ← lemma_ hbTy hb
      let x₀ := tupleE (tys.zip (← vary.toList.zipIdx.mapM fun (g, k) => load k ps[g[0]!]!))
      return some { out := mkAppN (mkConst ``loop) #[X, m.T, tagLoop number body, x₀]
                    proof := mkAppN (mkConst ``Does.loop) #[X, m.T, m.heads, m.running, S, body, hr, hb, x₀] }
    if let some r := r then return r
    let some (_, finer) := (← get).widen | throwError "no loop variables"
    attempt finer
  attempt #[]

end

/-- Run the call `f args` of `world` for unknown arguments `params`. The theorem `base` says,
for every `params`, what the machine does. -/
partial def execute (base : Name) (params : Array Expr) (world config f args : Expr) (maxSteps : Nat) : MetaM (Res × Array LoopInfo) := do
  let s₀ := mkAppN (mkConst ``startState) #[world, config, f, args]
  let .lit (.natVal globals) ← kw (mkApp (mkConst ``globalObjects) world) | throwError "Julia's global objects cannot be counted"
  let goal : Goal := { T := mkConst ``Empty, heads := mkConst ``noHeads, running := mkConst ``noHeads_running, loops := [] }
  let once : M Res := do
    let (t, stuck) ← nfState s₀
    if stuck.isSome then throwError "the start state depends on a payload"
    let r ← explore goal [] {} t
    return goal.seg 0 s₀ t (rflE stateTy t) r
  -- Each failed try finds a loop head, so this ends.
  let rec tries (heads : Nat) : M Res := do
    try once catch e =>
      let found := (← get).heads.size + (← get).peeled.size
      if found == heads then throw e
      modify fun s => { s with found := #[] }
      tries found
  let (r, st) ← ((tries 0).run { world, config, base, globals, maxSteps }).run {}
  let type ← mkForallFVars params (mkAppN (mkConst ``Does) #[goal.T, goal.heads, s₀, r.out])
  let value ← mkLambdaFVars params r.proof
  withOptions (Elab.async.set · false) do
    addDecl (.thmDecl { name := base, levelParams := [], type, value })
  return (r, st.found)

end J2L.Import
