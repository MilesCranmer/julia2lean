import Lean.Elab.Tactic.Omega
import Julia2Lean.Runtime.Machine

/-!
# Deciding comparisons of machine numbers

The conditions on a path are about bytes: sums modulo `2 ^ 64`, offsets into memory, numbers read as signed or as
unsigned. `arithmetic?` puts them all in terms of natural numbers and integers, and calls `omega`.
-/

namespace J2L.Import

open Lean Meta

/-- While a run is explored: the environment without the theorems about it. The kernel checks those in the background, and
evaluation in the environment itself would wait for it. -/
initialize settledEnv : EnvExtension (Option Environment) ← registerEnvExtension (pure none) (asyncMode := .local)

def evaluationEnv : MetaM Environment := do
  let env ← getEnv
  return (settledEnv.getState env).getD env

def kw (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← evaluationEnv) (← getLCtx) e with
  -- A proof in `e` mentions one of the theorems.
  | .error (.unknownConstant ..) => ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  | r => ofExceptKernelException r

/-- The subterms of `e` with the property `p`, except those inside a term with the property `sealed`. -/
def subterms (e : Expr) (p : Expr → Bool) (sealed : Expr → Bool := fun _ => false) : MetaM (Array Expr) := do
  let found ← IO.mkRef #[]
  e.forEach' fun e => do
    if p e then found.modify fun es => if es.contains e then es else es.push e
    return !sealed e
  found.get

/-! ## Named numbers

The run goes on after a computed number for every number in its place. A hypothesis says what the name stands for. -/

def standsFor : Name := `stands_for

/-- The named numbers: the variable, its value and a proof that they are equal, oldest first. -/
def namedNumbers : MetaM (Array (Expr × Expr × Expr)) := do
  return (← getLCtx).foldl (init := #[]) fun found d =>
    if d.userName != standsFor then found else match d.type.eq? with
      | some (_, x, value) => found.push (x, value, d.toExpr)
      | none => found

/-! ## In terms of `Nat` and `Int` -/

theorem toInt_ofInt_cond (n : Nat) (i : Int) : (BitVec.ofInt n i).toInt =
    if 2 * (i % (2 ^ n : Nat)).toNat < 2 ^ n then ((i % (2 ^ n : Nat)).toNat : Int) else ((i % (2 ^ n : Nat)).toNat : Int) - (2 ^ n : Nat) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]

theorem toNat_and_le (a b : BitVec n) : (a &&& b).toNat ≤ a.toNat ∧ (a &&& b).toNat ≤ b.toNat := by
  rw [BitVec.toNat_and]
  exact ⟨Nat.and_le_left, Nat.and_le_right⟩

theorem toInt_range (x : BitVec n) : -((2 ^ n : Nat) : Int) ≤ 2 * x.toInt ∧ 2 * x.toInt < (2 ^ n : Nat) := by
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

/-! A number of 64 bits that is not negative, read as signed, is a natural number without a remainder. -/

theorem natural_atom {b : BitVec 64} (h : b.toNat < 2 ^ 63) : b.toInt = b.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
theorem natural_int {b : BitVec 64} {n : Nat} (h : b.toNat = n) (hn : n < 2 ^ 63) : b.toInt = n := by
  subst h; exact natural_atom hn
theorem natural_named {a b : BitVec 64} {n : Nat} (hx : a = b) (h : b.toNat = n) : a.toNat = n := hx ▸ h
theorem natural_ofNat {n : Nat} (hn : n < 2 ^ 63) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; omega
theorem natural_ofInt {n : Nat} (hn : n < 2 ^ 63) : (BitVec.ofInt 64 (n : Int)).toNat = n := by
  rw [BitVec.ofInt_natCast]; exact natural_ofNat hn
theorem natural_add {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (h : m + n < 2 ^ 63) : (a + b).toNat = m + n := by
  rw [BitVec.toNat_add]; omega
theorem natural_sub {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (h : n ≤ m) : (a - b).toNat = m - n := by
  rw [BitVec.toNat_sub]; omega
theorem natural_mul {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (h : m * n < 2 ^ 63) : (a * b).toNat = m * n := by
  rw [BitVec.toNat_mul, ha, hb]; exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

theorem natural_shiftRight {a : BitVec 64} {m k K : Nat} (ha : a.toNat = m) (hk : 2 ^ k = K) : (a >>> k).toNat = m / K := by
  rw [BitVec.toNat_ushiftRight, ha, Nat.shiftRight_eq_div_pow, hk]
theorem natural_sdiv {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) :
    (a.sdiv b).toNat = m / n := by
  have h₁ : a.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  have h₂ : b.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  rw [BitVec.sdiv_eq, h₁, h₂]
  show (a.udiv b).toNat = m / n
  rw [← ha, ← hb]; exact BitVec.toNat_udiv
theorem natural_ite {c : Prop} [Decidable c] {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) :
    (if c then a else b).toNat = if c then m else n := by split <;> assumption
theorem toNat_clz_le (b : BitVec 64) : (BitVec.clz b).toNat ≤ 64 := BitVec.le_def.mp BitVec.clz_le

/-! Bounds that `omega` cannot find, because they are about powers of two. -/

theorem clz_ge {b : BitVec 64} {m k : Nat} (hm : b.toNat = m) (h : m < 2 ^ k) (hk : k ≤ 64) : 64 - k ≤ (BitVec.clz b).toNat := by
  subst hm
  have hc := toNat_clz_le b
  if hb : b = 0#64 then
    subst hb
    have : (BitVec.clz 0#64).toNat = 64 := by decide
    omega
  else
    have h' := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hb
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt h' h)
    omega
theorem natural_sign {b : BitVec 64} {n : Nat} (hb : b.toNat = n) (h : n < 2 ^ 63) : (b >>> 63).toNat = 0 := by
  rw [BitVec.toNat_ushiftRight, hb, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt h
theorem natural_shiftLeft {y n : Nat} (hy : y = n) (h : n ≤ 62) : (1#64 <<< y).toNat = 2 ^ n := by
  subst hy
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (by decide))
theorem twoPow_le {n k : Nat} (h : n ≤ k) : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h

theorem toNat_ite {n : Nat} {c : Prop} [Decidable c] (a b : BitVec n) : (if c then a else b).toNat = if c then a.toNat else b.toNat := by
  split <;> rfl
theorem toInt_ite {n : Nat} {c : Prop} [Decidable c] (a b : BitVec n) : (if c then a else b).toInt = if c then a.toInt else b.toInt := by
  split <;> rfl

def numberLemmas : List Name := [``toNat_ite, ``toInt_ite, ``toInt_ofInt_cond, ``BitVec.toNat_ofInt, ``BitVec.toNat_ofNat, ``BitVec.toNat_add, ``BitVec.toNat_sub,
  ``BitVec.toNat_mul, ``BitVec.toNat_neg, ``BitVec.toNat_setWidth, ``BitVec.toNat_shiftLeft, ``BitVec.toNat_ushiftRight,
  ``BitVec.toNat_udiv, ``BitVec.toNat_umod, ``BitVec.toNat_eq, ``BitVec.lt_def, ``BitVec.le_def, ``Nat.shiftLeft_eq, ``Nat.shiftRight_eq_div_pow,
  ``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.not_eq_true', ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``beq_iff_eq,
  ``Bool.not_eq_true, ``not_true_eq_false, ``not_false_eq_true, ``true_and, ``and_true, ``false_and, ``and_false, ``ge_iff_le, ``gt_iff_lt,
  ``Array.size_push, ``Array.size_pop, ``Array.size_extract, ``Array.size_append, ``Array.size_setIfInBounds, ``Array.size_map, ``List.size_toArray, ``List.length_nil, ``List.length_cons]

/-- `e` with the interpreter's own functions on numbers replaced by what they compute. -/
def unfoldNumbers (e : Expr) : MetaM Expr := do
  let left ← IO.mkRef 200
  Meta.transform e (pre := fun e => do
    let .const n _ := e.getAppFn | return .continue
    unless (`J2L).isPrefixOf n && !e.hasLooseBVars do return .continue
    let ty ← whnfR (← inferType e)
    unless ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isAppOf ``BitVec do return .continue
    if !e.hasFVar then return .done (← literal ty e)
    if (← left.get) == 0 || (← isRecursiveDefinition n) then return .continue
    left.modify (· - 1)
    let some e' ← unfoldDefinition? e | return .continue
    return .visit (← whnfCore e'))
where
  literal (ty e : Expr) : MetaM Expr := do
    if ty.isConstOf ``Nat then if let some n := (← kw e).rawNatLit? then return mkNatLit n
    return e

/-- The numbers of 64 bits that `p` reads or compares, except literals. -/
def machineNumbers (p : Expr) : MetaM (Array Expr) := do
  let is64 (n : Expr) : Bool := n.nat? == some 64
  let found ← subterms p fun e => match e.getAppFnArgs with
    | (``BitVec.toNat, #[n, _]) | (``BitVec.toInt, #[n, _]) => is64 n && !e.hasLooseBVars
    | (``Eq, #[α, _, _]) => α.isAppOfArity ``BitVec 1 && is64 α.appArg! && !e.hasLooseBVars
    | _ => false
  let numbers := found.flatMap fun e => if e.isAppOf ``Eq then #[e.appFn!.appArg!, e.appArg!] else #[e.appArg!]
  return (numbers.foldl (init := #[]) fun ns b => if ns.contains b then ns else ns.push b).filter (·.hasFVar)

/-- `h` as a fact that `omega` understands. -/
def numberFact (ctx : Simp.Context) (simprocs : Simp.SimprocsArray) (h : Expr) : MetaM Expr := do
  let p ← unfoldNumbers (← instantiateMVars (← inferType h))
  let (r, _) ← simp p ctx (simprocs := simprocs)
  let h := mkApp2 (mkConst ``id [0]) p h
  match r.proof? with
  | some eq => mkEqMP eq h
  | none => return mkApp2 (mkConst ``id [0]) r.expr h

initialize registerTraceClass `julia.arithmetic

/-- `k`, or `none` if it fails or takes too long. -/
def attempt? (k : MetaM (Option α)) : MetaM (Option α) := do
  let saved ← Meta.saveState
  let r ← tryCatchRuntimeEx (withTheReader Core.Context ({ · with maxHeartbeats := 40000000 }) (withCurrHeartbeats k)) fun e => do
    trace[julia.arithmetic] "failed: {e.toMessageData}"
    return none
  if r.isNone then saved.restore
  return r

/-- What `numberFact` needs, and what it gave for the facts of a run so far. The rules have theorems of their own, so a run makes
them once and outside `attempt?`. -/
structure NumberRules where
  lemmas : SimpTheorems
  congr : SimpCongrTheorems
  simprocs : Simp.SimprocsArray
  facts : IO.Ref (Std.HashMap Expr Expr)

def NumberRules.make (products : Bool) : MetaM NumberRules := do
  let mut lemmas : SimpTheorems := {}
  for n in numberLemmas do if products || n != ``BitVec.toNat_mul then lemmas ← lemmas.addConst n
  return { lemmas, congr := ← getSimpCongrTheorems, simprocs := #[← Simp.getSimprocs], facts := ← IO.mkRef {} }

/-- `h` as a fact that `omega` understands. `equations` are values of machine numbers. -/
def NumberRules.fact (rules : NumberRules) (equations : Array (Expr × Array Expr)) (h : Expr) (remember := true) : MetaM Expr := do
  let p ← if equations.isEmpty then pure (mkConst ``True) else unfoldNumbers (← instantiateMVars (← inferType h))
  let used := (equations.filter fun (b, _) => (p.find? (· == b)).isSome).flatMap (·.2)
  let key := mkAppN h used
  if remember then if let some h' := (← rules.facts.get)[key]? then return h'
  let mut lemmas := rules.lemmas
  for e in used do
    lemmas ← lemmas.add (.other `value) #[] e (prio := 10000)
  let ctx ← Simp.mkContext (simpTheorems := #[lemmas]) (congrTheorems := rules.congr)
  let h' ← numberFact ctx rules.simprocs h
  if remember then rules.facts.modify (·.insert key h')
  return h'

/-- Try to prove `goal` from the facts `known` and the values of the named numbers.
Without `products`, a product is an unknown number. With them, `omega` can need as many rounds as the modulus,
for example to find that `3 * n % 2 ^ 64 = 0` says nothing new, and no limit stops it. `rules` are for the same choice.
Each of the `equations` is a machine number and theorems about its value. -/
def arithmetic? (known : List Expr) (goal : Expr) (products := true) (rules : Option NumberRules := none)
    (equations : Array (Expr × Array Expr) := #[]) : MetaM (Option Expr) := attempt? do
  -- Only what shares variables with the goal, or with a fact that does.
  let mut todo := known.toArray ++ (← namedNumbers).map (·.2.2)
  let mut facts := #[]
  if goal.isConstOf ``False then facts := todo else
    let mut used := collectFVars {} goal
    let mut more := true
    while more do
      more := false
      for h in todo do
        let p ← inferType h
        if p.hasAnyFVar used.fvarSet.contains then
          facts := facts.push h
          used := collectFVars used p
          todo := todo.erase h
          more := true
  let g ← mkFreshExprSyntheticOpaqueMVar goal
  let before ← getLCtx
  let some g' ← g.mvarId!.falseOrByContra | return ← instantiateMVars g
  g'.withContext do
    let negated := (← getLCtx).foldl (init := #[]) fun hs d => if before.contains d.fvarId || d.isImplementationDetail then hs else hs.push d.toExpr
    let rules ← match rules with
      | some rules => pure rules
      | none => NumberRules.make products
    let isFact (h : Expr) : MetaM Bool := do isProp (← inferType h)
    -- `attempt?` can give the variable of `negated` to another goal later.
    let facts := (← (← facts.filterM isFact).mapM (rules.fact equations)) ++
      (← (← negated.filterM isFact).mapM (rules.fact equations (remember := false)))
    -- A number read as signed, from the same one read as unsigned if that occurs too, and the bounds of a masked number.
    let mut terms : Array Expr := #[]
    for h in facts do
      for t in ← subterms (← inferType h) fun e => !e.hasLooseBVars &&
          (e.isAppOfArity ``BitVec.toInt 2 || e.isAppOfArity ``HAnd.hAnd 6 && (e.getArg! 0).isAppOf ``BitVec) do
        unless terms.contains t do terms := terms.push t
    let readUnsigned (b : Expr) : MetaM Bool := do
      -- `simp` can put the unsigned value of these in other terms.
      if [``BitVec.ofNat, ``BitVec.ofInt, ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``Neg.neg, ``BitVec.setWidth, ``HShiftLeft.hShiftLeft,
        ``HShiftRight.hShiftRight, ``HDiv.hDiv, ``HMod.hMod, ``ite].any b.isAppOf then return true
      facts.anyM fun h => return ((← inferType h).find? fun e => e.isAppOfArity ``BitVec.toNat 2 && e.appArg! == b).isSome
    let links ← terms.mapM fun t => do
      if t.isAppOf ``HAnd.hAnd then return ← rules.fact #[] (mkApp3 (mkConst ``toNat_and_le) (t.getArg! 0).appArg! (t.getArg! 4) (t.getArg! 5))
      rules.fact #[] (mkApp2 (mkConst (if ← readUnsigned t.appArg! then ``BitVec.toInt_eq_toNat_cond else ``toInt_range)) (t.getArg! 0) (t.getArg! 1))
    trace[julia.arithmetic] "{goal}\nfrom {← (facts ++ links).mapM (inferType ·)}"
    if let some h ← (facts ++ links).findM? fun h => return (← inferType h).isConstOf ``False then
      g'.assign h
    else
      Lean.Elab.Tactic.Omega.omega (facts ++ links).toList g' {}
    return some (← instantiateMVars g)

/-! ## Small ranges -/

/-- The largest range that is worth a path for each number. -/
def smallRange : Nat := 64

/-- If the known facts leave at most `smallRange` values for the machine number `x`, read as signed: the least and the greatest. -/
def range? (known : List Expr) (x : Expr) : MetaM (Option (Int × Int)) := do
  let value ← mkAppM ``BitVec.toInt #[x]
  let atMost (n : Int) : MetaM Bool := return (← arithmetic? known (← mkAppM ``LE.le #[value, toExpr n])).isSome
  let atLeast (n : Int) : MetaM Bool := return (← arithmetic? known (← mkAppM ``LE.le #[toExpr n, value])).isSome
  let far : Int := 4096
  unless (← atMost far) && (← atLeast (-far)) do return none
  -- The bound is somewhere in `[no, yes]`.
  let rec search (yes no : Int) (holds : Int → MetaM Bool) : Nat → MetaM Int
    | 0 => return yes
    | n+1 => do
      if (yes - no).natAbs ≤ 1 then return yes
      let middle := (yes + no) / 2
      if ← holds middle then search middle no holds n else search yes middle holds n
  let high ← search far (-far - 1) atMost 20
  let lowest := high - smallRange + 1
  unless ← atLeast lowest do return none
  return some (← search lowest (high + 1) atLeast 20, high)

end J2L.Import
