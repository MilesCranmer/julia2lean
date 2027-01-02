import Julia2Lean.Import.Arith
import Julia2Lean.Import.Data
import Julia2Lean.Import.StringCompare

/-!
# Bounds in readable functions

Turn signed comparisons into integer comparisons. Every arithmetic operation wraps separately.
An unknown array size converted to `Int64` can be negative, just like any other signed word.
-/

namespace J2L.Import.Safe

open Lean Meta

private theorem size_setAt (v : Array α) (i : Int64) (x : α) : (v.setAt i x).size = v.size := by
  simp [Array.setAt]

/-- A test that `&&` left as one Boolean. -/
private theorem and_condition (p q : Prop) [Decidable p] [Decidable q] : ((if p then decide q else false) = true) = (p ∧ q) := by
  by_cases p <;> simp [*]

private theorem ofNat (n : Nat) : n.toInt64 = Int64.ofNat n := rfl
private theorem unsigned_size (n : Nat) : n.toUInt64.toNat = n % 18446744073709551616 := rfl
private theorem clamp (x : Int64) : x.toNatClampNeg = x.toInt.toNat := rfl

private theorem word_ofNat (n : Nat) : (Int64.ofNat n).toInt = (n : Int).bmod 18446744073709551616 :=
  Int64.toInt_ofNat'

private theorem toNat_size (x : Int64) : (Int64.ofNat x.toInt.toNat).toInt = max x.toInt 0 := by
  have := x.toInt_lt
  rw [Int64.toInt_ofNat_of_lt (by omega), Int.toNat_eq_max]

private theorem small_size {n : Nat} (h : n < 9223372036854775807) : (Int64.ofNat n).toInt = n :=
  Int64.toInt_ofNat_of_lt (by omega)

private theorem small_unsigned {n : Nat} (h : n < 9223372036854775807) : n % 18446744073709551616 = n := by omega

-- `omega` understands Euclidean remainder, whereas `Int64.toInt_add` uses balanced remainder.
private theorem centered (x : Int) :
    x.bmod 18446744073709551616 = (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 := by
  rw [Int.bmod_def]; split <;> omega

/-! Only the last of several additions has to wrap around. Each remainder that is left costs `omega` another unknown number. -/

private theorem wrapped_add (x y : Int) :
    ((x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 + y + 9223372036854775808) % 18446744073709551616 =
      (x + y + 9223372036854775808) % 18446744073709551616 := by omega

private theorem add_wrapped (x y : Int) :
    (x + ((y + 9223372036854775808) % 18446744073709551616 - 9223372036854775808) + 9223372036854775808) % 18446744073709551616 =
      (x + y + 9223372036854775808) % 18446744073709551616 := by omega

private theorem wrapped_sub (x y : Int) :
    ((x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 - y + 9223372036854775808) % 18446744073709551616 =
      (x - y + 9223372036854775808) % 18446744073709551616 := by omega

private theorem sub_wrapped (x y : Int) :
    (x - ((y + 9223372036854775808) % 18446744073709551616 - 9223372036854775808) + 9223372036854775808) % 18446744073709551616 =
      (x - y + 9223372036854775808) % 18446744073709551616 := by omega

private theorem unsigned_eq (x : Int64) : x.toUInt64.toNat = (x.toInt % 18446744073709551616).toNat := by
  change x.toBitVec.toNat = (x.toBitVec.toInt % _).toNat
  have := x.toBitVec.isLt
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

-- Keep the unsigned order test linear, especially when its operands already wrap.
private theorem unsigned_lt (x y : Int64) : x.toUInt64 < y.toUInt64 ↔
    (0 ≤ x ∧ y < 0) ∨ ((x < 0 ↔ y < 0) ∧ x < y) := by
  have := x.le_toInt; have := x.toInt_lt; have := y.le_toInt; have := y.toInt_lt
  simp only [UInt64.lt_iff_toNat_lt, unsigned_eq, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt]
  change _ ↔ ((0 : Int) ≤ _ ∧ _ < 0) ∨ ((_ < 0 ↔ _ < 0) ∧ _)
  omega

-- Subtracting one from zero wraps to the largest unsigned word, so zero never passes.
private theorem unsigned_pred_lt (x y : Int64) : x.toUInt64 - 1 < y.toUInt64 ↔
    (0 < x ∧ x ≤ y) ∨ (y < 0 ∧ (0 < x ∨ x ≤ y)) := by
  have := x.le_toInt; have := x.toInt_lt; have := y.le_toInt; have := y.toInt_lt
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.toNat_one, unsigned_eq,
    Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  omega

theorem add_sub_cancel_left (a b : Int64) : a + b - a = b := by
  rw [Int64.add_comm, Int64.add_sub_cancel]

theorem add_sub_cancel_middle (a b : Int64) : a + (b - a) = b := by
  rw [Int64.add_comm, Int64.sub_add_cancel]

private theorem logical_half (x : UInt64) : (x >>> 1).toInt64.toInt = (x.toNat : Int) / 2 := by
  change (x.toBitVec >>> (1 : Nat)).toInt = (x.toBitVec.toNat : Int) / 2
  rw [BitVec.toInt_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

private theorem signed_half (x : Int64) : (x >>> 1).toInt = x.toInt / 2 := by
  change (x.toBitVec.sshiftRight 1).toInt = _
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl

private theorem half_eq (x : Int64) : (x / 2).toInt = if x.toInt < 0 then (x.toInt + 1) / 2 else x.toInt / 2 := by
  rw [Int64.toInt_div_of_ne_right _ _ (by decide)]
  change x.toInt.tdiv 2 = _
  rw [Int.tdiv_eq_ediv, show Int.sign 2 = 1 from rfl]; split <;> split <;> omega

theorem sub_sub_self (a b : Int64) : a - (a - b) = b := by grind

initialize registerTraceClass `julia.safe

structure Rules where
  ctx : Simp.Context
  procs : Simp.SimprocsArray
  numbers : NumberRules
  simplified : IO.Ref (Std.HashMap Expr Simp.Result)

def Rules.make : MetaM Rules := do
  let mut thms ← ({} : SimpTheorems).addDeclToUnfold ``byteCount
  for n in [``Int64.toInt_inj, ``UInt64.toNat_inj] do
    thms ← thms.addConst n (inv := true)
  for n in [``not_true_eq_false, ``not_false_eq_true, ``ne_eq, ``ge_iff_le, ``gt_iff_lt,
      ``true_and, ``false_and, ``and_true, ``and_false, ``true_or, ``false_or, ``or_true, ``or_false,
      ``Int64.lt_iff_toInt_lt, ``Int64.le_iff_toInt_le, ``UInt64.lt_iff_toNat_lt, ``UInt64.le_iff_toNat_le,
      ``Int64.add_sub_cancel, ``Int64.sub_add_cancel, ``sub_sub_self, ``add_sub_cancel_left, ``add_sub_cancel_middle, ``Int64.toInt_add, ``Int64.toInt_sub, ``Int64.toInt_neg, ``Int64.toInt_maxValue, ``Int64.toInt_minValue,
      ``centered, ``wrapped_add, ``add_wrapped, ``wrapped_sub, ``sub_wrapped, ``signed_half, ``logical_half, ``half_eq, ``unsigned_eq, ``unsigned_size, ``ofNat, ``Int64.ofNat_add, ``clamp, ``word_ofNat,
      ``size_setAt, ``Array.size_push, ``Array.size_pop, ``Array.size_replicate, ``Array.size_empty, ``toNat_size,
      ``List.size_toArray, ``List.length_cons, ``List.length_nil,
      ``UInt64.toNat_add, ``UInt64.toNat_sub,
      ``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.not_eq_true', ``Bool.false_eq_true, ``Bool.true_eq_false,
      ``and_condition, ``decide_eq_true_eq, ``decide_eq_false_iff_not,
      ``beq_iff_eq] do
    thms ← thms.addConst n
  for n in [``unsigned_lt, ``unsigned_pred_lt] do
    thms ← thms.addConst n (prio := 10000)
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return ⟨ctx, #[← Simp.getSimprocs], ← NumberRules.make false, ← IO.mkRef {}⟩

private initialize madeRules : IO.Ref (Option Rules) ← IO.mkRef none

/-- Make the rules for the import of a method. Lean has lemmas for them in the environment, so this comes before every
point that the import can go back to. -/
def Rules.prepare : MetaM Unit := do madeRules.set (some (← Rules.make))

/-- The rules. Those of an import remember the questions that they have answered. -/
def Rules.get : MetaM Rules := do (← madeRules.get).getDM Rules.make

/-- Rules that know which sizes are `small`, so these do not wrap around. -/
def Rules.withSizes (rules : Rules) (small : Array Expr) : MetaM Rules := do
  let mut sizes : SimpTheorems := {}
  for h in small, i in [:small.size] do
    let (``LT.lt, #[_, _, n, _]) := (← inferType h).getAppFnArgs | continue
    for l in [``small_size, ``small_unsigned] do
      sizes ← sizes.add (.other (.num l i)) #[] (mkApp2 (mkConst l) n h)
  return { rules with ctx := rules.ctx.setSimpTheorems (#[sizes] ++ rules.ctx.simpTheorems), simplified := ← IO.mkRef {} }

/-- The same facts are asked about at every check of a path. -/
private def Rules.simplify (rules : Rules) (p : Expr) : MetaM Simp.Result := do
  if let some r := (← rules.simplified.get)[p]? then return r
  let (r, _) ← simp p rules.ctx rules.procs
  rules.simplified.modify (·.insert p r)
  return r

/-- A contradiction from `proofs`, the last of which is the negated goal. -/
private def contradiction? (rules : Rules) (proofs : Array Expr) : MetaM (Option Expr) := do
  let mut facts := #[]
  let mut terms := #[]
  for proof in proofs do
    let r ← rules.simplify (← instantiateMVars (← inferType proof))
    -- Even a definitional reduction must be visible in the type that `omega` reads.
    let fact := mkApp2 (mkConst ``id [0]) r.expr (← r.mkEqMP proof)
    if r.expr.isConstOf ``False then return some fact
    facts := facts.push fact
    for t in ← subterms r.expr fun e => e.isAppOfArity ``Int64.toInt 1 && !e.hasLooseBVars do
      unless terms.contains t.appArg! do terms := terms.push t.appArg!
  let negated := facts.back!
  facts := facts.pop
  for x in terms do
    facts := facts ++ #[mkApp (mkConst ``Int64.le_toInt) x, mkApp (mkConst ``Int64.toInt_lt) x]
  attempt? <| withTheReader Core.Context ({ · with maxHeartbeats := 6000000 }) do
    rules.numbers.contradicts? facts negated

-- Unrelated disequalities would each double the number of cases for `omega`.
private def relevant (known : Array Expr) (goal : Expr) : MetaM (Array Expr) := do
  if !goal.hasFVar then return known
  let mut used := collectFVars {} goal
  let mut facts := #[]
  let mut pending := known
  repeat
    let mut rest := #[]
    for h in pending do
      let p ← inferType h
      -- Splitting a Boolean guard can leave the closed contradiction `false = true`.
      if !p.hasFVar || p.hasAnyFVar used.fvarSet.contains then
        facts := facts.push h
        used := collectFVars used p
      else
        rest := rest.push h
    if rest.isEmpty || rest.size == pending.size then return facts
    pending := rest
  return facts

/-- Try to prove a guard from path conditions. Unresolved or expensive guards stay in the function. -/
def Rules.prove? (rules : Rules) (known : Array Expr) (goal : Expr) : MetaM (Option Expr) := do
  if goal.isConstOf ``True then return some (mkConst ``True.intro)
  for h in known do
    if (← inferType h) == goal then return some h
  withNewMCtxDepth do
    withLocalDeclD `h (mkNot goal) fun h => do
      let work ← IO.getNumHeartbeats
      let facts ← relevant known goal
      let contra? ← contradiction? rules (facts.push h)
      trace[julia.safe] "{if contra?.isSome then "proved" else "not proved"} from {facts.size} facts with {((← IO.getNumHeartbeats) - work) / 1000} k heartbeats: {goal}"
      let some contra := contra? | return none
      return some (mkApp2 (mkConst ``Classical.byContradiction) goal (← mkLambdaFVars #[h] contra))

end J2L.Import.Safe
