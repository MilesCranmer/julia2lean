import Julia2Lean
import Std.Tactic.BVDecide
import_julia "numbers.jl"

/-! ## Laws for every input -/

theorem cap (a b : Int8) : clampadd a b ≤ 100 := by unfold clampadd; grind

theorem avg_exact (a b : Int64) : (avg a b).toInt = (a.toInt + b.toInt) / 2 := by
  have wide : (avg a b).toBitVec.signExtend 65 =
      (a.toBitVec.signExtend 65 + b.toBitVec.signExtend 65).sshiftRight 1 := by
    unfold avg; bv_decide
  have h := congrArg BitVec.toInt wide
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_sshiftRight, BitVec.toInt_add,
    BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide),
    Int.shiftRight_eq_div_pow, Int.bmod_eq_of_le] at h
  · simpa using h
  · have := BitVec.le_toInt a.toBitVec
    have := BitVec.le_toInt b.toBitVec
    omega
  · have := BitVec.toInt_lt (x := a.toBitVec)
    have := BitVec.toInt_lt (x := b.toBitVec)
    omega

theorem absdiff_exact (a b : UInt8) :
    (absdiff a b).toNat = max a.toNat b.toNat - min a.toNat b.toNat := by
  unfold absdiff
  split <;> rw [UInt8.toNat_sub_of_le _ _ (by grind)] <;>
    simp only [UInt8.lt_iff_toNat_lt] at * <;> grind

theorem signword_eq (x : Int64) : signword x = if x < 0 then 1 else 0 := by
  unfold signword; bv_decide

theorem isneg_iff (x : Int64) : isneg x = true ↔ x < 0 := by simp [isneg]

theorem bothneg_eq (a b : Int64) : bothneg a b = (isneg a && isneg b) := by
  by_cases h : a < 0 <;> simp [bothneg, isneg, h]

theorem pairsum_eq (a b : Int64) : pairsum a b = a + b := rfl

theorem sum4_eq (a : Int64) : sum4 a = 10 * a := by unfold sum4; grind

theorem pick_eq (c : Bool) (x : Int64) : pick c x = if c then x else 3 * x := by
  simp [pick, Int64.mul_comm]

theorem double8_eq (x : Int8) : double.Int8 x = 2 * x := Int8.two_mul.symm

theorem double64_eq (x : Int64) : double.Int64 x = 2 * x := Int64.two_mul.symm

/-! ## Laws refuted by an input -/

theorem cap_not_exact : ¬∀ a b : Int8, (clampadd a b).toInt = min (a.toInt + b.toInt) 100 := by refute

theorem midpoint_overflows :
    ¬∀ lo hi : Int64, lo ≤ hi → lo ≤ midpoint lo hi ∧ midpoint lo hi ≤ hi := by refute

/-! ## Exceptions carry Julia's name -/

theorem clampdiv_throws : clampdiv Int64.minValue (-1) = .error .DivideError := rfl

theorem clampdiv_ok (a b : Int64) (h : ¬(a = Int64.minValue ∧ b = -1)) :
    clampdiv a b = .ok (if b = 0 then 0 else a / b) := by
  unfold clampdiv; grind

theorem trydiv_eq (a b : Int64) : trydiv a b =
    if b = 0 ∨ (a = Int64.minValue ∧ b = -1) then -1 else a / b := rfl

/-! ## Loops: `none` means the call never returns -/

-- Every counter is at most maxValue, even after it wraps, so the guard stays true.
theorem sumto_forever : sumto Int64.maxValue = none :=
  whileLoop_forever _ (fun _ => True)
    (fun (i, s) _ => ⟨(i + 1, s + i), by simp [sumto.step, Int64.le_maxValue], trivial⟩) _ trivial

-- Laws name the variables of a loop by position, so their order is fixed: `i` before `s`, although `s += i` comes first.
example (n i s : Int64) : sumto.step n i s = if i ≤ n then .inl (i + 1, s + i) else .inr s := rfl
example (n : Int64) : sumto n = whileLoop (fun (i, s) => sumto.step n i s) (1, 0) := rfl

-- At i, s sums 1 through i - 1. The gap n - i shrinks until the last addition.
theorem sumrange_sum (n : Int64) (h₀ : 0 ≤ n) :
    ∃ r, sumrange n = some r ∧ 2 * r = n * (n + 1) := by
  unfold sumrange
  split
  · rename_i hn
    refine whileLoop_total _ (fun (i, s) => i.toInt ≤ n.toInt ∧ 2 * s = i * (i - 1))
      (fun (i, _) => (n.toInt - i.toInt).toNat) _ ?_ _ ⟨Int64.le_iff_toInt_le.mp hn, by decide⟩
    intro (i, s) ⟨hi, hs⟩
    by_cases h : i = n
    · simp only [sumrange.step, h, ite_true]; grind
    · have := mt Int64.toInt_inj.mp h
      have h1 : (i + 1).toInt = i.toInt + 1 := by
        have := Int64.le_toInt i
        have := Int64.toInt_lt n
        rw [Int64.toInt_add, Int64.toInt_one, Int.bmod_eq_of_le] <;> omega
      simp only [sumrange.step, h, ite_false, h1]
      exact ⟨⟨by omega, by grind⟩, by omega⟩
  · have : n = 0 := by grind
    subst n; exact ⟨0, rfl, by decide⟩

-- With second argument zero, the first argument is the gcd and the loop exits immediately.
theorem gcd2_zero (a : Int64) : gcd2 a 0 = some a := whileLoop_eq 1 rfl

-- The counter tracks steps taken. Starting at 27, the loop reaches 1 after 111 steps.
theorem collatz_27 : collatz 27 = some 111 := whileLoop_eq 112 (by decide +kernel)
