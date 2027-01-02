import Core

/-! The sum of an arbitrary stretch of the array, with Julia's wrapping addition. -/

private def block (v : Array Int64) (start count : Nat) : Int64 :=
  ((v.toList.drop start).take count).sum

private theorem block_next (v : Array Int64) (start k : Nat) (h : start + k < v.size) (size : v.size < 2 ^ 63) :
    block v start (k + 1) = block v start k + v.getAt (start + k + 1).toInt64 := by
  unfold block
  rw [List.take_succ_eq_append_getElem (by simp; omega), List.sum_append, List.getElem_drop, v.getAt_toInt64 h size]
  simp

private theorem block_split (v : Array Int64) (start a b : Nat) :
    block v start (a + b) = block v start a + block v (start + a) b := by
  simp only [block, List.take_add, List.sum_append, List.drop_drop]

private theorem shift_half {n : Nat} (h : n < 2 ^ 63) : n.toInt64 >>> 1 = (n / 2).toInt64 := by
  apply Int64.toBitVec_inj.mp
  change (BitVec.ofNat 64 n).sshiftRight 1 = BitVec.ofNat 64 (n / 2)
  have sign : (BitVec.ofNat 64 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight, sign, ite_eq_right (by decide), Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem first_two (v : Array Int64) (start : Nat) (h : start + 2 ≤ v.size) (size : v.size < 2 ^ 63) :
    v.getAt (start + 1).toInt64 + v.getAt (start + 2).toInt64 = block v start 2 := by
  rw [block_next v start 1 (by omega) size, block_next v start 0 (by omega) size]
  rw [show block v start 0 = 0 by simp [block], Int64.zero_add]

private theorem distance (start : Nat) {n : Nat} (h : 1 ≤ n) :
    (start + n).toInt64 - (start + 1).toInt64 = (n - 1).toInt64 := by
  rw [← Nat.toInt64_sub (by omega), show start + n - (start + 1) = n - 1 by omega]

/-- After `k` passes of the inner loop, the accumulator holds the first `k + 2` terms. -/
private theorem sum_block_loop (v : Array Int64) (start n : Nat) (h : 2 ≤ n) (fits : start + n ≤ v.size)
    (size : v.size < 2 ^ 63 - 1) :
    whileLoop (fun x : Int64 × Int64 => total.step2 v ((start + 1).toInt64, (start + n).toInt64) x.1 x.2)
      (block v start 2, 0) = some (block v start n) := by
  have trips : (start + n).toInt64 - (start + 1).toInt64 - 1 = (n - 2).toInt64 := by
    rw [distance start (by omega)]
    exact (Nat.toInt64_sub (a := n - 1) (b := 1) (by omega)).symm
  refine whileLoop_through (fun k => (block v start (k + 2), k.toInt64)) (n - 2) rfl ?_ ?_
  · intro k hk
    have more := (Nat.toInt64_lt (a := k) (b := n - 2) (by omega) (by omega)).mpr (by omega)
    have index : (start + 1).toInt64 + 2 + k.toInt64 = (start + (k + 2) + 1).toInt64 := by
      have first : (start + 1).toInt64 + 2 = (start + 3).toInt64 := (Nat.toInt64_add (start + 1) 2).symm
      rw [first, ← Nat.toInt64_add]
      congr 1
      omega
    simp only [total.step2, trips, more, ite_true, index]
    rw [Nat.toInt64_add_one, block_next v start (k + 2) (by omega) (by omega)]
  · simp only [total.step2, trips, Int64.lt_irrefl, ite_false, Nat.sub_add_cancel h]

/-- Base reduces a short block in a loop and splits a long one at its midpoint. -/
private theorem sum_block (v : Array Int64) (size : v.size < 2 ^ 63 - 1) (start n : Nat)
    (pos : 2 ≤ n) (fits : start + n ≤ v.size) :
    total.mapreduce_impl v (start + 1).toInt64 (start + n).toInt64 = some (block v start n) := by
  induction n using Nat.strongRecOn generalizing start with
  | ind n ih =>
    rw [total.mapreduce_impl.eq, distance start (by omega)]
    split
    · have first : (start + 1).toInt64 + 2 = (start + 3).toInt64 := (Nat.toInt64_add (start + 1) 2).symm
      rw [first, Nat.toInt64_add_one]
      by_cases two : n = 2
      · subst n
        have no := Nat.not_toInt64_le (a := start + 3) (b := start + 2) (by omega) (by omega) (by omega)
        rw [ite_eq_right no, first_two v start fits (by omega)]
      have lo := (Nat.toInt64_le (a := start + 3) (b := start + n) (by omega) (by omega)).mpr (by omega)
      rw [ite_eq_left lo, first_two v start (by omega) (by omega)]
      exact sum_block_loop v start n pos fits size
    · rename_i long
      have large := mt (Nat.toInt64_lt (a := n - 1) (b := 1024) (by omega) (by decide)).mpr long
      let a := 1 + (n - 1) / 2
      have mid : (start + 1).toInt64 + ((n - 1).toInt64 >>> 1) = (start + a).toInt64 := by
        rw [shift_half (by omega), ← Nat.toInt64_add, Nat.add_assoc]
      have left := ih a (by omega) start (by omega) (by omega)
      have right := ih (n - a) (by omega) (start + a) (by omega) (by omega)
      rw [show start + a + (n - a) = start + n by omega] at right
      rw [mid, Nat.toInt64_add_one, left, right]
      have halves := block_split v start a (n - a)
      rw [Nat.add_sub_of_le (by omega)] at halves
      rw [halves]
      rfl

theorem total_eq_sum (v : Array Int64) (size : v.size < 2 ^ 63 - 1) :
    total v = some v.toList.sum := by
  have small : v.size < 2 ^ 63 := by omega
  have whole : block v 0 v.size = v.toList.sum := by
    unfold block
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  have one : v.size.toInt64 = 1 ↔ v.size = 1 := Nat.toInt64_inj (b := 1) small (by decide)
  simp only [total, one]
  split
  · rename_i h
    simp [Array.eq_empty_of_size_eq_zero h]
  split
  · rename_i h
    rw [← whole, h, block_next v 0 0 (by omega) small, show block v 0 0 = 0 by simp [block], Int64.zero_add]
    rfl
  split
  · rw [← whole]
    refine whileLoop_through (fun k => (block v 0 (k + 2), (k + 2).toInt64)) (v.size - 2) ?_ ?_ ?_
    · exact congrArg (fun s => (s, (2 : Int64))) (first_two v 0 (by omega) small)
    · intro k hk
      have more := (Nat.toInt64_lt (a := k + 2) (by omega) small).mpr (by omega)
      simp only [total.step, more, ite_true, Nat.toInt64_add_one]
      rw [block_next v 0 (k + 2) (by omega) small, Nat.zero_add]
    · simp only [total.step, Nat.sub_add_cancel (by omega : 2 ≤ v.size), Int64.lt_irrefl, ite_false]
  · have all := sum_block v size 0 v.size (by omega) (by omega)
    rw [Nat.zero_add v.size, whole] at all
    exact all
