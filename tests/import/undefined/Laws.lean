import Functions

#print peek
#check @peek.agrees
#print axioms peek.agrees

example (v : Array Int64) (i : Int64) :
    peek v i = .error .undefined ↔ ¬(1 ≤ i ∧ i ≤ v.size.toInt64) := by
  unfold peek
  split <;> simp_all

example (v : Array Int64) (i : Int64) (h : 1 ≤ i ∧ i ≤ v.size.toInt64) :
    peek v i = .ok (v.getAt i) := by simp [peek, h]

example : peek #[13] 1 = .ok 13 := by decide
example : peek #[13] 0 = .error .undefined := by decide
example : peek #[13] 2 = .error .undefined := by decide
example : peek #[] 1 = .error .undefined := by decide

-- Even an arbitrary outcome and heap satisfy the condition for an undefined call.
example (w : J2L.World) (o : J2L.Outcome) (heap : J2L.Heap) (p : Int64 → J2L.Val → J2L.Heap → Prop) :
    J2L.EndsIn w p (peek #[] 1) o heap := by
  rw [show peek #[] 1 = .error .undefined by decide]
  exact True.intro

example : ¬∀ (v : Array Int64) (i : Int64), peek v i ≠ .error .undefined := by refute

#print total
#print simd_float
#print simd_int
#print axioms total.agrees
#print axioms spread.agrees
#print axioms normalize_all!.agrees
#print axioms two_sums.agrees

example : total #[1.0, 2.0, 3.5] = some (.ok 6.5) := by
  unfold total
  exact whileLoop_eq 2 rfl

example : total (Array.replicate 16 1.0) = some (.error .undefined) := by
  unfold total total.mapreduce_impl
  exact recursion_eq 1 rfl

theorem total_undefined (v : Array Float) (h : total v = some (.error .undefined)) :
    16 ≤ v.size := by
  apply Classical.byContradiction
  intro small
  have short : v.size.toInt64 < 16 :=
    (Nat.toInt64_lt (a := v.size) (b := 16) (by omega) (by decide)).mpr (by omega)
  simp only [total, ite_eq_left short] at h
  split at h
  · cases h
  split at h
  · cases h
  refine whileLoop.partial_correctness (fun x : Float × Int64 => total.step v x.1 x.2)
    (fun _ r => r ≠ .error .undefined) ?_ _ _ h rfl
  intro loop ih x r hr
  by_cases hx : x.2 < v.size.toInt64
  · simp only [total.step, ite_eq_left hx] at hr
    exact ih _ _ hr
  · simp only [total.step, ite_eq_right hx] at hr
    cases hr
    simp

example : simd_float #[] = .ok 0.0 := by decide
example : simd_float #[1.0] = .error .undefined := by decide
example : simd_int 3 = 12 := by decide
