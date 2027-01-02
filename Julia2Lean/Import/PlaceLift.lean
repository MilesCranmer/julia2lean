import Julia2Lean.Import.PlaceHeap
import Julia2Lean.Import.PlaceAlgebra

/-!
# A placement under a caller

`p` puts a callee in its caller's heap. `q` drops garbage from a callee's run
but fixes its initial objects. Lift `q` to the caller by keeping all the old
addresses of the caller and changing only the callee's later allocations.
-/

namespace J2L.Placement

variable {p q : Placement} {w : World} {h : Heap}

private def liftAddr (p q : Placement) (i : Nat) : Nat :=
  if i < p.big.size then i else p.addr (q.addr (p.n + (i - p.big.size)))

private theorem lift_addr (hp : p.Good w) (hf : q.Fixes (Array.range p.n)) (i : Nat) :
    liftAddr p q (p.addr i) = p.addr (q.addr i) := by
  by_cases hi : i < p.n
  · rw [liftAddr, ite_eq_left (hp.inside _ hi), hf i (Array.mem_range.mpr hi)]
  · have he : p.addr i = p.big.size + (i - p.n) := by rw [addr, dite_eq_right hi]
    rw [liftAddr, ite_eq_right (by omega), he, Nat.add_sub_cancel_left, Nat.add_sub_of_le (by omega)]

private theorem addr_after (hq : q.Good w) (hf : q.Fixes (Array.range p.n)) {i : Nat} (hi : p.n ≤ i) :
    p.n ≤ q.addr i := by
  apply Nat.le_of_not_gt
  intro h
  have he := hf (q.addr i) (Array.mem_range.mpr h)
  have := hq.injective he
  omega

private theorem lift_after (hq : q.Good w) (hf : q.Fixes (Array.range p.n))
    {i : Nat} (hi : p.big.size ≤ i) : p.big.size ≤ liftAddr p q i := by
  rw [liftAddr, ite_eq_right (by omega), addr, dite_eq_right (Nat.not_lt.mpr (addr_after hq hf (by omega)))]
  omega

private theorem lift_injective (hp : p.Good w) (hq : q.Good w) (hf : q.Fixes (Array.range p.n)) :
    Function.Injective (liftAddr p q) := by
  intro i j e
  by_cases hi : i < p.big.size
  · rw [liftAddr, ite_eq_left hi] at e
    by_cases hj : j < p.big.size
    · rwa [liftAddr, ite_eq_left hj] at e
    · have := lift_after hq hf (Nat.le_of_not_lt hj); omega
  · by_cases hj : j < p.big.size
    · have := lift_after hq hf (Nat.le_of_not_lt hi)
      rw [show liftAddr p q j = j from ite_eq_left hj] at e
      omega
    · simp only [liftAddr, ite_eq_right hi, ite_eq_right hj, hp.injective.eq_iff, hq.injective.eq_iff] at e
      omega

private theorem size_lower (hq : q.Good w) (hf : q.Fixes (Array.range p.n)) (hn : p.n ≤ h.size)
    (hm : q.n ≤ h.size) : p.n ≤ (q.heap h).size := by
  by_cases hz : p.n = 0
  · omega
  have he := (hq.addr_lt_size hm (p.n - 1)).mpr (by omega)
  rw [hf _ (Array.mem_range.mpr (by omega))] at he
  omega

/-- The lifted placement fixes the entire old heap of the caller. -/
theorem Good.lift (hp : p.Good w) (hq : q.Good w) (hf : q.Fixes (Array.range p.n))
    (hn : p.n ≤ h.size) (hm : q.n ≤ h.size)
    (hb : ∀ f : Nat → Nat, (∀ a, a < p.big.size → f a = a) → p.big.map (HeapObject.move f) = p.big) :
    ∃ r : Placement, r.Good w ∧ r.n ≤ (p.heap h).size ∧ (∀ a, a < p.big.size → r.addr a = a) ∧
      r.addr ∘ p.addr = p.addr ∘ q.addr ∧ r.heap (p.heap h) = p.heap (q.heap h) := by
  let r : Placement := ⟨p.heap (q.heap h), (Array.range (p.heap h).size).map (liftAddr p q)⟩
  have rn : r.n = (p.heap h).size := by simp [r, n]
  have lower := size_lower hq hf hn hm
  have ra : r.addr = liftAddr p q := by
    funext i
    by_cases hi : i < (p.heap h).size
    · rw [addr, dite_eq_left (by rwa [rn])]
      change ((Array.range (p.heap h).size).map (liftAddr p q))[i]'(by simpa using hi) = _
      rw [Array.getElem_map, Array.getElem_range]
    · rw [addr, dite_eq_right (by rwa [rn]), rn]
      rw [size_heap] at hi
      have ge : h.size ≤ p.n + (i - p.big.size) := by omega
      have after := addr_after hq hf (i := p.n + (i - p.big.size)) (by omega)
      rw [liftAddr, ite_eq_right (by omega), addr, dite_eq_right (by omega : ¬ q.addr _ < p.n)]
      change (p.heap (q.heap h)).size + _ = _
      rw [size_heap, size_heap, size_heap, addr, dite_eq_right (by omega)]
      rw [size_heap] at lower
      omega
  have fix : ∀ a, a < p.big.size → r.addr a = a := by
    intro a ha; rw [ra, liftAddr, ite_eq_left ha]
  have commute : r.addr ∘ p.addr = p.addr ∘ q.addr := by rw [ra]; exact funext (lift_addr hp hf)
  have good : r.Good w := by
    refine ⟨?_, inverse_of_injective (ra ▸ lift_injective hp hq hf), ?_⟩
    · intro i hi
      rw [rn, size_heap] at hi
      change r.addr i < (p.heap (q.heap h)).size
      by_cases hsmall : i < p.big.size
      · rw [fix _ hsmall, size_heap]; omega
      · rw [ra, liftAddr, ite_eq_right hsmall, hp.addr_lt_size lower, hq.addr_lt_size hm]
        omega
    · intro i hi
      have he := congrFun commute i
      simpa only [Function.comp_apply, hp.session i hi, hq.session i hi] using he
  refine ⟨r, good, Nat.le_of_eq rn, fix, commute, ?_⟩
  apply heap_ext (p := r)
  · intro i
    rw [good.getElem? (Nat.le_of_eq rn)]
    by_cases hg : i < p.big.size ∧ i ∉ p.to
    · rw [fix i hg.1, garbage p _ hg.1 hg.2, garbage p _ hg.1 hg.2, ← Array.getElem?_map, hb _ fix]
    have pre : ∃ a, p.addr a = i := by
      by_cases hi : i < p.big.size
      · obtain ⟨a, ha, he⟩ := Array.mem_iff_getElem.mp (Classical.byContradiction fun h' => hg ⟨hi, h'⟩)
        exact ⟨a, by rw [addr, dite_eq_left (show a < p.n from ha)]; exact he⟩
      · exact ⟨p.n + (i - p.big.size), by rw [addr, dite_eq_right (by omega)]; omega⟩
    obtain ⟨a, rfl⟩ := pre
    rw [show r.addr (p.addr a) = p.addr (q.addr a) from congrFun commute a,
      hp.getElem? hn, hp.getElem? lower, hq.getElem? hm]
    cases h[a]? <;> simp [HeapObject.move_move, commute]
  · intro b hb' hg
    exact garbage _ _ hb' hg

end J2L.Placement
