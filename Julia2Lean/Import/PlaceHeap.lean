import Julia2Lean.Import.PlaceDefs

namespace J2L.Placement

variable {p q : Placement} {w : World} {h : Heap}

theorem size_heap (p : Placement) (h : Heap) :
    (p.heap h).size = p.big.size + (h.size - p.n) := by
  simp [heap]

theorem addr_size (hn : p.n ≤ h.size) : p.addr h.size = (p.heap h).size := by
  rw [size_heap, addr, dite_eq_right (Nat.not_lt.mpr hn)]

theorem Good.injective (hp : p.Good w) : Function.Injective p.addr := by
  intro i j he
  by_cases hi : i < p.n
  · by_cases hj : j < p.n
    · rw [← hp.inverse i hi, ← hp.inverse j hj, he]
    · have := hp.inside i hi
      rw [he, addr, dite_eq_right hj] at this
      omega
  · rw [addr, dite_eq_right hi] at he
    by_cases hj : j < p.n
    · have := hp.inside j hj
      omega
    · rw [addr, dite_eq_right hj] at he
      omega

theorem Good.addr_lt_size (hp : p.Good w) (hn : p.n ≤ h.size) (i : Nat) :
    p.addr i < (p.heap h).size ↔ i < h.size := by
  rw [size_heap]
  by_cases hi : i < p.n
  · have := hp.inside i hi
    omega
  · rw [addr, dite_eq_right hi]
    omega

theorem Good.getElem? (hp : p.Good w) (hn : p.n ≤ h.size) (i : Nat) :
    (p.heap h)[p.addr i]? = (h[i]?).map (HeapObject.move p.addr) := by
  by_cases hi : i < p.n
  · have hb := hp.inside i hi
    rw [heap, Array.getElem?_append_left (by simpa using hb), Array.getElem?_mapIdx,
      Array.getElem?_eq_getElem hb, Option.map_some]
    simp [hp.inverse i hi, hi, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hn)]
  · have ha : p.addr i = p.big.size + (i - p.n) := by rw [addr, dite_eq_right hi]
    rw [heap, Array.getElem?_append_right (by rw [Array.size_mapIdx, ha]; omega),
      Array.size_mapIdx, ha, Nat.add_sub_cancel_left, Array.getElem?_map, Array.getElem?_extract]
    split
    · rw [Nat.add_sub_of_le (by omega : p.n ≤ i)]
    · rw [Array.getElem?_eq_none (by omega : h.size ≤ i)]

theorem garbage (p : Placement) (h : Heap) {b : Nat} (hb : b < p.big.size) (hg : b ∉ p.to) :
    (p.heap h)[b]? = p.big[b]? := by
  rw [heap, Array.getElem?_append_left (by simpa using hb), Array.getElem?_mapIdx,
    Array.getElem?_eq_getElem hb, Option.map_some]
  simp [Array.idxOf_eq_size hg, n]

theorem heap_ext {l r : Heap}
    (placed : ∀ i, l[p.addr i]? = r[p.addr i]?)
    (other : ∀ b, b < p.big.size → b ∉ p.to → l[b]? = r[b]?) : l = r := by
  apply Array.ext_getElem?
  intro b
  by_cases hb : b < p.big.size
  · by_cases hg : b ∈ p.to
    · obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp hg
      have ha : p.addr i = b := by
        rw [addr, dite_eq_left (show i < p.n from hi)]
        exact he
      rw [← ha]
      exact placed i
    · exact other b hb hg
  · have ha : p.addr (p.n + (b - p.big.size)) = b := by
      rw [addr, dite_eq_right (by omega)]
      omega
    rw [← ha]
    exact placed _

theorem Good.push (hp : p.Good w) (hn : p.n ≤ h.size) (o : HeapObject) :
    p.heap (h.push o) = (p.heap h).push (o.move p.addr) := by
  apply heap_ext (p := p)
  · intro i
    rw [hp.getElem? (by simpa using Nat.le.step hn), Array.getElem?_push, Array.getElem?_push,
      ← addr_size hn, hp.getElem? hn]
    simp only [hp.injective.eq_iff]
    split <;> rfl
  · intro b hb hg
    rw [garbage p _ hb hg, Array.getElem?_push, ite_eq_right (by rw [size_heap]; omega), garbage p _ hb hg]

theorem Good.setIfInBounds (hp : p.Good w) (hn : p.n ≤ h.size) (i : Nat) (o : HeapObject) :
    p.heap (h.setIfInBounds i o) = (p.heap h).setIfInBounds (p.addr i) (o.move p.addr) := by
  apply heap_ext (p := p)
  · intro j
    rw [hp.getElem? (by simpa using hn), Array.getElem?_setIfInBounds, Array.getElem?_setIfInBounds,
      hp.getElem? hn]
    simp only [hp.injective.eq_iff, hp.addr_lt_size hn]
    split
    · split <;> rfl
    · rfl
  · intro b hb hg
    have ne : p.addr i ≠ b := by
      intro he
      by_cases hi : i < p.n
      · rw [addr, dite_eq_left hi] at he
        exact hg (Array.mem_of_getElem he)
      · rw [addr, dite_eq_right hi] at he
        omega
    rw [garbage p _ hb hg, Array.getElem?_setIfInBounds, ite_eq_right ne, garbage p _ hb hg]

def comp (p q : Placement) (h : Heap) : Placement where
  big := q.heap (p.heap h)
  to := (Array.range h.size).map (q.addr ∘ p.addr)

theorem n_comp (p q : Placement) (h : Heap) : (p.comp q h).n = h.size := by
  simp [n, comp]

theorem addr_comp (hn : p.n ≤ h.size) (hm : q.n ≤ (p.heap h).size) :
    (p.comp q h).addr = q.addr ∘ p.addr := by
  funext i
  by_cases hi : i < h.size
  · rw [addr, dite_eq_left (by rwa [n_comp])]
    simp [comp]
  · have ha : p.addr i = p.big.size + (i - p.n) := by rw [addr, dite_eq_right (by omega)]
    rw [size_heap] at hm
    rw [addr, dite_eq_right (by rwa [n_comp]), n_comp, Function.comp_apply, ha, addr, dite_eq_right (by omega)]
    change (q.heap (p.heap h)).size + _ = _
    rw [size_heap, size_heap]
    omega

theorem inverse_of_injective (hi : Function.Injective p.addr) (i : Nat) (hl : i < p.n) :
    p.to.idxOf (p.addr i) = i := by
  have mem : p.addr i ∈ p.to := Array.mem_of_getElem (by rw [addr, dite_eq_left hl] : p.to[i] = p.addr i)
  have bound : p.to.idxOf (p.addr i) < p.n := Array.idxOf_lt_size_iff.mpr mem
  apply hi
  rw [addr, dite_eq_left bound]
  suffices ∀ (xs : Array Nat) (b : Nat) (hb : xs.idxOf b < xs.size), xs[xs.idxOf b] = b from
    this p.to (p.addr i) bound
  rintro ⟨xs⟩ b hb
  change xs.toArray.idxOf b < xs.toArray.size at hb
  change xs.toArray[xs.toArray.idxOf b] = b
  simp only [List.idxOf_toArray, List.size_toArray, List.getElem_toArray] at hb ⊢
  exact List.getElem_idxOf hb

theorem Good.comp (hp : p.Good w) (hq : q.Good w) (hn : p.n ≤ h.size) (hm : q.n ≤ (p.heap h).size) :
    (p.comp q h).Good w := by
  refine ⟨?_, inverse_of_injective ?_, ?_⟩
  · intro i hi
    rw [n_comp] at hi
    rw [addr_comp hn hm, Function.comp_apply]
    exact (hq.addr_lt_size hm _).mpr ((hp.addr_lt_size hn i).mpr hi)
  · rw [addr_comp hn hm]
    exact hq.injective.comp hp.injective
  · intro i hi
    rw [addr_comp hn hm, Function.comp_apply, hp.session i hi, hq.session i hi]

theorem Good.heap_comp (hp : p.Good w) (hq : q.Good w) (hn : p.n ≤ h.size) (hm : q.n ≤ (p.heap h).size)
    (move_move : ∀ (f g : Nat → Nat) (o : HeapObject), (o.move f).move g = o.move (g ∘ f)) :
    (p.comp q h).heap h = q.heap (p.heap h) := by
  apply heap_ext (p := p.comp q h)
  · intro i
    rw [(hp.comp hq hn hm).getElem? (by simp [n_comp]), addr_comp hn hm, Function.comp_apply,
      hq.getElem? hm, hp.getElem? hn]
    cases h[i]? <;> simp [move_move]
  · intro b hb hg
    exact garbage _ _ hb hg

end J2L.Placement
