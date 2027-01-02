import Julia2Lean.Import.InnerData

/-!
# Steps of a run that change which objects are known

`Execute.lean` has variables `T` and `σ` for the tail of the heap and for the addresses, so that the kernel never evaluates them.
The theorems here have the equations for these as hypotheses.
-/

namespace J2L.Import.Inner

/-- `P` holds for each number in the list. -/
def Each (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | a :: as => P a ∧ Each P as

/-- If the known object `i` is one of `home`, it is as it was there. -/
def Kept (home : Heap) (keys : List (Option Nat)) (known : List HeapObject) (i : Nat) : Prop :=
  ∀ a : Nat, keys[i]? = some (some a) → known[i]? = (home[a]?).map (·.move (addr home keys))

/-- The known objects that the next state does not know. -/
def dropped (keys : Nat) (from_ : List Source) : List Nat :=
  (List.range keys).filter fun i => !(Source.olds from_).contains i

variable {w : World} {home : Heap} {keys keys' : List (Option Nat)} {known news : List HeapObject} {from_ : List Source}
  {T T' : List HeapObject} {σ σ' : Nat → Nat}

private theorem each_mem {P : Nat → Prop} : ∀ {xs : List Nat}, Each P xs → ∀ a ∈ xs, P a
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: xs, ⟨h1, h2⟩, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1
    · exact each_mem h2 a ha

theorem refocus (view : View home keys) (length : known.length = keys.length)
    (check : Source.check keys.length news.length w.heap.length from_ = true)
    (opened : Each (fun a => a < home.size ∧ some a ∉ keys) (Source.openeds from_)) (different : (Source.openeds from_).Nodup)
    (closed : Each (Kept home keys known) (dropped keys.length from_)) : Refocus w home keys known news from_ := by
  refine ⟨view, length, check, each_mem opened, different, ?_⟩
  intro i a hk hnot
  have hi : i < keys.length := by
    by_cases hlt : i < keys.length
    · exact hlt
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hk; cases hk
  have hmem : i ∈ dropped keys.length from_ := by
    simp [dropped, hi, hnot]
  exact each_mem closed i hmem a hk

theorem kept_new {i : Nat} (h : (keys[i]?).join = none) : Kept home keys known i := by
  intro a hk
  rw [hk] at h
  cases h

theorem kept {i a : Nat} {o : HeapObject} (hσ : σ = addr home keys) (hk : keys[i]? = some (some a)) (ho : known[i]? = some o)
    (ha : a < home.size) (h : o.move id = (home[a]?.getD default).move σ) : Kept home keys known i := by
  intro a' hk'
  have heq : a = a' := Option.some.inj (Option.some.inj (hk.symm.trans hk'))
  subst heq; subst hσ
  rw [HeapObject.move_id] at h
  rw [ho, Array.getElem?_eq_getElem ha, Option.map_some, h, Array.getElem?_eq_getElem ha, Option.getD_some]

theorem apart_append {a : Nat} {keys keys' : List (Option Nat)} (h : some a ∉ keys) (h' : some a ∉ keys') : some a ∉ keys ++ keys' := by
  simp [h, h']

theorem apart_nil {a : Nat} : some a ∉ ([] : List (Option Nat)) :=
  List.not_mem_nil

theorem apart_none {a : Nat} (h : some a ∉ keys) : some a ∉ none :: keys := by
  simp [h]

theorem apart_some {a b : Nat} (h : a ≠ b) (h' : some a ∉ keys) : some a ∉ some b :: keys := by
  simp [h, h']

theorem nodup_two {a b : Nat} (h : a ≠ b) : [a, b].Nodup := by
  simp [h]

/-- The address of a known object. -/
theorem View.address (v : View home keys) (hσ : σ = addr home keys) {i a : Nat} (h : keys[i]? = some (some a)) : σ a = i := by
  subst hσ
  exact v.addr_known h

theorem Refocus.view' (r : Refocus w home keys known news from_) (hk : from_.map (Source.key keys) = keys') : View home keys' := by
  subst hk
  exact r.next

theorem Refocus.addresses (r : Refocus w home keys known news from_) (hk : from_.map (Source.key keys) = keys')
    (hσ : σ = addr home keys) (hσ' : σ' = addr home keys') : (fun a => (placement home keys known news from_).addr (σ' a)) = σ := by
  subst hk; subst hσ; subst hσ'
  exact funext r.addr_addr

theorem Refocus.fits (r : Refocus w home keys known news from_) (hk : from_.map (Source.key keys) = keys') (hT' : T' = tail home keys')
    {next : List HeapObject} (h : next.length = from_.length) :
    (placement home keys known news from_).n ≤ Array.size (⟨next ++ T'⟩ : Heap) := by
  subst hk; subst hT'
  exact r.size h

/-- The object that the next state knows, in terms of `σ`. -/
def Source.objectAt (home : Heap) (known news : List HeapObject) (σ : Nat → Nat) : Source → HeapObject
  | .old i => known[i]?.getD default
  | .new r => news[r]?.getD default
  | .opened a => (home[a]?.getD default).move σ

theorem Refocus.heap' (r : Refocus w home keys known news from_) (hk : from_.map (Source.key keys) = keys') (hT : T = tail home keys)
    (hσ : σ = addr home keys) (hT' : T' = tail home keys') {next : List HeapObject}
    (h : next.map (HeapObject.move (placement home keys known news from_).addr) = from_.map (Source.objectAt home known news σ)) :
    (placement home keys known news from_).heap ⟨next ++ T'⟩ = ⟨known ++ (T ++ news)⟩ := by
  subst hk; subst hT; subst hσ; subst hT'
  have hobj : Source.objectAt home known news (addr home keys) = Source.object home keys known news := by
    funext s
    cases s <;> rfl
  rw [hobj] at h
  exact r.heap h

/-- A state at the end of a run keeps only the known objects at the places `P`. -/
def forgotten (known T : List HeapObject) (P : List Nat) : Placement := ⟨⟨known ++ T⟩, ⟨P⟩⟩

def forgets (known session : Nat) (P : List Nat) : Bool :=
  P.Nodup && P.all (· < known) && (List.range session).all fun i => P[i]? == some i

private theorem nodup_idxOf_getElem {P : List Nat} (h : P.Nodup) {i : Nat} (hi : i < P.length) :
    (Array.mk P).idxOf P[i] = i := by
  have mem : P[i] ∈ Array.mk P := Array.mem_of_getElem rfl
  have lt : (Array.mk P).idxOf P[i] < (Array.mk P).size := Array.idxOf_lt_size_iff.mpr mem
  have hp := List.pairwise_iff_getElem.mp h
  have hidx : (Array.mk P).idxOf P[i] = P.idxOf P[i] := List.idxOf_toArray
  have hlt : P.idxOf P[i] < P.length := by simpa [hidx] using lt
  have heq : P[P.idxOf P[i]] = P[i] := List.getElem_idxOf hlt
  rw [hidx]
  by_cases h1 : P.idxOf P[i] < i
  · exact absurd heq (hp _ _ hlt hi h1)
  · by_cases h2 : i < P.idxOf P[i]
    · exact absurd heq.symm (hp _ _ hi hlt h2)
    · omega

theorem forgotten_good {P : List Nat} (h : forgets known.length w.heap.length P = true) :
    (forgotten known T P).Good w := by
  simp only [forgets, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨hnd, hlt⟩, hfix⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [Placement.addr, dite_eq_left hi]
    have hki : P[i] < known.length := hlt _ (List.getElem_mem hi)
    change P[i] < (known ++ T).length
    rw [List.length_append]
    omega
  · intro i hi
    rw [Placement.addr, dite_eq_left hi]
    exact nodup_idxOf_getElem hnd hi
  · intro i hi
    have hget := hfix i hi
    have hip : i < P.length := by
      by_cases h' : i < P.length
      · exact h'
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt h')] at hget; cases hget
    rw [Placement.addr, dite_eq_left (show i < (forgotten known T P).n from hip)]
    rw [List.getElem?_eq_getElem hip, Option.some.injEq] at hget
    exact hget

theorem forgotten_fits {P : List Nat} {next : List HeapObject} (h : next.length = P.length) :
    (forgotten known T P).n ≤ Array.size (⟨next⟩ : Heap) := by
  simp [forgotten, Placement.n, h]

theorem forgotten_heap {n : Nat} {P : List Nat} {next : List HeapObject}
    (h : forgets known.length n P = true)
    (hn : next.map (HeapObject.move (forgotten known T P).addr) = P.map fun i => known[i]?.getD default) :
    (forgotten known T P).heap ⟨next⟩ = ⟨known ++ T⟩ := by
  simp only [forgets, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hnd, hlt⟩, _⟩ := h
  let p := forgotten known T P
  change p.heap ⟨next⟩ = p.big
  have hlen : next.length = P.length := by
    have := congrArg List.length hn
    simpa using this
  apply Placement.heap_ext (p := p)
  · intro i
    by_cases hi : i < p.n
    · have hip : i < P.length := hi
      have hki : P[i] < known.length := hlt _ (List.getElem_mem hip)
      have ha : p.addr i = P[i] := by rw [Placement.addr, dite_eq_left hi]; rfl
      have hb : P[i] < p.big.size := by
        change P[i] < (known ++ T).length
        rw [List.length_append]
        omega
      have hinv : p.to.idxOf P[i] = i := nodup_idxOf_getElem hnd hip
      rw [ha, Placement.heap, Array.getElem?_append_left (by simpa using hb), Array.getElem?_mapIdx,
        Array.getElem?_eq_getElem hb, Option.map_some]
      simp only [hinv, hi, ite_true]
      have hnext : (Array.mk next)[i]? = next[i]? := List.getElem?_toArray
      rw [hnext, ← List.getElem?_map, hn, List.getElem?_map, List.getElem?_eq_getElem hip,
        Option.map_some, Option.getD_some]
      change some (known[P[i]]?.getD default) = some ((known ++ T).toArray[P[i]]'hb)
      have hbig : (known ++ T).toArray[P[i]]'hb = known[P[i]] := List.getElem_append_left hki
      rw [hbig, List.getElem?_eq_getElem hki, Option.getD_some]
    · have hsz : (p.heap ⟨next⟩).size = p.big.size := by
        rw [Placement.size_heap]
        change p.big.size + (next.length - P.length) = p.big.size
        omega
      rw [Placement.addr, dite_eq_right hi]
      rw [Array.getElem?_eq_none (by rw [hsz]; exact Nat.le_add_right _ _),
        Array.getElem?_eq_none (Nat.le_add_right _ _)]
  · intro b hb hg
    exact Placement.garbage p ⟨next⟩ hb hg

theorem nodup_one (a : Nat) : [a].Nodup := by simp

theorem nothing_new {known T : List HeapObject} {h : Heap} (e : h = ⟨known ++ (T ++ [])⟩) : h = ⟨known ++ T⟩ := by
  rw [e, List.append_nil]

/-! ## The start -/

theorem session_eq {w : World} {heap : Heap} (h : initialHeap w = .ok heap) : sessionHeap w = heap := by
  simp [sessionHeap, h]

theorem push_two (home : Heap) (a b : HeapObject) : (⟨home.toList ++ [a, b]⟩ : Heap) = (home.push a).push b := by
  apply Array.ext'; simp

theorem Start.addresses {before : Heap} {n : Nat} {objects : List HeapObject} (s : Start w before home n)
    (hσ : σ = addr home (startKeys n objects.length)) : ∀ a, a < home.size → (startPlacement home n objects).addr (σ a) = a := by
  subst hσ
  exact fun _ => s.addr_addr

end J2L.Import.Inner
