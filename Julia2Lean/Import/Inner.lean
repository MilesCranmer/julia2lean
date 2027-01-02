import Julia2Lean.Import.Place
import Julia2Lean.Import.VectorCells

/-!
# Objects that the elements of an array refer to

The elements of a `Vector{Vector{Int}}` are references to objects, whose number is not known. A run keeps them behind the
objects that it knows one by one. `home` is the memory that the arguments were made in. `keys` says for each known object which
object of `home` it is, or `none` for one that the run made. The other objects of `home` follow in their order (`tail`), and
`addr` gives the address of each object of `home`. So no proof lists them.

When a program reads an element, `Refocus` brings the objects of this one element to the front. Before a loop goes on and
when an object is made, it puts them back.
-/

namespace J2L.Import.Inner

/-- The objects of `home` that `keys` does not name. -/
def others (home : Heap) (keys : List (Option Nat)) : List Nat :=
  (List.range home.size).filter fun a => !keys.contains (some a)

/-- The address of the object `a` of `home`. An address without an object counts as the first object. -/
def addr (home : Heap) (keys : List (Option Nat)) (a : Nat) : Nat :=
  let a := if a < home.size then a else 0
  if keys.contains (some a) then keys.idxOf (some a) else keys.length + (others home keys).idxOf a

def tail (home : Heap) (keys : List (Option Nat)) : List HeapObject :=
  (others home keys).map fun a => (home[a]?.getD default).move (addr home keys)

structure View (home : Heap) (keys : List (Option Nat)) : Prop where
  positive : 0 < home.size
  inside : ∀ a, some a ∈ keys → a < home.size
  once : ∀ i j a : Nat, keys[i]? = some (some a) → keys[j]? = some (some a) → i = j

/-- Where a known object of the next state comes from. -/
inductive Source where
  /-- It is the known object `i`. -/
  | old (i : Nat)
  /-- It is object `r` of those made since. -/
  | new (r : Nat)
  /-- It is the object `a` of `home`, which was not known one by one. -/
  | opened (a : Nat)

namespace Source

def key (keys : List (Option Nat)) : Source → Option Nat
  | .old i => keys[i]?.join
  | .new _ => none
  | .opened a => some a

def place (home : Heap) (keys : List (Option Nat)) : Source → Nat
  | .old i => i
  | .new r => keys.length + (others home keys).length + r
  | .opened a => addr home keys a

def object (home : Heap) (keys : List (Option Nat)) (known news : List HeapObject) : Source → HeapObject
  | .old i => known[i]?.getD default
  | .new r => news[r]?.getD default
  | .opened a => (home[a]?.getD default).move (addr home keys)

def olds : List Source → List Nat := List.filterMap fun | .old i => some i | _ => none
def news : List Source → List Nat := List.filterMap fun | .new r => some r | _ => none
def openeds : List Source → List Nat := List.filterMap fun | .opened a => some a | _ => none

/-- What can be checked by evaluation: no object is taken twice, and the first `fixed` ones stay where they are. -/
def check (keys made fixed : Nat) (from_ : List Source) : Bool :=
  (olds from_).Nodup && (news from_).Nodup && (olds from_).all (· < keys) && (news from_).all (· < made) &&
    ((List.range fixed).all fun i => match from_[i]? with | some (.old j) => i == j | _ => false)

end Source

/-- The placement of the next state in the state with the known objects `known`, the tail, and the new objects `news`. -/
def placement (home : Heap) (keys : List (Option Nat)) (known news : List HeapObject) (from_ : List Source) : Placement where
  big := ⟨known ++ (tail home keys ++ news)⟩
  to := ⟨from_.map (Source.place home keys) ++ (others home (from_.map (Source.key keys))).map (addr home keys)⟩

/-- The requirements for a change of the known objects. -/
structure Refocus (w : World) (home : Heap) (keys : List (Option Nat)) (known news : List HeapObject) (from_ : List Source) : Prop where
  view : View home keys
  length : known.length = keys.length
  check : Source.check keys.length news.length w.heap.length from_ = true
  /-- The opened objects are in `home`, they are different, and none was known. -/
  opened : ∀ a ∈ Source.openeds from_, a < home.size ∧ some a ∉ keys
  different : (Source.openeds from_).Nodup
  /-- An object that is no longer known is as it was in `home`. -/
  closed : ∀ i a : Nat, keys[i]? = some (some a) → i ∉ Source.olds from_ → known[i]? = (home[a]?).map (·.move (addr home keys))

variable {w : World} {home : Heap} {keys : List (Option Nat)} {known news : List HeapObject} {from_ : List Source}

private theorem mem_others {a : Nat} : a ∈ others home keys ↔ a < home.size ∧ some a ∉ keys := by
  simp [others]

private theorem others_nodup : (others home keys).Nodup :=
  List.Pairwise.filter _ List.nodup_range

private theorem lt_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : i < xs.length := by
  by_cases hlt : i < xs.length
  · exact hlt
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h; cases h

private theorem nodup_getElem_inj {α : Type} {xs : List α} (h : xs.Nodup) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (he : xs[i] = xs[j]) : i = j := by
  have hp := List.pairwise_iff_getElem.mp h
  by_cases hlt : i < j
  · exact absurd he (hp i j hi hj hlt)
  · by_cases hgt : j < i
    · exact absurd he.symm (hp j i hj hi hgt)
    · omega

private theorem filterMap_nodup_inj {α β : Type} {f : α → Option β} {xs : List α}
    (h : (xs.filterMap f).Nodup) {i j : Nat} {a b : α} {y : β}
    (hi : xs[i]? = some a) (hj : xs[j]? = some b) (hfa : f a = some y) (hfb : f b = some y) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases hx : f x with
    | none =>
      rw [List.filterMap_cons_none hx] at h
      cases i with
      | zero => simp at hi; subst hi; rw [hx] at hfa; cases hfa
      | succ i =>
        cases j with
        | zero => simp at hj; subst hj; rw [hx] at hfb; cases hfb
        | succ j => exact congrArg Nat.succ (ih h hi hj)
    | some z =>
      rw [List.filterMap_cons_some hx, List.nodup_cons] at h
      cases i with
      | zero =>
        simp at hi; subst hi
        have hzy : z = y := Option.some.inj (hx.symm.trans hfa)
        cases j with
        | zero => rfl
        | succ j =>
          simp only [List.getElem?_cons_succ] at hj
          exact absurd (List.mem_filterMap.mpr ⟨b, List.mem_of_getElem? hj, hzy ▸ hfb⟩) h.1
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi
        cases j with
        | zero =>
          simp at hj; subst hj
          have hzy : z = y := Option.some.inj (hx.symm.trans hfb)
          exact absurd (List.mem_filterMap.mpr ⟨a, List.mem_of_getElem? hi, hzy ▸ hfa⟩) h.1
        | succ j =>
          simp only [List.getElem?_cons_succ] at hj
          exact congrArg Nat.succ (ih h.2 hi hj)

private theorem array_idxOf_of_inj {xs : Array Nat}
    (inj : ∀ i j, (hi : i < xs.size) → (hj : j < xs.size) → xs[i] = xs[j] → i = j)
    {i : Nat} (hi : i < xs.size) : xs.idxOf xs[i] = i := by
  have mem : xs[i] ∈ xs := Array.mem_of_getElem rfl
  have lt : xs.idxOf xs[i] < xs.size := Array.idxOf_lt_size_iff.mpr mem
  apply inj _ _ lt hi
  cases xs with
  | mk l =>
    change l.toArray[l.toArray.idxOf l.toArray[i]] = l.toArray[i]
    simp only [List.idxOf_toArray, List.getElem_toArray]
    exact List.getElem_idxOf (by simpa using lt)

private theorem addr_of_mem {a : Nat} (ha : a < home.size) (hm : some a ∈ keys) :
    addr home keys a = keys.idxOf (some a) := by
  simp [addr, ha, hm]

private theorem addr_of_not_mem {a : Nat} (ha : a < home.size) (hm : some a ∉ keys) :
    addr home keys a = keys.length + (others home keys).idxOf a := by
  simp [addr, ha, hm]

private theorem mk_getElem? {α : Type} (l : List α) (i : Nat) : (Array.mk l)[i]? = l[i]? :=
  List.getElem?_toArray

private theorem placement_to_left {i : Nat}
    (hi : i < (placement home keys known news from_).n) (hif : i < from_.length) :
    (placement home keys known news from_).to[i]'hi = Source.place home keys from_[i] :=
  (List.getElem_append_left (by simp [hif])).trans (List.getElem_map ..)

private theorem placement_to_right {i : Nat}
    (hi : i < (placement home keys known news from_).n) (hif : from_.length ≤ i) :
    (placement home keys known news from_).to[i]'hi =
      addr home keys ((others home (from_.map (Source.key keys)))[i - from_.length]'(by simp [placement, Placement.n] at hi; omega)) := by
  have h : (from_.map (Source.place home keys)).length ≤ i := by simp [hif]
  exact (List.getElem_append_right h).trans (by simp only [List.length_map, List.getElem_map])

private theorem View.addr_lt (v : View home keys) (a : Nat) :
    addr home keys a < keys.length + (others home keys).length := by
  unfold addr
  dsimp only
  let a' := if a < home.size then a else 0
  have ha' : a' < home.size := by
    dsimp [a']; split
    · assumption
    · exact v.positive
  change (if keys.contains (some a') then keys.idxOf (some a') else keys.length + (others home keys).idxOf a') < _
  by_cases hm : some a' ∈ keys
  · simp only [List.contains_iff_mem, hm, ite_true]
    have := List.idxOf_lt_length_of_mem hm
    omega
  · simp only [List.contains_iff_mem, hm, ite_false]
    have := List.idxOf_lt_length_of_mem (mem_others.mpr ⟨ha', hm⟩)
    omega

private theorem addr_inj {a b : Nat} (ha : a < home.size) (hb : b < home.size)
    (he : addr home keys a = addr home keys b) : a = b := by
  by_cases hma : some a ∈ keys <;> by_cases hmb : some b ∈ keys
  · rw [addr_of_mem ha hma, addr_of_mem hb hmb] at he
    have la := List.idxOf_lt_length_of_mem hma
    have lb := List.idxOf_lt_length_of_mem hmb
    have h1 : keys[keys.idxOf (some a)]? = some (some a) := by
      rw [List.getElem?_eq_getElem la, List.getElem_idxOf la]
    have h2 : keys[keys.idxOf (some b)]? = some (some b) := by
      rw [List.getElem?_eq_getElem lb, List.getElem_idxOf lb]
    rw [he] at h1
    exact Option.some.inj (Option.some.inj (h1.symm.trans h2))
  · rw [addr_of_mem ha hma, addr_of_not_mem hb hmb] at he
    have := List.idxOf_lt_length_of_mem hma
    omega
  · rw [addr_of_not_mem ha hma, addr_of_mem hb hmb] at he
    have := List.idxOf_lt_length_of_mem hmb
    omega
  · rw [addr_of_not_mem ha hma, addr_of_not_mem hb hmb] at he
    have he' : (others home keys).idxOf a = (others home keys).idxOf b := by omega
    have la := List.idxOf_lt_length_of_mem (mem_others.mpr ⟨ha, hma⟩)
    have lb := List.idxOf_lt_length_of_mem (mem_others.mpr ⟨hb, hmb⟩)
    have h1 : (others home keys)[(others home keys).idxOf a]? = some a := by
      rw [List.getElem?_eq_getElem la, List.getElem_idxOf la]
    have h2 : (others home keys)[(others home keys).idxOf b]? = some b := by
      rw [List.getElem?_eq_getElem lb, List.getElem_idxOf lb]
    rw [he'] at h1
    exact Option.some.inj (h1.symm.trans h2)

/-- A known object of `home` is at its place among the known ones. -/
theorem View.addr_known (v : View home keys) {i a : Nat} (h : keys[i]? = some (some a)) : addr home keys a = i := by
  have hm : some a ∈ keys := List.mem_of_getElem? h
  rw [addr_of_mem (v.inside a hm) hm]
  have lt := List.idxOf_lt_length_of_mem hm
  have hk : keys[keys.idxOf (some a)]? = some (some a) := by
    rw [List.getElem?_eq_getElem lt, List.getElem_idxOf lt]
  exact v.once _ i a hk h

namespace Refocus

private theorem olds_nodup (r : Refocus w home keys known news from_) : (Source.olds from_).Nodup := by
  have h := r.check
  simp only [Source.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

private theorem news_nodup (r : Refocus w home keys known news from_) : (Source.news from_).Nodup := by
  have h := r.check
  simp only [Source.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

private theorem olds_lt (r : Refocus w home keys known news from_) {k : Nat} (hk : k ∈ Source.olds from_) :
    k < keys.length := by
  have h := r.check
  simp only [Source.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2 k hk

private theorem news_lt (r : Refocus w home keys known news from_) {m : Nat} (hm : m ∈ Source.news from_) :
    m < news.length := by
  have h := r.check
  simp only [Source.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.2 m hm

private theorem fixed_old (r : Refocus w home keys known news from_) {i : Nat} (hi : i < w.heap.length) :
    from_[i]? = some (.old i) := by
  have h := r.check
  simp only [Source.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hf := h.2 i hi
  cases he : from_[i]? with
  | none => rw [he] at hf; cases hf
  | some s =>
    rw [he] at hf
    cases s with
    | old j =>
      simp only [beq_iff_eq] at hf
      rw [← hf]
    | new _ => cases hf
    | opened _ => cases hf

private theorem old_inj (r : Refocus w home keys known news from_) {i j k : Nat}
    (hi : from_[i]? = some (.old k)) (hj : from_[j]? = some (.old k)) : i = j :=
  filterMap_nodup_inj r.olds_nodup hi hj rfl rfl

private theorem new_inj (r : Refocus w home keys known news from_) {i j m : Nat}
    (hi : from_[i]? = some (.new m)) (hj : from_[j]? = some (.new m)) : i = j :=
  filterMap_nodup_inj r.news_nodup hi hj rfl rfl

private theorem opened_inj (r : Refocus w home keys known news from_) {i j a : Nat}
    (hi : from_[i]? = some (.opened a)) (hj : from_[j]? = some (.opened a)) : i = j :=
  filterMap_nodup_inj r.different hi hj rfl rfl

theorem next (r : Refocus w home keys known news from_) : View home (from_.map (Source.key keys)) := by
  refine ⟨r.view.positive, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, hk⟩ := List.mem_map.mp ha
    cases s with
    | old k =>
      simp only [Source.key] at hk
      cases hget : keys[k]? with
      | none => rw [hget] at hk; cases hk
      | some opt =>
        rw [hget] at hk
        cases opt with
        | none => cases hk
        | some b =>
          cases hk
          exact r.view.inside a (List.mem_of_getElem? hget)
    | new _ => cases hk
    | opened b =>
      cases hk
      exact (r.opened a (List.mem_filterMap.mpr ⟨.opened a, hs, rfl⟩)).1
  · intro i j a hi hj
    rw [List.getElem?_map] at hi hj
    cases hfi : from_[i]? with
    | none => rw [hfi] at hi; cases hi
    | some si =>
      cases hfj : from_[j]? with
      | none => rw [hfj] at hj; cases hj
      | some sj =>
        rw [hfi, Option.map_some, Option.some.injEq] at hi
        rw [hfj, Option.map_some, Option.some.injEq] at hj
        cases si with
        | new _ => cases hi
        | old ki =>
          simp only [Source.key] at hi
          cases hki : keys[ki]? with
          | none => rw [hki] at hi; cases hi
          | some opti =>
            rw [hki] at hi
            cases opti with
            | none => cases hi
            | some bi =>
              cases hi
              cases sj with
              | new _ => cases hj
              | old kj =>
                simp only [Source.key] at hj
                cases hkj : keys[kj]? with
                | none => rw [hkj] at hj; cases hj
                | some optj =>
                  rw [hkj] at hj
                  cases optj with
                  | none => cases hj
                  | some bj =>
                    cases hj
                    have hkeq := r.view.once ki kj a hki hkj
                    subst hkeq
                    exact r.old_inj hfi hfj
              | opened bj =>
                cases hj
                have hop := r.opened a (List.mem_filterMap.mpr ⟨.opened a, List.mem_of_getElem? hfj, rfl⟩)
                exact absurd (List.mem_of_getElem? hki) hop.2
        | opened bi =>
          cases hi
          cases sj with
          | new _ => cases hj
          | old kj =>
            simp only [Source.key] at hj
            cases hkj : keys[kj]? with
            | none => rw [hkj] at hj; cases hj
            | some optj =>
              rw [hkj] at hj
              cases optj with
              | none => cases hj
              | some bj =>
                cases hj
                have hop := r.opened a (List.mem_filterMap.mpr ⟨.opened a, List.mem_of_getElem? hfi, rfl⟩)
                exact absurd (List.mem_of_getElem? hkj) hop.2
          | opened bj =>
            cases hj
            exact r.opened_inj hfi hfj

private theorem to_inj (r : Refocus w home keys known news from_) :
    let p := placement home keys known news from_
    ∀ i j, (hi : i < p.to.size) → (hj : j < p.to.size) → p.to[i] = p.to[j] → i = j := by
  intro p i j hi hj he
  let keys' := from_.map (Source.key keys)
  let os := others home keys'
  have hp : p.to.size = from_.length + os.length := by simp [p, placement, os, keys']
  have get_left : ∀ (t : Nat) (ht : t < from_.length), p.to[t]'(by omega) = Source.place home keys from_[t] :=
    fun _ ht => placement_to_left _ ht
  have get_right : ∀ (t : Nat) (ht1 : from_.length ≤ t) (ht2 : t < p.to.size),
      p.to[t]'ht2 = addr home keys (os[t - from_.length]'(by omega)) :=
    fun _ ht1 ht2 => placement_to_right ht2 ht1
  have left_ne_right : ∀ (t : Nat) (ht : t < from_.length) (u : Nat) (hu : u < os.length),
      Source.place home keys from_[t] ≠ addr home keys os[u] := by
    intro t ht u hu eq
    have hos : os[u] < home.size ∧ some os[u] ∉ keys' := mem_others.mp (List.getElem_mem hu)
    cases hs : from_[t] with
    | old k =>
      rw [hs, Source.place] at eq
      have hkl : k < keys.length := r.olds_lt (List.mem_filterMap.mpr ⟨.old k, List.mem_of_getElem? (by rw [List.getElem?_eq_getElem ht, hs]), rfl⟩)
      by_cases hmem : some os[u] ∈ keys
      · rw [addr_of_mem hos.1 hmem] at eq
        have hlt := List.idxOf_lt_length_of_mem hmem
        have hget : keys[k]? = some (some os[u]) := by
          rw [List.getElem?_eq_getElem hkl]
          have := List.getElem_idxOf hlt
          simp only [← eq] at this
          exact congrArg some this
        have hmem' : some os[u] ∈ keys' := List.mem_map.mpr ⟨.old k, List.mem_of_getElem? (by rw [List.getElem?_eq_getElem ht, hs]), by simp [Source.key, hget]⟩
        exact hos.2 hmem'
      · rw [addr_of_not_mem hos.1 hmem] at eq
        omega
    | new m =>
      rw [hs, Source.place] at eq
      have := r.view.addr_lt os[u]
      omega
    | opened a =>
      rw [hs, Source.place] at eq
      have hop := r.opened a (List.mem_filterMap.mpr ⟨.opened a, List.mem_of_getElem? (by rw [List.getElem?_eq_getElem ht, hs]), rfl⟩)
      have haeq := addr_inj hop.1 hos.1 eq
      have hmem' : some os[u] ∈ keys' := List.mem_map.mpr ⟨.opened a, List.mem_of_getElem? (by rw [List.getElem?_eq_getElem ht, hs]), by simp [Source.key, haeq]⟩
      exact hos.2 hmem'
  by_cases hif : i < from_.length <;> by_cases hjf : j < from_.length
  · rw [get_left i hif, get_left j hjf] at he
    have hfi : from_[i]? = some from_[i] := List.getElem?_eq_getElem hif
    have hfj : from_[j]? = some from_[j] := List.getElem?_eq_getElem hjf
    cases hsi : from_[i] <;> cases hsj : from_[j]
    · rw [hsi, hsj, Source.place, Source.place] at he
      subst he
      exact r.old_inj (hsi ▸ hfi) (hsj ▸ hfj)
    · rw [hsi, hsj, Source.place, Source.place] at he
      have := r.olds_lt (List.mem_filterMap.mpr ⟨.old _, List.mem_of_getElem? (hsi ▸ hfi), rfl⟩)
      omega
    · rw [hsi, hsj, Source.place, Source.place] at he
      have hkl := r.olds_lt (List.mem_filterMap.mpr ⟨.old _, List.mem_of_getElem? (hsi ▸ hfi), rfl⟩)
      have hop := r.opened _ (List.mem_filterMap.mpr ⟨.opened _, List.mem_of_getElem? (hsj ▸ hfj), rfl⟩)
      rw [addr_of_not_mem hop.1 hop.2] at he
      omega
    · rw [hsi, hsj, Source.place, Source.place] at he
      have := r.olds_lt (List.mem_filterMap.mpr ⟨.old _, List.mem_of_getElem? (hsj ▸ hfj), rfl⟩)
      omega
    · rw [hsi, hsj, Source.place, Source.place] at he
      have he' : _ = _ := Nat.add_left_cancel he
      subst he'
      exact r.new_inj (hsi ▸ hfi) (hsj ▸ hfj)
    · rw [hsi, hsj, Source.place, Source.place] at he
      have hop := r.opened _ (List.mem_filterMap.mpr ⟨.opened _, List.mem_of_getElem? (hsj ▸ hfj), rfl⟩)
      rw [addr_of_not_mem hop.1 hop.2] at he
      have := List.idxOf_lt_length_of_mem (mem_others.mpr hop)
      omega
    · rw [hsi, hsj, Source.place, Source.place] at he
      have hkl := r.olds_lt (List.mem_filterMap.mpr ⟨.old _, List.mem_of_getElem? (hsj ▸ hfj), rfl⟩)
      have hop := r.opened _ (List.mem_filterMap.mpr ⟨.opened _, List.mem_of_getElem? (hsi ▸ hfi), rfl⟩)
      rw [addr_of_not_mem hop.1 hop.2] at he
      omega
    · rw [hsi, hsj, Source.place, Source.place] at he
      have hop := r.opened _ (List.mem_filterMap.mpr ⟨.opened _, List.mem_of_getElem? (hsi ▸ hfi), rfl⟩)
      rw [addr_of_not_mem hop.1 hop.2] at he
      have := List.idxOf_lt_length_of_mem (mem_others.mpr hop)
      omega
    · rw [hsi, hsj, Source.place, Source.place] at he
      have hopi := r.opened _ (List.mem_filterMap.mpr ⟨.opened _, List.mem_of_getElem? (hsi ▸ hfi), rfl⟩)
      have hopj := r.opened _ (List.mem_filterMap.mpr ⟨.opened _, List.mem_of_getElem? (hsj ▸ hfj), rfl⟩)
      have haeq := addr_inj hopi.1 hopj.1 he
      subst haeq
      exact r.opened_inj (hsi ▸ hfi) (hsj ▸ hfj)
  · rw [get_left i hif, get_right j (Nat.le_of_not_lt hjf) hj] at he
    exact absurd he (left_ne_right i hif (j - from_.length) (by omega))
  · rw [get_right i (Nat.le_of_not_lt hif) hi, get_left j hjf] at he
    exact absurd he.symm (left_ne_right j hjf (i - from_.length) (by omega))
  · rw [get_right i (Nat.le_of_not_lt hif) hi, get_right j (Nat.le_of_not_lt hjf) hj] at he
    have hi' : i - from_.length < os.length := by omega
    have hj' : j - from_.length < os.length := by omega
    have hai := (mem_others.mp (List.getElem_mem hi')).1
    have haj := (mem_others.mp (List.getElem_mem hj')).1
    have haeq := addr_inj hai haj he
    have hsub := nodup_getElem_inj (others_nodup (home := home) (keys := keys')) hi' hj' haeq
    omega

theorem good (r : Refocus w home keys known news from_) : (placement home keys known news from_).Good w := by
  let p := placement home keys known news from_
  change p.Good w
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [Placement.addr, dite_eq_left hi]
    have hbig : p.big.size = keys.length + (others home keys).length + news.length := by
      simp [p, placement, tail, r.length]; omega
    rw [hbig]
    by_cases hif : i < from_.length
    · have hto : p.to[i] = Source.place home keys from_[i] := placement_to_left hi hif
      rw [hto]
      have hfi : from_[i]? = some from_[i] := List.getElem?_eq_getElem hif
      cases hs : from_[i] with
      | old k =>
        rw [Source.place]
        have := r.olds_lt (List.mem_filterMap.mpr ⟨.old k, List.mem_of_getElem? (hs ▸ hfi), rfl⟩)
        omega
      | new m =>
        rw [Source.place]
        have := r.news_lt (List.mem_filterMap.mpr ⟨.new m, List.mem_of_getElem? (hs ▸ hfi), rfl⟩)
        omega
      | opened a =>
        rw [Source.place]
        have := r.view.addr_lt a
        omega
    · have hto : p.to[i] = addr home keys ((others home (from_.map (Source.key keys)))[i - from_.length]'(by simp [p, placement, Placement.n] at hi; omega)) :=
        placement_to_right hi (Nat.le_of_not_lt hif)
      rw [hto]
      exact Nat.lt_of_lt_of_le (r.view.addr_lt _) (Nat.le_add_right _ _)
  · intro i hi
    rw [Placement.addr, dite_eq_left hi]
    exact array_idxOf_of_inj r.to_inj hi
  · intro i hi
    have hfi := r.fixed_old hi
    have hif : i < from_.length := lt_of_getElem?_eq_some hfi
    have hin : i < p.n := by simp [p, placement, Placement.n]; omega
    rw [Placement.addr, dite_eq_left hin]
    have hto : p.to[i] = Source.place home keys from_[i] := placement_to_left hin hif
    rw [hto]
    rw [List.getElem?_eq_getElem hif, Option.some.injEq] at hfi
    rw [hfi, Source.place]

theorem addr_addr (r : Refocus w home keys known news from_) (a : Nat) :
    (placement home keys known news from_).addr (addr home (from_.map (Source.key keys)) a) = addr home keys a := by
  let p := placement home keys known news from_
  let keys' := from_.map (Source.key keys)
  change p.addr (addr home keys' a) = addr home keys a
  let a' := if a < home.size then a else 0
  have ha' : a' < home.size := by
    dsimp [a']; split
    · assumption
    · exact r.view.positive
  have h1 : addr home keys' a = addr home keys' a' := by simp [addr, a', ha']
  have h2 : addr home keys a = addr home keys a' := by simp [addr, a', ha']
  rw [h1, h2]
  by_cases hm : some a' ∈ keys'
  · rw [addr_of_mem ha' hm]
    let j := keys'.idxOf (some a')
    change p.addr j = _
    have hj : j < keys'.length := List.idxOf_lt_length_of_mem hm
    have hjf : j < from_.length := by simpa [keys'] using hj
    have hjn : j < p.n := by simp [p, placement, Placement.n]; omega
    have hkj : Source.key keys from_[j] = some a' := by
      rw [← List.getElem_map (f := Source.key keys)]
      exact List.getElem_idxOf hj
    rw [Placement.addr, dite_eq_left hjn]
    have hto : p.to[j] = Source.place home keys from_[j] := placement_to_left hjn hjf
    rw [hto]
    cases hs : from_[j] with
    | old k =>
      rw [hs, Source.key] at hkj
      rw [Source.place]
      cases hget : keys[k]? with
      | none => rw [hget] at hkj; cases hkj
      | some opt =>
        rw [hget] at hkj
        cases opt with
        | none => cases hkj
        | some b =>
          cases hkj
          exact (r.view.addr_known hget).symm
    | new _ => rw [hs] at hkj; cases hkj
    | opened b =>
      rw [hs, Source.key, Option.some.injEq] at hkj
      rw [Source.place, hkj]
  · rw [addr_of_not_mem ha' hm]
    let k := (others home keys').idxOf a'
    change p.addr (keys'.length + k) = _
    have hk : k < (others home keys').length := List.idxOf_lt_length_of_mem (mem_others.mpr ⟨ha', hm⟩)
    have hkl : keys'.length = from_.length := List.length_map _
    have hkn : keys'.length + k < p.n := by simp [p, placement, Placement.n, hkl]; omega
    rw [Placement.addr, dite_eq_left hkn]
    have hto : p.to[keys'.length + k] =
        addr home keys ((others home keys')[keys'.length + k - from_.length]'(by omega)) :=
      placement_to_right hkn (by omega)
    rw [hto]
    simp only [hkl, Nat.add_sub_cancel_left]
    exact congrArg (addr home keys) (List.getElem_idxOf hk)

theorem size (_r : Refocus w home keys known news from_) {next : List HeapObject} (h : next.length = from_.length) :
    (placement home keys known news from_).n ≤ Array.size (⟨next ++ tail home (from_.map (Source.key keys))⟩ : Heap) := by
  simp [placement, Placement.n, tail, h]

private theorem big_getElem?_other (r : Refocus w home keys known news from_) {a : Nat}
    (ha : a < home.size) (hm : some a ∉ keys) :
    (placement home keys known news from_).big[addr home keys a]? =
      some ((home[a]?.getD default).move (addr home keys)) := by
  rw [addr_of_not_mem ha hm]
  let k := (others home keys).idxOf a
  have hk : k < (others home keys).length := List.idxOf_lt_length_of_mem (mem_others.mpr ⟨ha, hm⟩)
  change (Array.mk (known ++ (tail home keys ++ news)))[keys.length + k]? = _
  rw [mk_getElem?, ← r.length, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa [tail] using hk)]
  simp only [tail, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]
  rw [List.getElem_idxOf hk]

/-- The heap of the next state, put in its place, is the heap of this one. -/
theorem heap (r : Refocus w home keys known news from_) {next : List HeapObject}
    (h : next.map (HeapObject.move (placement home keys known news from_).addr) = from_.map (Source.object home keys known news)) :
    (placement home keys known news from_).heap ⟨next ++ tail home (from_.map (Source.key keys))⟩ = ⟨known ++ (tail home keys ++ news)⟩ := by
  let p := placement home keys known news from_
  let keys' := from_.map (Source.key keys)
  let hsmall : Heap := ⟨next ++ tail home keys'⟩
  change p.heap hsmall = p.big
  have hlen : next.length = from_.length := by
    have := congrArg List.length h
    simpa using this
  have hsz : p.n = hsmall.size := by simp [p, placement, Placement.n, hsmall, tail, hlen, keys']
  have hn : p.n ≤ hsmall.size := Nat.le_of_eq hsz
  apply Placement.heap_ext (p := p)
  · intro i
    rw [r.good.getElem? hn i]
    by_cases hin : i < p.n
    · by_cases hif : i < from_.length
      · have hsi : hsmall[i]? = next[i]? := by
          rw [show hsmall = Array.mk (next ++ tail home keys') from rfl, mk_getElem?,
            List.getElem?_append_left (by omega)]
        rw [hsi, ← List.getElem?_map, h, List.getElem?_map, List.getElem?_eq_getElem hif, Option.map_some]
        rw [Placement.addr, dite_eq_left hin]
        have hto : p.to[i] = Source.place home keys from_[i] := placement_to_left hin hif
        rw [hto]
        have hfi : from_[i]? = some from_[i] := List.getElem?_eq_getElem hif
        cases hs : from_[i] with
        | old k =>
          rw [Source.object, Source.place]
          have hkl : k < keys.length := r.olds_lt (List.mem_filterMap.mpr ⟨.old k, List.mem_of_getElem? (hs ▸ hfi), rfl⟩)
          have hkn : k < known.length := r.length ▸ hkl
          change some (known[k]?.getD default) = (Array.mk (known ++ (tail home keys ++ news)))[k]?
          rw [mk_getElem?, List.getElem?_append_left hkn, List.getElem?_eq_getElem hkn]
          rfl
        | new m =>
          rw [Source.object, Source.place]
          have hml : m < news.length := r.news_lt (List.mem_filterMap.mpr ⟨.new m, List.mem_of_getElem? (hs ▸ hfi), rfl⟩)
          change some (news[m]?.getD default) = (Array.mk (known ++ (tail home keys ++ news)))[keys.length + (others home keys).length + m]?
          rw [mk_getElem?, Nat.add_assoc, ← r.length, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            show (others home keys).length = (tail home keys).length by simp [tail],
            List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.getElem?_eq_getElem hml]
          rfl
        | opened a =>
          rw [Source.object, Source.place]
          have hop := r.opened a (List.mem_filterMap.mpr ⟨.opened a, List.mem_of_getElem? (hs ▸ hfi), rfl⟩)
          exact (r.big_getElem?_other hop.1 hop.2).symm
      · have hj : i - from_.length < (others home keys').length := by
          dsimp only [keys']
          simp [p, placement, Placement.n] at hin; omega
        let a := (others home keys')[i - from_.length]
        have ha : a < home.size ∧ some a ∉ keys' := mem_others.mp (List.getElem_mem hj)
        have hsi : hsmall[i]? = some ((home[a]?.getD default).move (addr home keys')) := by
          rw [show hsmall = Array.mk (next ++ tail home keys') from rfl, mk_getElem?,
            List.getElem?_append_right (by omega), hlen]
          simp [tail, List.getElem?_eq_getElem hj, a]
        have hcomp : p.addr ∘ addr home keys' = addr home keys := funext r.addr_addr
        rw [hsi, Option.map_some, HeapObject.move_move, hcomp]
        rw [Placement.addr, dite_eq_left hin]
        have hto : p.to[i] = addr home keys a := placement_to_right hin (Nat.le_of_not_lt hif)
        rw [hto]
        by_cases hm : some a ∈ keys
        · rw [addr_of_mem ha.1 hm]
          let k := keys.idxOf (some a)
          change _ = p.big[k]?
          have hkl : k < keys.length := List.idxOf_lt_length_of_mem hm
          have hget : keys[k]? = some (some a) := by
            rw [List.getElem?_eq_getElem hkl, List.getElem_idxOf hkl]
          have hnotold : k ∉ Source.olds from_ := by
            intro hmem
            obtain ⟨s, hs, hso⟩ := List.mem_filterMap.mp hmem
            cases s with
            | old k' =>
              cases hso
              exact ha.2 (List.mem_map.mpr ⟨.old k, hs, by simp [Source.key, hget]⟩)
            | new _ => cases hso
            | opened _ => cases hso
          have hcl := r.closed k a hget hnotold
          change some ((home[a]?.getD default).move (addr home keys)) = (Array.mk (known ++ (tail home keys ++ news)))[k]?
          rw [mk_getElem? (known ++ (tail home keys ++ news)), List.getElem?_append_left (r.length ▸ hkl), hcl,
            Array.getElem?_eq_getElem ha.1, Option.map_some]
          rfl
        · exact (r.big_getElem?_other ha.1 hm).symm
    · rw [Array.getElem?_eq_none (by omega), Option.map_none]
      rw [Placement.addr, dite_eq_right hin]
      exact (Array.getElem?_eq_none (Nat.le_add_right _ _)).symm
  · intro b hb hg
    exact Placement.garbage p hsmall hb hg

/-- The new object `k`, at the place `j` of the next state, was made when the heap had the size `n`. -/
theorem newAddress (r : Refocus w home keys known news from_) {T : List HeapObject} (hT : T = tail home keys) {j k n : Nat}
    (hj : from_[j]? = some (.new k)) (hn : n = T.length + known.length + k) :
    (placement home keys known news from_).addr j = n := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hj
  have hin : j < (placement home keys known news from_).n := by
    simp only [Placement.n, placement, List.size_toArray, List.length_append, List.length_map]; omega
  rw [Placement.addr, dite_eq_left hin, placement_to_left hin hlt, he, Source.place, hn, hT, r.length]
  simp only [tail, List.length_map]
  omega

end Refocus

/-! ## The cells of an array whose elements have objects -/

/-- The coding `C g` stores references to objects at the addresses that `g` gives. Moving the objects changes only `g`. -/
theorem move_fill {E : Type} {C : (Nat → Nat) → Coding E} {f g g' : Nat → Nat} (h : ∀ a, f (g a) = g' a)
    (size : (C g).size = (C g').size) (bytes : (C g).bytes = (C g').bytes)
    (refs : ∀ f g, (fun x => ((C g).refs x).map fun b => (b.1, b.2.move f)) = (C fun a => f (g a)).refs)
    (c : Cells) (off : Nat) (xs : Array E) :
    ((C g).fill (c.move g) off xs).move f = (C g').fill (c.move g') off xs := by
  have heq : (fun a => f (g a)) = g' := funext h
  have write (m : IdMap Val) (base : Nat) (bs : List (Nat × Val)) :
      (writeBytes m base bs).map (Val.move f) =
        writeBytes (m.map (Val.move f)) base (bs.map fun b => (b.1, b.2.move f)) := by
    induction bs generalizing m with
    | nil => rfl
    | cons b bs ih =>
      change (writeBytes (m.insert (base + b.1) b.2) base bs).map (Val.move f) =
        writeBytes ((m.map (Val.move f)).insert (base + b.1) (b.2.move f)) base (bs.map _)
      rw [ih, IdMap.map_insert]
  have fillFrom (l : List E) (off : Nat) (c0 : Cells) :
      ((C g).fillFrom off l c0).move f = (C g').fillFrom off l (c0.move f) := by
    induction l generalizing off c0 with
    | nil => rfl
    | cons x xs ih =>
      rw [Coding.fillFrom, Coding.fillFrom, ih]
      have hx : ((C g).refs x).map (fun b => (b.1, b.2.move f)) = (C g').refs x := by
        rw [← heq]
        exact congrFun (refs f g) x
      simp only [Coding.put, Coding.write, Cells.move, write, hx, size, bytes]
  rw [Coding.fill, Coding.fill, fillFrom, Cells.move_move]
  exact congrArg (fun k => (C g').fillFrom off xs.toList (c.move k)) heq

end J2L.Import.Inner
