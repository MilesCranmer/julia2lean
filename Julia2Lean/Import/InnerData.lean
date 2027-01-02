import Julia2Lean.Import.Inner
import Julia2Lean.Import.PlaceVector

/-!
# Elements that have objects, as the machine stores them

A `RawArray` is a vector among the objects of an argument: where its two objects are in `home`, its elements, and what else its
memory holds. A `RawObject` is a mutable struct. `Good` says that `home` has these objects. A run knows one fact about all
elements of an array, and uses it for the element that the program reads.
-/

namespace J2L.Import

/-- A vector that is one of the objects of an argument. -/
structure RawArray (E : Type) where
  at_ : Nat
  memory : Nat
  first : Nat
  length : Nat
  cells : Cells
  elems : Array E

instance {E : Type} : Inhabited (RawArray E) := ⟨⟨0, 0, 0, 0, {}, #[]⟩⟩

/-- A mutable struct that is one of the objects of an argument. -/
structure RawObject (E : Type) where
  at_ : Nat
  fields : E

instance {E : Type} [Inhabited E] : Inhabited (RawObject E) := ⟨⟨0, default⟩⟩

/-- How `home` holds the vector `r`, whose elements satisfy `good`. None of its objects is below `lo`. -/
structure RawArray.Good (w : World) (α : Type) [JuliaVector w α] {E : Type} (C : Coding E) (l : Layout) (st : ElementStorage) (z : Bool)
    (good : E → Prop) (lo : Nat) (home : Heap) (r : RawArray E) : Prop where
  object : home[r.at_]? = some (arrayObject w α r.memory ⟨C.size, r.first⟩ (.vector (sizeBits r.elems)))
  cells : home[r.memory]? = some (arrayMemory w α r.memory st z (count r.length) (C.fill r.cells r.first r.elems))
  room : r.first + r.elems.size ≤ r.length
  small : C.size * r.length ≤ 2 ^ 41
  fit : Cells.Fit C.size l r.cells
  own : lo ≤ r.at_
  ownMemory : lo ≤ r.memory
  elems : ∀ i (h : i < r.elems.size), good r.elems[i]

structure RawObject.Good (t : JType) {E : Type} (vals : E → List Val) (good : E → Prop) (lo : Nat) (home : Heap) (r : RawObject E) : Prop where
  object : home[r.at_]? = some { ty := t, fields := ((vals r.fields).map some).toArray }
  own : lo ≤ r.at_
  fields : good r.fields

theorem good_elem {E : Type} [Inhabited E] {good : E → Prop} {xs : Array E} (h : ∀ i (h : i < xs.size), good xs[i]) {i : Nat}
    (hi : i < xs.size) : good (elem xs i) := by
  have e : elem xs i = xs[i] := by simp [elem, hi]
  exact e ▸ h i hi

section
variable {w : World} {α E : Type} [JuliaType w α] [JuliaVector w α] {C : Coding E} {l : Layout} {val : E → Val} {st : ElementStorage}
  {z : Bool} {good : E → Prop} {lo : Nat} {home : Heap}

/-- A vector in memory, as the machine has it. -/
theorem encodedArray (S : C.Stores w l val) (load : E → α)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (hl : ∀ x v, related w lo home x v → ∃ e, v = val e ∧ load e = x ∧ good e) (x : Array α) :
    ∀ v, ArrayIn w lo home x v → ∃ r : RawArray E, v = .obj r.at_ ∧ r.elems.map load = x ∧ r.Good w α C l st z good lo home := by
  rintro v ⟨a, m, st', size, l', z', first, length, c, hs', stored', _, room, small, fit, rfl, own, ownMemory, object, cells, hx⟩
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ : st = st' ∧ z = z' := by
    injection hs' with hs'; injection hs' with h₁ h₂; exact ⟨h₁, h₂⟩
  obtain ⟨rfl, rfl⟩ : C.size = size ∧ l = l' := stored.unique stored'
  obtain ⟨xs, rfl, hfill, hgood⟩ := Coding.elementsWith S load hl fit hx
  refine ⟨⟨a, m, first, length, c, xs⟩, rfl, rfl, ?_, ?_, by simpa using room, small, fit, own, ownMemory, hgood⟩
  · rw [object]; simp [sizeBits]
  · change home[m]? = some (arrayMemory w α m st z length (C.fill c first xs))
    rw [← hfill]; exact cells

/-- A mutable struct in memory, as the machine has it. -/
theorem encodedObject {t : JType} {rs : List (Val → Prop)} {vals : E → List Val} {R : E → Prop} {load : E → α} {x : α}
    (h : ∀ vs, Fields rs vs → ∃ e, vs = vals e ∧ R e) (hx : ∀ e, R e → load e = x) (hg : ∀ e, R e → good e) :
    ∀ v, ObjectIn lo home t rs v → ∃ r : RawObject E, v = .obj r.at_ ∧ load r.fields = x ∧ r.Good t vals good lo home := by
  rintro v ⟨a, vs, rfl, own, object, hv⟩
  obtain ⟨e, rfl, he⟩ := h vs hv
  exact ⟨⟨a, e⟩, rfl, hx e he, object, own, hg e he⟩

/-- An immutable struct with objects in its fields, as the machine has it. -/
theorem encodedInner {t : JType} {rs : List (Val → Prop)} {vals : E → List Val} {R : E → Prop} {load : E → α} {x : α}
    (h : ∀ vs, Fields rs vs → ∃ e, vs = vals e ∧ R e) (hx : ∀ e, R e → load e = x) (hg : ∀ e, R e → good e) :
    ∀ v, StructOf t rs v → ∃ e : E, v = .struct_ t (vals e) ∧ load e = x ∧ good e := by
  rintro v ⟨vs, rfl, hv⟩
  obtain ⟨e, rfl, he⟩ := h vs hv
  exact ⟨e, rfl, hx e he, hg e he⟩

/-- A value without objects. -/
theorem encodedPlain {R : α → Val → Prop} {load : E → α} {x : α} (h : ∀ v, R x v → ∃ e, v = val e ∧ load e = x) :
    ∀ v, R x v → ∃ e, v = val e ∧ load e = x ∧ True := by
  intro v hv
  obtain ⟨e, he, hx⟩ := h v hv
  exact ⟨e, he, hx, trivial⟩

/-- A claim about every array that a call can get, where the elements have objects. `home` is the memory in front of it. -/
theorem allPlacedInner {rel : Nat → Heap → α → Val → Prop} (inner : JuliaVector.inner w (α := α) = some rel)
    {good : Nat → Heap → E → Prop} (S : C.Stores w l val) (load : E → α)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (hl : ∀ lo home x v, rel lo home x v → ∃ e, v = val e ∧ load e = x ∧ good lo home e) {before : Heap}
    {P : Array α → Val → Heap → Prop}
    (h : ∀ (home : Heap) (xs : Array E) (c : Cells) (first length : Nat), Beyond before home → first + (xs.map load).size ≤ length →
      C.size * length ≤ 2 ^ 41 → Cells.Fit C.size l c → Cells.Inside home (C.fill c first xs) → (∀ i (h : i < xs.size), good before.size home xs[i]) →
      P (xs.map load) (.obj home.size) (withVector w α C st z home (sizeBits (xs.map load)) xs c first length)) :
    ∀ x v after, PlacedVector w x before v after → P x v after := by
  intro x v after hp
  rw [PlacedVector, PlacedArray, inner] at hp
  obtain ⟨home, beyond, st', size, l', z', first, length, c, hs', stored', _, room, small, fit, inside, rfl, rfl, hx⟩ := hp
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ : st = st' ∧ z = z' := by
    injection hs' with hs'; injection hs' with h₁ h₂; exact ⟨h₁, h₂⟩
  obtain ⟨rfl, rfl⟩ : C.size = size ∧ l = l' := stored.unique stored'
  obtain ⟨xs, rfl, hfill, hgood⟩ := Coding.elementsWith S load (hl before.size home) fit hx
  have := h home xs c first length beyond room small fit (hfill ▸ inside) hgood
  unfold withVector withArray at this
  rw [← hfill] at this
  exact this

end

/-! ## Opening an element

`g` gives the addresses before its objects are known one by one, `g'` those afterwards, and `f` leads from these to those. -/

section
variable {w : World} {α E : Type} [JuliaVector w α] {C : (Nat → Nat) → Coding E} {l : Layout} {st : ElementStorage} {z : Bool}
  {good : E → Prop} {lo : Nat} {home : Heap} {r : RawArray E} {f g g' : Nat → Nat} {j : Nat}

theorem move_arrayMemory (f : Nat → Nat) (w : World) (α : Type) [JuliaVector w α] (m : Nat) (st : ElementStorage) (z : Bool) (n : Nat) (c : Cells) :
    (arrayMemory w α m st z n c).move f = arrayMemory w α (f m) st z n (c.move f) := by
  simp only [arrayMemory, HeapObject.move, MemoryData.move, Option.map_some, Option.map_none, map_pair, Val.move_intVal, ← ptrVal_move,
    Pointer.object, Pointer.move, Allocation.move]

theorem RawArray.Good.open (h : r.Good w α (C id) l st z good lo home) (hf : (fun a => f (g' a)) = g) (hj : g' r.memory = j) :
    (arrayObject w α j ⟨(C id).size, r.first⟩ (.vector (sizeBits r.elems))).move f = (home[r.at_]?.getD default).move g := by
  rw [h.object, Option.getD_some, move_arrayObject, move_arrayObject, ← hj, ← hf]

/-- The memory of numbers. -/
theorem RawArray.Good.openPlain {C : Coding E} (h : r.Good w α C l st z good lo home) (hf : (fun a => f (g' a)) = g) (hj : g' r.memory = j)
    (plain : ∀ f : Nat → Nat, (C.fill r.cells r.first r.elems).move f = C.fill r.cells r.first r.elems) :
    (arrayMemory w α j st z (count r.length) (C.fill r.cells r.first r.elems)).move f = (home[r.memory]?.getD default).move g := by
  rw [h.cells, Option.getD_some, move_arrayMemory, move_arrayMemory, plain, plain, ← hj, ← hf]

/-- The memory of elements that can have references. -/
theorem RawArray.Good.openCells (h : r.Good w α (C id) l st z good lo home) (hf : (fun a => f (g' a)) = g) (hj : g' r.memory = j)
    (size : ∀ g, (C g).size = (C id).size) (bytes : ∀ g, (C g).bytes = (C id).bytes)
    (refs : ∀ f g, (fun x => ((C g).refs x).map fun b => (b.1, b.2.move f)) = (C fun a => f (g a)).refs) :
    (arrayMemory w α j st z (count r.length) ((C g').fill (r.cells.move g') r.first r.elems)).move f =
      (home[r.memory]?.getD default).move g := by
  have h₁ := Inner.move_fill (C := C) (f := f) (g := g') (g' := g) (fun a => congrFun hf a) ((size g').trans (size g).symm)
    ((bytes g').trans (bytes g).symm) refs r.cells r.first r.elems
  have h₂ := Inner.move_fill (C := C) (f := g) (g := id) (g' := g) (fun _ => rfl) (size g).symm (bytes g).symm refs r.cells r.first r.elems
  have same : r.cells.move id = r.cells := by
    simp [Cells.move, show Val.move id = id from funext Val.move_id]
  rw [same] at h₂
  rw [h.cells, Option.getD_some, move_arrayMemory, move_arrayMemory, h₁, h₂, ← hj, ← hf]

theorem RawObject.Good.open {t : JType} {vals : (Nat → Nat) → E → List Val} {r : RawObject E}
    (h : r.Good t (vals id) good lo home) (hf : (fun a => f (g' a)) = g)
    (moved : ∀ f g e, (vals g e).map (Val.move f) = vals (fun a => f (g a)) e) :
    HeapObject.move f { ty := t, fields := ((vals g' r.fields).map some).toArray } = (home[r.at_]?.getD default).move g := by
  have move (f : Nat → Nat) (vs : List Val) : HeapObject.move f { ty := t, fields := (vs.map some).toArray } =
      { ty := t, fields := ((vs.map (Val.move f)).map some).toArray } := by
    simp [HeapObject.move, List.map_toArray, List.map_map, Function.comp_def]
  rw [h.object, Option.getD_some, move, move, moved, moved, hf]; rfl

/-- The memory of an argument with its elements, at the start of a run. -/
theorem start_memory {c : Cells} {first n : Nat} {xs : Array E} (inside : Cells.Inside home ((C id).fill c first xs))
    (hf : ∀ a, a < home.size → f (g a) = a)
    (size : ∀ g, (C g).size = (C id).size) (bytes : ∀ g, (C g).bytes = (C id).bytes)
    (refs : ∀ f g, (fun x => ((C g).refs x).map fun b => (b.1, b.2.move f)) = (C fun a => f (g a)).refs) :
    (arrayMemory w α j st z n ((C g).fill (c.move g) first xs)).move f = arrayMemory w α (f j) st z n ((C id).fill c first xs) := by
  have h := Inner.move_fill (C := C) (f := g) (g := id) (g' := g) (fun _ => rfl) (size g).symm (bytes g).symm refs c first xs
  have same : c.move id = c := by
    simp [Cells.move, show Val.move id = id from funext Val.move_id]
  rw [same] at h
  rw [move_arrayMemory, ← h, Cells.move_move, inside (f ∘ g) hf]

/-- The two objects of a vector are different. -/
theorem RawArray.Good.different {C : Coding E} (h : r.Good w α C l st z good lo home) : r.at_ ≠ r.memory := by
  intro e
  have := congrArg HeapObject.memory (Option.some.inj (h.object.symm.trans (e ▸ h.cells)))
  cases this

theorem RawArray.Good.inside {C : Coding E} (h : r.Good w α C l st z good lo home) : r.at_ < home.size ∧ r.memory < home.size :=
  ⟨(Array.getElem?_eq_some_iff.mp h.object).1, (Array.getElem?_eq_some_iff.mp h.cells).1⟩

theorem RawObject.Good.inside {t : JType} {vals : E → List Val} {r : RawObject E} (h : r.Good t vals good lo home) : r.at_ < home.size :=
  (Array.getElem?_eq_some_iff.mp h.object).1

end

namespace Inner

/-- The keys at the start of a run: the objects before the argument, followed by the arguments' own objects (which have no key). -/
def startKeys (n k : Nat) : List (Option Nat) := (List.range n).map some ++ List.replicate k none

/-- The placement of the initial state into the memory with `home` followed by `objects`. -/
def startPlacement (home : Heap) (n : Nat) (objects : List HeapObject) : Placement where
  big := ⟨home.toList ++ objects⟩
  to := ⟨List.range n ++ List.range' home.size objects.length ++ others home (startKeys n objects.length)⟩

/-- Requirements for the start of a run whose elements have objects in `home`. -/
structure Start (w : World) (before home : Heap) (n : Nat) : Prop where
  beyond : Beyond before home
  size : before.size = n
  session : w.heap.length ≤ n

namespace Start

private theorem mem_startKeys {n k a : Nat} : some a ∈ startKeys n k ↔ a < n := by
  simp only [startKeys, List.mem_append, List.mem_map, List.mem_range, List.mem_replicate, Option.some.injEq]
  constructor
  · rintro (⟨b, hb, rfl⟩ | ⟨_, h⟩)
    · exact hb
    · cases h
  · intro h
    exact Or.inl ⟨a, h, rfl⟩

private theorem getElem?_startKeys_some {n k i a : Nat} (h : (startKeys n k)[i]? = some (some a)) : i < n ∧ i = a := by
  by_cases hi : i < n
  · rw [startKeys, List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_range hi] at h
    exact ⟨hi, Option.some.inj (Option.some.inj h)⟩
  · rw [startKeys, List.getElem?_append_right (by simp; omega), List.getElem?_replicate] at h
    split at h <;> cases h

private theorem mem_others_startKeys {home : Heap} {n k a : Nat} :
    a ∈ others home (startKeys n k) ↔ n ≤ a ∧ a < home.size := by
  simp [others, mem_startKeys]
  omega

private theorem to_left {home : Heap} {n : Nat} {objects : List HeapObject} {i : Nat}
    (hi : i < (startPlacement home n objects).n) (h : i < n) :
    (startPlacement home n objects).to[i]'hi = i := by
  have h1 : i < (List.range n ++ List.range' home.size objects.length).length := by simp; omega
  exact (List.getElem_append_left h1).trans
    ((List.getElem_append_left (by simp [h])).trans (List.getElem_range (by simp [h])))

private theorem to_mid {home : Heap} {n : Nat} {objects : List HeapObject} {i : Nat}
    (hi : i < (startPlacement home n objects).n) (hlo : n ≤ i) (hhi : i < n + objects.length) :
    (startPlacement home n objects).to[i]'hi = home.size + (i - n) := by
  have h1 : i < (List.range n ++ List.range' home.size objects.length).length := by simp; omega
  have h2 : (List.range n).length ≤ i := by simp [hlo]
  have h3 : (List.range n ++ List.range' home.size objects.length ++ others home (startKeys n objects.length))[i]'hi =
      (List.range' home.size objects.length)[i - (List.range n).length]'(by simp; omega) :=
    (List.getElem_append_left h1).trans (List.getElem_append_right h2)
  exact h3.trans (by simp [List.getElem_range'])

private theorem to_right {home : Heap} {n : Nat} {objects : List HeapObject} {i : Nat}
    (hi : i < (startPlacement home n objects).n) (hlo : n + objects.length ≤ i) :
    (startPlacement home n objects).to[i]'hi =
      (others home (startKeys n objects.length))[i - (n + objects.length)]'(by simp [startPlacement, Placement.n] at hi; omega) := by
  have h1 : (List.range n ++ List.range' home.size objects.length).length ≤ i := by simp [hlo]
  have h2 : (List.range n ++ List.range' home.size objects.length ++ others home (startKeys n objects.length))[i]'hi =
      (others home (startKeys n objects.length))[i - (List.range n ++ List.range' home.size objects.length).length]'(by simp [startPlacement, Placement.n] at hi; simp; omega) :=
    List.getElem_append_right h1
  simp only [List.length_append, List.length_range, List.length_range'] at h2
  exact h2

private theorem nodup_getElem_inj {α : Type} {xs : List α} (h : xs.Nodup) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (he : xs[i] = xs[j]) : i = j := by
  have hp := List.pairwise_iff_getElem.mp h
  by_cases hlt : i < j
  · exact absurd he (hp i j hi hj hlt)
  · by_cases hgt : j < i
    · exact absurd he.symm (hp j i hj hi hgt)
    · omega

private theorem array_idxOf_of_nodup {xs : List Nat} (h : xs.Nodup) {i : Nat} (hi : i < xs.length) :
    (Array.mk xs).idxOf xs[i] = i := by
  have mem : xs[i] ∈ Array.mk xs := Array.mem_of_getElem rfl
  have lt : (Array.mk xs).idxOf xs[i] < (Array.mk xs).size := Array.idxOf_lt_size_iff.mpr mem
  apply nodup_getElem_inj h (by simpa using lt) hi
  change xs[(Array.mk xs).idxOf xs[i]] = xs[i]
  have hidx : (Array.mk xs).idxOf xs[i] = xs.idxOf xs[i] := List.idxOf_toArray
  simp only [hidx]
  exact List.getElem_idxOf (by simpa [hidx] using lt)

/-- No object from `n` onward is among the start keys. -/
theorem apart {n a k : Nat} (lo : n ≤ a) : some a ∉ startKeys n k := by
  rw [mem_startKeys]
  omega

variable {w : World} {before home : Heap} {n : Nat} {objects : List HeapObject}

theorem view (s : Start w before home n) : View home (startKeys n objects.length) := by
  refine ⟨s.beyond.positive, ?_, ?_⟩
  · intro a ha
    rw [mem_startKeys] at ha
    have := s.beyond.size
    have := s.size
    omega
  · intro i j a hi hj
    have h1 := getElem?_startKeys_some hi
    have h2 := getElem?_startKeys_some hj
    omega

theorem good (s : Start w before home n) : (startPlacement home n objects).Good w := by
  let p := startPlacement home n objects
  let keys := startKeys n objects.length
  let l := List.range n ++ List.range' home.size objects.length ++ others home keys
  change p.Good w
  have hle : n ≤ home.size := s.size ▸ s.beyond.size
  have hnodup : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, List.Pairwise.filter _ List.nodup_range, ?_⟩
    · rw [List.nodup_append]
      refine ⟨List.nodup_range, List.nodup_range', ?_⟩
      intro a ha b hb eq
      rw [List.mem_range] at ha
      rw [List.mem_range'_1] at hb
      omega
    · intro a ha b hb eq
      rw [mem_others_startKeys] at hb
      simp only [List.mem_append, List.mem_range, List.mem_range'_1] at ha
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [Placement.addr, dite_eq_left hi]
    have hmem : l[i] ∈ List.range n ++ List.range' home.size objects.length ++ others home (startKeys n objects.length) :=
      List.getElem_mem hi
    have hbig : p.big.size = home.size + objects.length := by simp [p, startPlacement]
    rw [hbig]
    change l[i] < home.size + objects.length
    simp only [List.mem_append, List.mem_range, List.mem_range'_1, mem_others_startKeys] at hmem
    omega
  · intro i hi
    rw [Placement.addr, dite_eq_left hi]
    exact array_idxOf_of_nodup hnodup hi
  · intro i hi
    have hin : i < n := Nat.lt_of_lt_of_le hi s.session
    have hip : i < p.n := by simp [p, startPlacement, Placement.n]; omega
    rw [Placement.addr, dite_eq_left hip]
    exact to_left hip hin

theorem addr_addr (s : Start w before home n) {a : Nat} (h : a < home.size) :
    (startPlacement home n objects).addr (addr home (startKeys n objects.length) a) = a := by
  let p := startPlacement home n objects
  let keys := startKeys n objects.length
  change p.addr (addr home keys a) = a
  by_cases ha : a < n
  · have hget : keys[a]? = some (some a) := by
      rw [show keys = (List.range n).map some ++ List.replicate objects.length none from rfl,
        List.getElem?_append_left (by simp [ha]), List.getElem?_map, List.getElem?_range ha]
      rfl
    have had : addr home keys a = a := (s.view (objects := objects)).addr_known hget
    rw [had]
    have hap : a < p.n := by simp [p, startPlacement, Placement.n]; omega
    rw [Placement.addr, dite_eq_left hap]
    exact to_left hap ha
  · have hnot : some a ∉ keys := apart (Nat.le_of_not_lt ha)
    have had : addr home keys a = keys.length + (others home keys).idxOf a := by simp [addr, h, hnot]
    rw [had]
    let k := (others home keys).idxOf a
    have hk : k < (others home keys).length := List.idxOf_lt_length_of_mem (mem_others_startKeys.mpr ⟨Nat.le_of_not_lt ha, h⟩)
    have hkl : keys.length = n + objects.length := by simp [keys, startKeys]
    have hkp : keys.length + k < p.n := by
      simp [p, startPlacement, Placement.n, hkl]
      dsimp only [keys] at hk
      omega
    rw [Placement.addr, dite_eq_left hkp]
    have hto : p.to[keys.length + k] = (others home keys)[keys.length + k - (n + objects.length)]'(by omega) :=
      to_right hkp (by omega)
    rw [hto]
    simp only [hkl, Nat.add_sub_cancel_left]
    exact List.getElem_idxOf hk

theorem fits (s : Start w before home n) {known next : List HeapObject} {T : List HeapObject}
    (hT : T = tail home (startKeys n objects.length)) (hk : known.length = n) (h : next.length = objects.length) :
    (startPlacement home n objects).n ≤ Array.size (⟨known ++ (next ++ T)⟩ : Heap) := by
  have _ := s
  simp [startPlacement, Placement.n, hT, tail, hk, h]

theorem heap (s : Start w before home n) {known next : List HeapObject} {T : List HeapObject}
    (hT : T = tail home (startKeys n objects.length)) (hk : known = before.toList)
    (h₀ : known.map (HeapObject.move (startPlacement home n objects).addr) = known)
    (h : next.map (HeapObject.move (startPlacement home n objects).addr) = objects) :
    (startPlacement home n objects).heap ⟨known ++ (next ++ T)⟩ = ⟨home.toList ++ objects⟩ := by
  let p := startPlacement home n objects
  let keys := startKeys n objects.length
  let hsmall : Heap := ⟨known ++ (next ++ T)⟩
  change p.heap hsmall = p.big
  have hklen : known.length = n := by rw [hk, Array.length_toList, s.size]
  have hnextlen : next.length = objects.length := by
    have := congrArg List.length h
    simpa using this
  have hsz : p.n = hsmall.size := by
    simp [p, startPlacement, Placement.n, hsmall, hT, tail, hklen, hnextlen]
  have hn : p.n ≤ hsmall.size := Nat.le_of_eq hsz
  apply Placement.heap_ext (p := p)
  · intro i
    rw [(s.good (objects := objects)).getElem? hn i]
    by_cases hin : i < p.n
    · by_cases hi1 : i < n
      · have hsi : hsmall[i]? = known[i]? := by
          change (known ++ (next ++ T)).toArray[i]? = known[i]?
          rw [List.getElem?_toArray, List.getElem?_append_left (by omega)]
        rw [hsi, ← List.getElem?_map, h₀]
        rw [Placement.addr, dite_eq_left hin]
        have hto : p.to[i] = i := to_left hin hi1
        rw [hto]
        have hib : i < before.size := s.size.symm ▸ hi1
        have hih : i < home.size := Nat.lt_of_lt_of_le hib s.beyond.size
        have hhome : (home.toList ++ objects).toArray[i]? = home[i]? := by
          rw [List.getElem?_toArray, List.getElem?_append_left (by simpa using hih)]
          exact List.getElem?_toArray.symm
        change known[i]? = (home.toList ++ objects).toArray[i]?
        rw [hhome, s.beyond.same i hib, hk]
        exact List.getElem?_toArray.symm
      · by_cases hi2 : i < n + objects.length
        · have hsi : hsmall[i]? = next[i - n]? := by
            change (known ++ (next ++ T)).toArray[i]? = next[i - n]?
            rw [List.getElem?_toArray, List.getElem?_append_right (by omega), hklen,
              List.getElem?_append_left (by omega)]
          rw [hsi, ← List.getElem?_map, h]
          rw [Placement.addr, dite_eq_left hin]
          have hto : p.to[i] = home.size + (i - n) := to_mid hin (Nat.le_of_not_lt hi1) hi2
          rw [hto]
          change objects[i - n]? = (home.toList ++ objects).toArray[home.size + (i - n)]?
          rw [List.getElem?_toArray, List.getElem?_append_right (by simp), Array.length_toList,
            Nat.add_sub_cancel_left]
        · have hj : i - (n + objects.length) < (others home keys).length := by
            dsimp only [keys]
            simp [p, startPlacement, Placement.n] at hin
            omega
          let a := (others home keys)[i - (n + objects.length)]
          have ha : n ≤ a ∧ a < home.size := mem_others_startKeys.mp (List.getElem_mem hj)
          have hsi : hsmall[i]? = some ((home[a]?.getD default).move (addr home keys)) := by
            change (known ++ (next ++ T)).toArray[i]? = _
            rw [List.getElem?_toArray, List.getElem?_append_right (by omega), hklen,
              List.getElem?_append_right (by omega), hnextlen, Nat.sub_sub, hT]
            simp [tail, List.getElem?_eq_getElem hj, a, keys]
          rw [hsi, Option.map_some, HeapObject.move_move]
          rw [Placement.addr, dite_eq_left hin]
          have hto : p.to[i] = a := to_right hin (Nat.le_of_not_lt hi2)
          rw [hto]
          have hget : home[a]? = some home[a] := Array.getElem?_eq_getElem ha.2
          have hmove := s.beyond.inside a home[a] (s.size.symm ▸ ha.1) hget (p.addr ∘ addr home keys)
            fun b hb => s.addr_addr hb
          have hhome : (home.toList ++ objects).toArray[a]? = home[a]? := by
            rw [List.getElem?_toArray, List.getElem?_append_left (by simpa using ha.2)]
            exact List.getElem?_toArray.symm
          change some ((home[a]?.getD default).move (p.addr ∘ addr home keys)) = (home.toList ++ objects).toArray[a]?
          rw [hhome, hget, Option.getD_some, hmove]
    · rw [Array.getElem?_eq_none (by omega), Option.map_none]
      rw [Placement.addr, dite_eq_right hin]
      exact (Array.getElem?_eq_none (Nat.le_add_right _ _)).symm
  · intro b hb hg
    exact Placement.garbage p hsmall hb hg

end Start

end Inner

end J2L.Import
