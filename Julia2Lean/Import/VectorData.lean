import Julia2Lean.Import.Result
import Julia2Lean.Import.VectorSteps

/-!
# Vectors as arguments and results

A Julia `Vector{T}` is a Lean `Array`. It is an `Array` object with a size and a reference to its first element, and a
`Memory` object, which can have more elements before the first one and after the last one.
-/

namespace J2L

/-- The types with which a session stores the vectors whose elements `α` stands for. `import_julia` writes the instance. -/
class JuliaVector (w : World) (α : Type) where
  /-- `Vector{T}` -/
  vector : JType
  /-- The parameters of `Memory{T}` and `MemoryRef{T}`. -/
  parameters : List TParam
  element : JType

def typeParameters : JType → List TParam
  | .dt _ ps => ps
  | _ => []

open Import in
/-- An `Array` object with `n` elements, the first of them at the address `p` in the memory `m`. -/
def vectorObject (w : World) (α : Type) [JuliaVector w α] (m : Nat) (p n : BitVec 64) : HeapObject where
  ty := JuliaVector.vector w α
  fields := #[some (.struct_ (.dt w.wk.genericMemoryRef (JuliaVector.parameters w α)) [.bits (.dt w.wk.ptr [.ty (.dt w.wk.nothing [])]) 64 p, .obj m]),
    some (.struct_ (.dt w.wk.tuple [.ty (.dt w.wk.int64 [])]) [.bits (.dt w.wk.int64 []) 64 n])]

open Import in
/-- `v` is a vector with the elements `x`, given the objects in memory. -/
def IsVector (w : World) {α : Type} [JuliaType w α] [JuliaVector w α] (heap : Heap) (x : Array α) (v : Val) : Prop :=
  ∃ a m size first o md, v = .obj a ∧ heap[a]? = some (vectorObject w α m (elementAt m size first) (sizeBits x)) ∧
    memoryObject heap m = some (o, md) ∧ o.ty = .dt w.wk.genericMemory (JuliaVector.parameters w α) ∧
    md.layout m = some (memoryAddress m, size) ∧ first + x.size ≤ md.length ∧ size * md.length ≤ memoryWindow ∧
    ∀ i (h : i < x.size), ∃ y, readElement w {} (JuliaVector.element w α) m md (first + i) = .ok y ∧ JuliaType.represents w heap x[i] y

open Import in
/-- The vector `x` with a memory of its own: a new `Array` object, and right behind it a new `Memory` object of any length. The
elements can start anywhere in it. The rest of the memory is arbitrary. The memory has at most 1 TiB.

`st` says whether the memory keeps the elements themselves, in `size` bytes each, or references to them. `c` are the bytes and
references in the memory, and `y` is what Julia reads from it for the element `i`. -/
def PlacedOnOwn (w : World) {α : Type} [JuliaType w α] [JuliaVector w α] (x : Array α) : Placing := fun before v after =>
  ∃ st size l zeroinit first length c,
    memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, zeroinit) ∧ Stored st size l ∧
    0 < size ∧ 0 < length ∧ first + x.size ≤ length ∧ size * length ≤ 2 ^ 40 ∧ Cells.Fit size l c ∧
    v = .obj before.size ∧
    after = (before.push (vectorObject w α (before.size + 1) (elementAt (before.size + 1) size first) (sizeBits x))).push
      { ty := .dt w.wk.genericMemory (JuliaVector.parameters w α)
        fields := #[some (intVal w length), some (ptrVal w (memoryAddress (before.size + 1)))]
        memory := some { storage := st, zeroinit, length, isInstance := false, cells := c } } ∧
    ∀ i (h : i < x.size), ∃ y, decode w (cellsRegion {} 0 c) (size * (first + i)) l = .ok (some y) ∧ JuliaType.represents w before x[i] y

/-- What Julia gives for a `Memory` of length 0: the one that it keeps for the type, which is new if nobody has asked before. -/
def emptyMemoryOf (w : World) (α : Type) [JuliaVector w α] (before : Heap) : Result (Val × Heap) :=
  memoryNew w before {} (.type_ (.dt w.wk.genericMemory (JuliaVector.parameters w α))) (intVal w 0)

/-- The empty vector as `Int[]` makes it: a new `Array` object that refers to the memory `m` which all such vectors share. -/
def PlacedOnShared (w : World) (α : Type) [JuliaVector w α] : Placing := fun before v after =>
  ∃ m between, emptyMemoryOf w α before = .ok (.obj m, between) ∧
    v = .obj between.size ∧ after = between.push (vectorObject w α m (.ofNat 64 (memoryAddress m)) 0)

/-- What a call can get for the vector `x`. -/
def PlacedVector (w : World) {α : Type} [JuliaType w α] [JuliaVector w α] (x : Array α) : Placing := fun before v after =>
  PlacedOnOwn w x before v after ∨ x = #[] ∧ PlacedOnShared w α before v after

instance {w : World} {α : Type} [JuliaType w α] [JuliaVector w α] : JuliaType w (Array α) where
  type := JuliaVector.vector w α
  represents := IsVector w
  placed := PlacedVector w

instance {α : Type} [JuliaText α] : JuliaText (Array α) where
  text v := s!"[{", ".intercalate (v.toList.map JuliaText.text)}]"

/-! ### The elements that stand outside an array

Lean needs a default for the elements of an `Array`. For strings and symbols it is the empty one. -/

instance : Inhabited SomeString := ⟨⟨_, "", rfl⟩⟩

theorem SomeString.default_text : (default : SomeString).text = "" := rfl

/-- All keys from some number on are free. -/
private theorem IdMap.free_from {α : Type} : ∀ m : IdMap α, ∃ n, ∀ k, n ≤ k → m.get? k = none
  | .empty => ⟨0, fun _ _ => rfl⟩
  | .node here zero one => by
    obtain ⟨a, ha⟩ := zero.free_from
    obtain ⟨b, hb⟩ := one.free_from
    refine ⟨2 * a + 2 * b + 1, fun k hk => ?_⟩
    have h0 : Nat.beq k 0 = false := by cases k with | zero => omega | succ k => rfl
    have hd : Nat.div k 2 = k / 2 := rfl
    rw [IdMap.get?, h0, hd]
    cases Nat.beq (Nat.mod k 2) 0
    · exact hb _ (by omega)
    · exact ha _ (by omega)

theorem Import.isSymbol_of {w : World} {id : Nat} {name : String} (h : w.symbols[id]? = some name) : IsSymbol w id name := .inl h

/-- The session has a number for the symbol with the empty name, or none of the names in its table is empty. The kernel can
evaluate this for a session. -/
class EmptySymbol (w : World) : Prop where
  known : ∃ id, IsSymbol w id ""

theorem EmptySymbol.of_known {w : World} {id : Nat} (h : w.symbols[id]? = some "") : EmptySymbol w := ⟨id, .inl h⟩

theorem EmptySymbol.of_absent {w : World} (h : w.symbols.noneBut (· == "") none = true) : EmptySymbol w :=
  have ⟨n, free⟩ := w.symbols.free_from
  ⟨n, .inr ⟨free n (Nat.le_refl n), h⟩⟩

noncomputable instance SomeSymbol.inhabited (w : World) [EmptySymbol w] : Inhabited (SomeSymbol w) :=
  ⟨⟨_, "", (EmptySymbol.known (w := w)).choose_spec⟩⟩

theorem SomeSymbol.default_name {w : World} [EmptySymbol w] : (default : SomeSymbol w).name = "" := rfl

namespace Import

variable {w : World} {α E : Type} [JuliaType w α] [JuliaVector w α] {C : Coding E} {l : Layout} {val : E → Val} {st : ElementStorage} {z : Bool}

/-- `before` with the objects of a vector: its size in bits is `n`, and its memory of `length` elements holds `xs` from
element `first` on, and the cells of `c` elsewhere. -/
def withVector (w : World) (α : Type) [JuliaVector w α] (C : Coding E) (st : ElementStorage) (z : Bool) (before : Heap) (n : BitVec 64)
    (xs : Array E) (c : Cells) (first length : Nat) : Heap :=
  (before.push (vectorObject w α (before.size + 1) (elementAt (before.size + 1) C.size first) n)).push
    { ty := .dt w.wk.genericMemory (JuliaVector.parameters w α)
      fields := #[some (intVal w (count length)), some (ptrVal w (memoryAddress (before.size + 1)))]
      memory := some { storage := st, zeroinit := z, length := count length, isInstance := false, cells := C.fill c first xs } }

theorem Stored.unique {st : ElementStorage} {size size' : Nat} {l l' : Layout} (h : Stored st size l) (h' : Stored st size' l') :
    size = size' ∧ l = l' := by
  rcases h with rfl | ⟨rfl, rfl, rfl⟩ <;> rcases h' with h' | ⟨h', rfl, rfl⟩ <;> cases h' <;> exact ⟨rfl, rfl⟩

/-- A claim about every vector that a call can get follows from one about all elements in the machine's terms, all lengths of
the memory and all other cells. -/
theorem allPlacedVector (S : C.Stores w l val) (load : E → α)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (hl : ∀ heap x v, JuliaType.represents w heap x v → ∃ e, v = val e ∧ load e = x) {before : Heap}
    {P : Array α → Val → Heap → Prop}
    (h : ∀ (xs : Array E) (c : Cells) (first length : Nat), first + (xs.map load).size ≤ length → 0 < length → C.size * length ≤ 2 ^ 40 →
      Cells.Fit C.size l c → P (xs.map load) (.obj before.size) (withVector w α C st z before (sizeBits (xs.map load)) xs c first length)) :
    ∀ x v after, PlacedOnOwn w x before v after → P x v after := by
  rintro x v after ⟨st', size, l', z', first, length, c, hs', stored', _, hpos, hin, hwin, hc, rfl, rfl, hx⟩
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ : st = st' ∧ z = z' := by
    injection hs' with hs'; injection hs' with h₁ h₂; exact ⟨h₁, h₂⟩
  obtain ⟨rfl, rfl⟩ : C.size = size ∧ l = l' := stored.unique stored'
  have each : ∀ i : Fin x.size, ∃ e, decode w (cellsRegion {} 0 c) (C.size * (first + i)) l = .ok (some (val e)) ∧ load e = x[i] := by
    intro i
    obtain ⟨y, hy, hr⟩ := hx i i.isLt
    obtain ⟨e, rfl, he⟩ := hl _ _ _ hr
    exact ⟨e, hy, he⟩
  let xs : Array E := Array.ofFn fun i => (each i).choose
  have hsize : xs.size = x.size := Array.size_ofFn
  have hmap : xs.map load = x := by
    apply Array.ext
    · simp [xs]
    · intro i h₁ h₂
      simp only [xs, Array.getElem_map, Array.getElem_ofFn]
      exact (each ⟨i, h₂⟩).choose_spec.2
  have hfill : c = C.fill c first xs := by
    apply Coding.eq_fill S
    intro i hi
    have := (each ⟨i, hsize ▸ hi⟩).choose_spec.1
    simp only [xs, Array.getElem_ofFn]
    exact S.element_there hc this
  have := h xs c first length (by rw [Array.size_map, hsize]; exact hin) hpos hwin hc
  rw [hmap] at this
  unfold withVector at this
  rw [← hfill] at this
  exact this

/-- `allPlacedVector` where every element has one encoding. -/
theorem allPlacedVector_stored (S : C.Stores w l val) (load : E → α) (store : α → E) (hstore : ∀ e, store (load e) = e)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (hl : ∀ heap x v, JuliaType.represents w heap x v → ∃ e, v = val e ∧ load e = x) {before : Heap}
    {P : Array α → Val → Heap → Prop}
    (h : ∀ (x : Array α) (c : Cells) (first length : Nat), first + x.size ≤ length → 0 < length → C.size * length ≤ 2 ^ 40 →
      Cells.Fit C.size l c → P x (.obj before.size) (withVector w α C st z before (sizeBits x) (x.map store) c first length)) :
    ∀ x v after, PlacedOnOwn w x before v after → P x v after := by
  refine allPlacedVector (P := P) S load hs stored hl ?_
  intro xs c first length h₁ h₂ h₃ h₄
  have := h (xs.map load) c first length (by simpa using h₁) h₂ h₃ h₄
  rwa [show (xs.map load).map store = xs by simp [Function.comp_def, hstore]] at this

/-- `allPlacedVector` for elements that the machine has as they are. -/
theorem allPlacedVector_same {C : Coding α} {val : α → Val} (S : C.Stores w l val)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (hl : ∀ heap x v, JuliaType.represents w heap x v → ∃ e, v = val e ∧ id e = x) {before : Heap}
    {P : Array α → Val → Heap → Prop}
    (h : ∀ (x : Array α) (c : Cells) (first length : Nat), first + x.size ≤ length → 0 < length → C.size * length ≤ 2 ^ 40 →
      Cells.Fit C.size l c → P x (.obj before.size) (withVector w α C st z before (sizeBits x) x c first length)) :
    ∀ x v after, PlacedOnOwn w x before v after → P x v after :=
  allPlacedVector_stored S id id (fun _ => rfl) hs stored hl fun x => by rw [Array.map_id]; exact h x

/-- The empty memory that all vectors of a type share, at the address `m`. -/
def sharedMemoryObject (w : World) (α : Type) [JuliaVector w α] (st : ElementStorage) (z : Bool) (m : Nat) : HeapObject where
  ty := .dt w.wk.genericMemory (JuliaVector.parameters w α)
  fields := #[some (intVal w (0 : Nat)), some (ptrVal w (memoryAddress m))]
  memory := some { storage := st, zeroinit := z, length := 0, isInstance := true }

/-- A claim about every vector that a call can get follows from one about those with a memory of their own, and one about the
empty vector on the memory `m` that all share. -/
theorem allPlacedEither {before : Heap} {P : Array α → Val → Heap → Prop} (own : ∀ x v after, PlacedOnOwn w x before v after → P x v after)
    {m : Nat} {between : Heap} (hm : emptyMemoryOf w α before = .ok (.obj m, between))
    (shared : P #[] (.obj between.size) (between.push (vectorObject w α m (.ofNat 64 (memoryAddress m)) 0))) :
    ∀ x v after, JuliaType.placed w x before v after → P x v after := by
  rintro x v after (h | ⟨rfl, m', between', hm', rfl, rfl⟩)
  · exact own x v after h
  · rw [hm] at hm'; cases hm'; exact shared

/-- A vector that a call leaves in memory. -/
theorem isVector {heap : Heap} {x : Array α} {xs : Array E} {a m first : Nat} {o : HeapObject} {md : MemoryData} {c : Cells} {n : BitVec 64}
    (S : C.Stores w l val) (load : E → α) (hx : xs.map load = x)
    (ha : heap[a]? = some (vectorObject w α m (elementAt m C.size first) n)) (hn : n = sizeBits xs)
    (hm : memoryObject heap m = some (o, md)) (ht : o.ty = .dt w.wk.genericMemory (JuliaVector.parameters w α))
    (hs : Stored md.storage C.size l) (ho : md.owner = none) (hc : md.cells = C.fill c first xs) (plain : Cells.Fit C.size l c)
    (hin : first + xs.size ≤ md.length) (hwin : C.size * md.length ≤ memoryWindow)
    (hr : ∀ e, JuliaType.represents w heap (load e) (val e)) : JuliaType.represents w heap x (.obj a) := by
  subst hx
  refine ⟨a, m, C.size, first, o, md, rfl, ?_, hm, ht, hs.layout S.positive ho, by simpa using hin, hwin, ?_⟩
  · rw [ha, hn]; simp [sizeBits]
  · intro i hi
    have hi' : i < xs.size := by simpa using hi
    exact ⟨val xs[i], hs.readElement_eq S (hc ▸ Coding.fit_fill S plain first xs) (hc ▸ Coding.fill_there S c first xs hi'), by simpa using hr xs[i]⟩

/-- The memory `md` at `m` holds the elements `xs` from number `i` on. -/
def Holds (w : World) (α : Type) [JuliaType w α] [JuliaVector w α] (heap : Heap) (m : Nat) (md : MemoryData) : Nat → List α → Prop
  | _, [] => True
  | i, x :: xs => (∃ y, readElement w {} (JuliaVector.element w α) m md i = .ok y ∧ JuliaType.represents w heap x y) ∧ Holds w α heap m md (i + 1) xs

theorem Holds.get {heap : Heap} {m : Nat} {md : MemoryData} : ∀ {i : Nat} {xs : List α}, Holds w α heap m md i xs → ∀ j (h : j < xs.length),
    ∃ y, readElement w {} (JuliaVector.element w α) m md (i + j) = .ok y ∧ JuliaType.represents w heap xs[j] y
  | _, [], _, j, h => absurd h (Nat.not_lt_zero j)
  | _, _ :: _, h, 0, _ => h.1
  | i, _ :: _, h, j + 1, hj => by
    have := Holds.get h.2 j (Nat.lt_of_succ_lt_succ hj)
    rwa [Nat.add_right_comm] at this

/-- A vector whose length and memory are known. -/
theorem isVector_known {heap : Heap} {xs : List α} {a m size first : Nat} {o : HeapObject} {md : MemoryData}
    (ha : heap[a]? = some (vectorObject w α m (elementAt m size first) (sizeBits xs.toArray)))
    (hm : memoryObject heap m = some (o, md)) (ht : o.ty = .dt w.wk.genericMemory (JuliaVector.parameters w α))
    (hl : md.layout m = some (memoryAddress m, size)) (hin : first + xs.length ≤ md.length) (hwin : size * md.length ≤ memoryWindow)
    (h : Holds w α heap m md first xs) : JuliaType.represents w heap xs.toArray (.obj a) :=
  ⟨a, m, size, first, o, md, rfl, ha, hm, ht, hl, hin, hwin, fun j hj => h.get j hj⟩

/-! ### The elements of each type

`encoded_T` says that every Julia value for `x : T` is some machine number that loads as `x`, and `loaded_T` the converse. -/

theorem encoded_Int8 : ∀ (heap : Heap) (x : Int8) v, JuliaType.represents w heap x v → ∃ e, v = .bits (.dt w.wk.int8 []) 8 e ∧ Int8.ofBitVec e = x := by
  rintro _ x v rfl; exact ⟨x.toBitVec, rfl, rfl⟩
theorem loaded_Int8 (heap : Heap) (e : BitVec 8) : JuliaType.represents w heap (Int8.ofBitVec e) (.bits (.dt w.wk.int8 []) 8 e) := rfl
theorem encoded_Int16 : ∀ (heap : Heap) (x : Int16) v, JuliaType.represents w heap x v → ∃ e, v = .bits (.dt w.wk.int16 []) 16 e ∧ Int16.ofBitVec e = x := by
  rintro _ x v rfl; exact ⟨x.toBitVec, rfl, rfl⟩
theorem loaded_Int16 (heap : Heap) (e : BitVec 16) : JuliaType.represents w heap (Int16.ofBitVec e) (.bits (.dt w.wk.int16 []) 16 e) := rfl
theorem encoded_Int32 : ∀ (heap : Heap) (x : Int32) v, JuliaType.represents w heap x v → ∃ e, v = .bits (.dt w.wk.int32 []) 32 e ∧ Int32.ofBitVec e = x := by
  rintro _ x v rfl; exact ⟨x.toBitVec, rfl, rfl⟩
theorem loaded_Int32 (heap : Heap) (e : BitVec 32) : JuliaType.represents w heap (Int32.ofBitVec e) (.bits (.dt w.wk.int32 []) 32 e) := rfl
theorem encoded_Int64 : ∀ (heap : Heap) (x : Int64) v, JuliaType.represents w heap x v → ∃ e, v = .bits (.dt w.wk.int64 []) 64 e ∧ Int64.ofBitVec e = x := by
  rintro _ x v rfl; exact ⟨x.toBitVec, rfl, rfl⟩
theorem loaded_Int64 (heap : Heap) (e : BitVec 64) : JuliaType.represents w heap (Int64.ofBitVec e) (.bits (.dt w.wk.int64 []) 64 e) := rfl
theorem encoded_UInt8 : ∀ (heap : Heap) (x : UInt8) v, JuliaType.represents w heap x v → ∃ e, v = .bits (.dt w.wk.uint8 []) 8 e ∧ UInt8.ofBitVec e = x := by
  rintro _ x v rfl; exact ⟨x.toBitVec, rfl, rfl⟩
theorem loaded_UInt8 (heap : Heap) (e : BitVec 8) : JuliaType.represents w heap (UInt8.ofBitVec e) (.bits (.dt w.wk.uint8 []) 8 e) := rfl
theorem encoded_UInt16 : ∀ (heap : Heap) (x : UInt16) v, JuliaType.represents w heap x v → ∃ e, v = .bits (.dt w.wk.uint16 []) 16 e ∧ UInt16.ofBitVec e = x := by
  rintro _ x v rfl; exact ⟨x.toBitVec, rfl, rfl⟩
theorem loaded_UInt16 (heap : Heap) (e : BitVec 16) : JuliaType.represents w heap (UInt16.ofBitVec e) (.bits (.dt w.wk.uint16 []) 16 e) := rfl
theorem encoded_UInt32 : ∀ (heap : Heap) (x : UInt32) v, JuliaType.represents w heap x v → ∃ e, v = .bits (.dt w.wk.uint32 []) 32 e ∧ UInt32.ofBitVec e = x := by
  rintro _ x v rfl; exact ⟨x.toBitVec, rfl, rfl⟩
theorem loaded_UInt32 (heap : Heap) (e : BitVec 32) : JuliaType.represents w heap (UInt32.ofBitVec e) (.bits (.dt w.wk.uint32 []) 32 e) := rfl
theorem encoded_UInt64 : ∀ (heap : Heap) (x : UInt64) v, JuliaType.represents w heap x v → ∃ e, v = .bits (.dt w.wk.uint64 []) 64 e ∧ UInt64.ofBitVec e = x := by
  rintro _ x v rfl; exact ⟨x.toBitVec, rfl, rfl⟩
theorem loaded_UInt64 (heap : Heap) (e : BitVec 64) : JuliaType.represents w heap (UInt64.ofBitVec e) (.bits (.dt w.wk.uint64 []) 64 e) := rfl
theorem encoded_Bool : ∀ (heap : Heap) (x : Bool) v, JuliaType.represents w heap x v →
    ∃ e, v = .bits (.dt w.wk.bool []) 8 (if e = true then 1#8 else 0#8) ∧ id e = x := by
  rintro _ x v rfl; exact ⟨x, by cases x <;> rfl, rfl⟩
theorem loaded_Bool (heap : Heap) (e : Bool) :
    JuliaType.represents w heap (id e) (.bits (.dt w.wk.bool []) 8 (if e = true then 1#8 else 0#8)) := by cases e <;> rfl
theorem encoded_Float : ∀ (heap : Heap) (x : Float) v, JuliaType.represents w heap x v →
    ∃ e, v = .bits (.dt w.wk.float64 []) 64 e ∧ read64 e = x := by
  intro _ x v h
  exact allFloat64 w (fun x v => ∃ e, v = .bits (.dt w.wk.float64 []) 64 e ∧ read64 e = x) (fun b => ⟨b, rfl, rfl⟩) x v h
theorem loaded_Float (heap : Heap) (e : BitVec 64) : JuliaType.represents w heap (read64 e) (.bits (.dt w.wk.float64 []) 64 e) := ⟨rfl, rfl⟩
theorem encoded_Float32 : ∀ (heap : Heap) (x : Float32) v, JuliaType.represents w heap x v →
    ∃ e, v = .bits (.dt w.wk.float32 []) 32 e ∧ read32 e = x := by
  intro _ x v h
  exact allFloat32 w (fun x v => ∃ e, v = .bits (.dt w.wk.float32 []) 32 e ∧ read32 e = x) (fun b => ⟨b, rfl, rfl⟩) x v h
theorem loaded_Float32 (heap : Heap) (e : BitVec 32) : JuliaType.represents w heap (read32 e) (.bits (.dt w.wk.float32 []) 32 e) := ⟨rfl, rfl⟩

theorem encoded_String : ∀ (heap : Heap) (x : String) v, JuliaType.represents w heap x v → ∃ e : SomeString, v = .str e.bytes ∧ e.text = x := by
  rintro _ x v rfl; exact ⟨⟨_, x, rfl⟩, rfl, rfl⟩
theorem loaded_String (heap : Heap) (e : SomeString) : JuliaType.represents w heap e.text (.str e.bytes) := SomeString.val e
theorem encoded_JuliaSymbol : ∀ (heap : Heap) (x : JuliaSymbol) v, JuliaType.represents w heap x v →
    ∃ e : SomeSymbol w, v = .sym e.id ∧ (⟨e.name⟩ : JuliaSymbol) = x := by
  rintro _ x v ⟨id, rfl, h⟩; exact ⟨⟨id, x.name, h⟩, rfl, rfl⟩
theorem loaded_JuliaSymbol (heap : Heap) (e : SomeSymbol w) : JuliaType.represents w heap (⟨e.name⟩ : JuliaSymbol) (.sym e.id) := SomeSymbol.val e

/-! The same for structs, from the claims about their fields. -/

theorem encodedFields_none : ∀ vs, Fields [] vs → ∃ _ : Unit, vs = [] ∧ True
  | [], _ => ⟨(), rfl, trivial⟩
theorem encodedFields_last {E : Type} {P : Val → Prop} {val : E → Val} {R : E → Prop} (h : ∀ v, P v → ∃ e, v = val e ∧ R e) :
    ∀ vs, Fields [P] vs → ∃ e, vs = [val e] ∧ R e
  | [v], hv => let ⟨e, h, hr⟩ := h v hv.1; ⟨e, by rw [h], hr⟩
theorem encodedFields_next {E₁ E₂ : Type} {P : Val → Prop} {Ps : List (Val → Prop)} {val : E₁ → Val} {vals : E₂ → List Val} {R : E₁ → Prop}
    {R' : E₂ → Prop} (h : ∀ v, P v → ∃ e, v = val e ∧ R e) (h' : ∀ vs, Fields Ps vs → ∃ e, vs = vals e ∧ R' e) :
    ∀ vs, Fields (P :: Ps) vs → ∃ e : E₁ × E₂, vs = val e.1 :: vals e.2 ∧ R e.1 ∧ R' e.2
  | v :: vs, hv =>
    let ⟨e, h, hr⟩ := h v hv.1
    let ⟨e', h', hr'⟩ := h' vs hv.2
    ⟨(e, e'), by rw [h, h'], hr, hr'⟩
theorem encodedStruct {α E : Type} {t : JType} {claims : List (Val → Prop)} {vals : E → List Val} {R : E → Prop} {load : E → α} {x : α}
    (h : ∀ vs, Fields claims vs → ∃ e, vs = vals e ∧ R e) (hR : ∀ e, R e → load e = x) :
    ∀ v, StructOf t claims v → ∃ e, v = .struct_ t (vals e) ∧ load e = x := by
  rintro v ⟨vs, rfl, hv⟩
  obtain ⟨e, rfl, hr⟩ := h vs hv
  exact ⟨e, rfl, hR e hr⟩
theorem encodedValue {α E : Type} {val : E → Val} {load : E → α} {x : α} {P : Val → Prop} (e : E) (h : ∀ v, P v → v = val e) (hx : load e = x) :
    ∀ v, P v → ∃ e, v = val e ∧ load e = x := fun v hv => ⟨e, h v hv, hx⟩

end Import

end J2L
