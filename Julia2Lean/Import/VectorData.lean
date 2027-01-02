import Julia2Lean.Import.FixedCells
import Julia2Lean.Import.Result
import Julia2Lean.Import.VectorSteps

/-!
# Vectors as arguments and results

A Julia `Vector{T}` is a Lean `Array`. It is an `Array` object with a size and a reference to its first element, and a
`Memory` object, which can have more elements before the first one and after the last one.
-/

namespace J2L

/-- A vector of an enum contains only the discriminants of its declared instances.
Other bit patterns, like those made by `reinterpret`, are outside the theorem. -/
def enumBits {α : Type} [JuliaEnum α] (x : α) : BitVec (JuliaEnum.width α) :=
  BitVec.ofInt _ (JuliaEnum.number x)

/-- The types with which a session stores the vectors whose elements `α` stands for. `import_julia` writes the instance. -/
class JuliaVector (w : World) (α : Type) where
  /-- `Vector{T}` -/
  vector : JType
  /-- The parameters of `Memory{T}` and `MemoryRef{T}`. -/
  parameters : List TParam
  element : JType
  /-- For elements that have objects: which values can stand for an element, given the objects in memory. The first `lo` of
  these belong to the session and to other arguments, so no element refers to them. -/
  inner : Option (Nat → Heap → α → Val → Prop) := none

def typeParameters : JType → List TParam
  | .dt _ ps => ps
  | _ => []

inductive ArrayShape where
  | vector (n : BitVec 64)
  | matrix (rows cols : Nat)

def matrixType (w : World) (α : Type) [JuliaVector w α] : JType :=
  .dt w.wk.array [.ty (JuliaVector.element w α), .val (intVal w 2)]

def ArrayShape.sizes (w : World) : ArrayShape → Val
  | .vector n => .struct_ (.dt w.wk.tuple [.ty (.dt w.wk.int64 [])]) [.bits (.dt w.wk.int64 []) 64 n]
  | .matrix rows cols =>
    let int := JType.dt w.wk.int64 []
    .struct_ (.dt w.wk.tuple [.ty int, .ty int]) [.bits int 64 (.ofNat 64 rows), .bits int 64 (.ofNat 64 cols)]

/-- The first element is at offset `p` in the memory `m`. -/
def arrayObject (w : World) (α : Type) [JuliaVector w α] (m : Nat) (p : Offset) (shape : ArrayShape) : HeapObject where
  ty := match shape with | .vector _ => JuliaVector.vector w α | .matrix .. => matrixType w α
  fields := #[some (.struct_ (.dt w.wk.genericMemoryRef (JuliaVector.parameters w α)) [ptrVal w (.addr (.object m) p), .obj m]),
    some (shape.sizes w)]

open Import in
/-- `v` is an array with the given shape and elements `x`, given the objects in memory. -/
def IsArray (w : World) {α : Type} [JuliaType w α] [JuliaVector w α] (heap : Heap) (x : Array α) (v : Val) (shape : ArrayShape) : Prop :=
  ∃ a m size first o md, v = .obj a ∧ heap[a]? = some (arrayObject w α m ⟨size, first⟩ shape) ∧
    memoryObject heap m = some (o, md) ∧ o.ty = .dt w.wk.genericMemory (JuliaVector.parameters w α) ∧
    md.layout m = some (m, size) ∧ first + x.size ≤ md.length ∧ size * md.length ≤ 2 ^ 41 ∧
    ∀ i (h : i < x.size), ∃ y, readElement w {} (JuliaVector.element w α) m md (first + i) = .ok y ∧ JuliaType.represents w heap x[i] y

/-- The `Memory` object at `m` that an `Array` with elements `α` uses. -/
def arrayMemory (w : World) (α : Type) [JuliaVector w α] (m : Nat) (storage : ElementStorage) (zeroinit : Bool) (length : Nat)
    (cells : Cells) : HeapObject where
  ty := .dt w.wk.genericMemory (JuliaVector.parameters w α)
  fields := #[some (intVal w length), some (ptrVal w (.object m))]
  memory := some { storage, zeroinit, length, cells }

open Import in
/-- The elements `x` in a new `Array` object followed by a new `Memory` object of any length, including zero.
The elements can start anywhere in it. The rest of the memory is arbitrary, except that it has no references to objects. Strings
and symbols are values here, so elements that were removed can still be there. Like any allocation in an import, the memory
has at most 2 TiB.

`st` says whether the memory keeps the elements themselves, in `size` bytes each, or references to them. `c` are the bytes and
references in the memory, which satisfy `whole`, and `y` is what Julia reads from it for the element `i`, which stands for it by `rel`. -/
def PlacedCells (w : World) {α : Type} [JuliaVector w α] (whole : Cells → Prop) (rel : α → Val → Prop) (x : Array α) (shape : ArrayShape) : Placing := fun before v after =>
  ∃ st size l zeroinit first length c,
    memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, zeroinit) ∧ Stored st size l ∧
    0 < size ∧ first + x.size ≤ length ∧ size * length ≤ 2 ^ 41 ∧ Cells.Fit size l c ∧ whole c ∧
    v = .obj before.size ∧
    after = (before.push (arrayObject w α (before.size + 1) ⟨size, first⟩ shape)).push (arrayMemory w α (before.size + 1) st zeroinit length c) ∧
    ∀ i (h : i < x.size), ∃ y, decode w (cellsRegion {} 0 c) (size * (first + i)) l = .ok (some y) ∧ rel x[i] y

/-- `home` has the objects of `before` and, behind them, any others that refer to objects in `home` only. As Julia always has
objects of its own in memory, `home` has at least one. -/
structure Beyond (before home : Heap) : Prop where
  positive : 0 < home.size
  size : before.size ≤ home.size
  same : ∀ a, a < before.size → home[a]? = before[a]?
  inside : ∀ (a : Nat) o, before.size ≤ a → home[a]? = some o → ∀ f : Nat → Nat, (∀ b, b < home.size → f b = b) → o.move f = o

/-- The references in `c` are to objects in `home`. -/
def Cells.Inside (home : Heap) (c : Cells) : Prop := ∀ f : Nat → Nat, (∀ b, b < home.size → f b = b) → c.move f = c

/-- An array as an argument. If its elements have objects, these are somewhere behind `before`, and any two elements can share them. -/
def PlacedArray (w : World) {α : Type} [JuliaType w α] [JuliaVector w α] (x : Array α) (shape : ArrayShape) : Placing := fun before v after =>
  match JuliaVector.inner w (α := α) with
  | none => PlacedCells w Import.Cells.Fixed (JuliaType.represents w before) x shape before v after
  | some rel => ∃ home, Beyond before home ∧ PlacedCells w (Cells.Inside home) (rel before.size home) x shape home v after

/-- The values that stand for an element of the type `α`. -/
def related (w : World) {α : Type} [JuliaType w α] [JuliaVector w α] (lo : Nat) (home : Heap) : α → Val → Prop :=
  match JuliaVector.inner w (α := α) with
  | none => JuliaType.represents w home
  | some rel => rel lo home

open Import in
/-- `v` refers to a vector with the elements `x`, which is one of the objects of an argument. -/
def ArrayIn (w : World) {α : Type} [JuliaType w α] [JuliaVector w α] (lo : Nat) (home : Heap) (x : Array α) (v : Val) : Prop :=
  ∃ a m st size l zeroinit first length c,
    memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, zeroinit) ∧ Stored st size l ∧
    0 < size ∧ first + x.size ≤ length ∧ size * length ≤ 2 ^ 41 ∧ Cells.Fit size l c ∧
    v = .obj a ∧ lo ≤ a ∧ lo ≤ m ∧ home[a]? = some (arrayObject w α m ⟨size, first⟩ (.vector (sizeBits x))) ∧
    home[m]? = some (arrayMemory w α m st zeroinit length c) ∧
    ∀ i (h : i < x.size), ∃ y, decode w (cellsRegion {} 0 c) (size * (first + i)) l = .ok (some y) ∧ related w lo home x[i] y

/-- `v` refers to a mutable struct of the type `t`, which is one of the objects of an argument, and its fields satisfy `rs`. -/
def ObjectIn (lo : Nat) (home : Heap) (t : JType) (rs : List (Val → Prop)) (v : Val) : Prop :=
  ∃ a vs, v = .obj a ∧ lo ≤ a ∧ home[a]? = some { ty := t, fields := (vs.map some).toArray } ∧ Fields rs vs

def PlacedVector (w : World) {α : Type} [JuliaType w α] [JuliaVector w α] (x : Array α) : Placing :=
  PlacedArray w x (.vector (Import.sizeBits x))

instance {w : World} {α : Type} [JuliaType w α] [JuliaVector w α] : JuliaType w (Array α) where
  type := JuliaVector.vector w α
  represents heap x v := IsArray w heap x v (.vector (Import.sizeBits x))
  placed := PlacedVector w

instance {w : World} {α : Type} [JuliaType w α] [JuliaVector w α] : JuliaType w (JuliaMatrix α) where
  type := matrixType w α
  represents heap x v := IsArray w heap x.data v (.matrix x.rows x.cols)
  placed x before v after := x.rows < 2 ^ 63 ∧ x.cols < 2 ^ 63 ∧
    PlacedArray w x.data (.matrix x.rows x.cols) before v after

instance {α : Type} [JuliaText α] : JuliaText (JuliaMatrix α) where
  text m := s!"reshape([{", ".intercalate (m.data.toList.map JuliaText.text)}], {m.rows}, {m.cols})"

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

/-- The array's memory of `length` elements holds `xs` from element `first` on, and the cells of `c` elsewhere. -/
def withArray (w : World) (α : Type) [JuliaVector w α] (C : Coding E) (st : ElementStorage) (z : Bool) (before : Heap) (shape : ArrayShape)
    (xs : Array E) (c : Cells) (first length : Nat) : Heap :=
  (before.push (arrayObject w α (before.size + 1) ⟨C.size, first⟩ shape)).push
    (arrayMemory w α (before.size + 1) st z (count length) (C.fill c first xs))

def withVector (w : World) (α : Type) [JuliaVector w α] (C : Coding E) (st : ElementStorage) (z : Bool) (before : Heap) (n : BitVec 64)
    (xs : Array E) (c : Cells) (first length : Nat) : Heap :=
  withArray w α C st z before (.vector n) xs c first length

theorem Stored.unique {st : ElementStorage} {size size' : Nat} {l l' : Layout} (h : Stored st size l) (h' : Stored st size' l') :
    size = size' ∧ l = l' := by
  rcases h with rfl | ⟨rfl, rfl, rfl⟩ <;> rcases h' with h' | ⟨h', rfl, rfl⟩ <;> cases h' <;> exact ⟨rfl, rfl⟩

omit [JuliaType w α] [JuliaVector w α] in
/-- The decoded elements of a memory region can be used as its machine representation. -/
theorem Coding.elementsWith {rel : α → Val → Prop} {good : E → Prop} (S : C.Stores w l val) (load : E → α)
    (hl : ∀ x v, rel x v → ∃ e, v = val e ∧ load e = x ∧ good e)
    {x : Array α} {c : Cells} {first : Nat} (hc : Cells.Fit C.size l c)
    (hx : ∀ i (h : i < x.size), ∃ y, decode w (cellsRegion {} 0 c) (C.size * (first + i)) l = .ok (some y) ∧ rel x[i] y) :
    ∃ xs : Array E, xs.map load = x ∧ c = C.fill c first xs ∧ ∀ i (h : i < xs.size), good xs[i] := by
  have each : ∀ i : Fin x.size, ∃ e, decode w (cellsRegion {} 0 c) (C.size * (first + i)) l = .ok (some (val e)) ∧ load e = x[i] ∧ good e := by
    intro i
    obtain ⟨y, hy, hr⟩ := hx i i.isLt
    obtain ⟨e, rfl, he⟩ := hl _ _ hr
    exact ⟨e, hy, he⟩
  let xs : Array E := Array.ofFn fun i => (each i).choose
  have hsize : xs.size = x.size := Array.size_ofFn
  have hmap : xs.map load = x := by
    apply Array.ext
    · simp [xs]
    · intro i h₁ h₂
      simp only [xs, Array.getElem_map, Array.getElem_ofFn]
      exact (each ⟨i, h₂⟩).choose_spec.2.1
  have hfill : c = C.fill c first xs := by
    apply Coding.eq_fill S
    intro i hi
    have := (each ⟨i, hsize ▸ hi⟩).choose_spec.1
    simp only [xs, Array.getElem_ofFn]
    exact S.element_there hc this
  refine ⟨xs, hmap, hfill, fun i hi => ?_⟩
  simp only [xs, Array.getElem_ofFn]
  exact (each ⟨i, hsize ▸ hi⟩).choose_spec.2.2

omit [JuliaVector w α] in
theorem Coding.elements (S : C.Stores w l val) (load : E → α)
    (hl : ∀ heap x v, JuliaType.represents w heap x v → ∃ e, v = val e ∧ load e = x)
    {before : Heap} {x : Array α} {c : Cells} {first : Nat} (hc : Cells.Fit C.size l c)
    (hx : ∀ i (h : i < x.size), ∃ y, decode w (cellsRegion {} 0 c) (C.size * (first + i)) l = .ok (some y) ∧
      JuliaType.represents w before x[i] y) : ∃ xs : Array E, xs.map load = x ∧ c = C.fill c first xs := by
  obtain ⟨xs, hmap, hfill, _⟩ := Coding.elementsWith (good := fun _ => True) S load
    (fun x v h => have ⟨e, hv, he⟩ := hl before x v h; ⟨e, hv, he, trivial⟩) hc hx
  exact ⟨xs, hmap, hfill⟩

/-- A claim about every vector that a call can get follows from one about all elements in the machine's terms, all lengths of
the memory and all other cells. -/
theorem allPlacedVector (plain : JuliaVector.inner w (α := α) = none) (S : C.Stores w l val) (load : E → α)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (hl : ∀ heap x v, JuliaType.represents w heap x v → ∃ e, v = val e ∧ load e = x) {before : Heap}
    {P : Array α → Val → Heap → Prop}
    (h : ∀ (xs : Array E) (c : Cells) (first length : Nat), first + (xs.map load).size ≤ length → C.size * length ≤ 2 ^ 41 →
      Cells.Fit C.size l c → Cells.Fixed c → P (xs.map load) (.obj before.size) (withVector w α C st z before (sizeBits (xs.map load)) xs c first length)) :
    ∀ x v after, PlacedVector w x before v after → P x v after := by
  intro x v after hp
  rw [PlacedVector, PlacedArray, plain] at hp
  obtain ⟨st', size, l', z', first, length, c, hs', stored', _, hin, hwin, hc, fixed, rfl, rfl, hx⟩ := hp
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ : st = st' ∧ z = z' := by
    injection hs' with hs'; injection hs' with h₁ h₂; exact ⟨h₁, h₂⟩
  obtain ⟨rfl, rfl⟩ : C.size = size ∧ l = l' := stored.unique stored'
  obtain ⟨xs, hmap, hfill⟩ := Coding.elements S load hl hc hx
  have := h xs c first length (by rw [hmap]; exact hin) hwin hc fixed
  rw [hmap] at this
  unfold withVector withArray at this
  rw [← hfill] at this
  exact this

/-- `allPlacedVector` where every element has one encoding. -/
theorem allPlacedVector_stored (plain : JuliaVector.inner w (α := α) = none) (S : C.Stores w l val) (load : E → α) (store : α → E) (hstore : ∀ e, store (load e) = e)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (hl : ∀ heap x v, JuliaType.represents w heap x v → ∃ e, v = val e ∧ load e = x) {before : Heap}
    {P : Array α → Val → Heap → Prop}
    (h : ∀ (x : Array α) (c : Cells) (first length : Nat), first + x.size ≤ length → C.size * length ≤ 2 ^ 41 →
      Cells.Fit C.size l c → Cells.Fixed c →
      P x (.obj before.size) (withVector w α C st z before (sizeBits x) (x.map store) c first length)) :
    ∀ x v after, PlacedVector w x before v after → P x v after := by
  refine allPlacedVector (P := P) plain S load hs stored hl ?_
  intro xs c first length hin hwin hc fixed
  have := h (xs.map load) c first length hin hwin hc fixed
  rwa [show (xs.map load).map store = xs by simp [Function.comp_def, hstore]] at this

/-- `allPlacedVector` for elements that the machine has as they are. -/
theorem allPlacedVector_same {C : Coding α} {val : α → Val} (plain : JuliaVector.inner w (α := α) = none) (S : C.Stores w l val)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (hl : ∀ heap x v, JuliaType.represents w heap x v → ∃ e, v = val e ∧ id e = x) {before : Heap}
    {P : Array α → Val → Heap → Prop}
    (h : ∀ (x : Array α) (c : Cells) (first length : Nat), first + x.size ≤ length → C.size * length ≤ 2 ^ 41 →
      Cells.Fit C.size l c → Cells.Fixed c → P x (.obj before.size) (withVector w α C st z before (sizeBits x) x c first length)) :
    ∀ x v after, PlacedVector w x before v after → P x v after :=
  allPlacedVector_stored plain S id id (fun _ => rfl) hs stored hl fun x => by rw [Array.map_id]; exact h x

/-- A matrix's dimensions are independent even when the memory has no elements. -/
theorem allPlacedMatrix (plain : JuliaVector.inner w (α := α) = none) (S : C.Stores w l val) (load : E → α)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (hl : ∀ heap x v, JuliaType.represents w heap x v → ∃ e, v = val e ∧ load e = x) {before : Heap}
    {P : JuliaMatrix α → Val → Heap → Prop}
    (h : ∀ (x : JuliaMatrix E) (c : Cells) (first length : Nat), first + x.data.size ≤ length → C.size * length ≤ 2 ^ 41 →
      Cells.Fit C.size l c → Cells.Fixed c → x.rows < 2 ^ 63 → x.cols < 2 ^ 63 → x.data.size = x.rows * x.cols →
      P (x.map load) (.obj before.size) (withArray w α C st z before (.matrix x.rows x.cols) x.data c first length)) :
    ∀ x v after, JuliaType.placed w x before v after → P x v after := by
  rintro ⟨rows, cols, data, eq⟩ v after ⟨hr, hc, hp⟩
  rw [PlacedArray, plain] at hp
  obtain ⟨st', size, l', z', first, length, c, hs', stored', _, hin, hwin, fit, fixed, rfl, rfl, hx⟩ := hp
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ : st = st' ∧ z = z' := by
    injection hs' with hs'; injection hs' with h₁ h₂; exact ⟨h₁, h₂⟩
  obtain ⟨rfl, rfl⟩ : C.size = size ∧ l = l' := stored.unique stored'
  obtain ⟨xs, hmap, hfill⟩ := Coding.elements S load hl fit hx
  change xs.map load = data at hmap
  subst data
  simp only [Array.size_map] at eq hin
  have := h ⟨rows, cols, xs, eq⟩ c first length hin hwin fit fixed hr hc eq
  unfold withArray at this
  rw [← hfill] at this
  exact this

theorem allPlacedMatrix_same {C : Coding α} {val : α → Val} (plain : JuliaVector.inner w (α := α) = none) (S : C.Stores w l val)
    (hs : memoryStorage w (.dt w.wk.genericMemory (JuliaVector.parameters w α)) = .ok (st, z)) (stored : Stored st C.size l)
    (hl : ∀ heap x v, JuliaType.represents w heap x v → ∃ e, v = val e ∧ id e = x) {before : Heap}
    {P : JuliaMatrix α → Val → Heap → Prop}
    (h : ∀ (x : JuliaMatrix α) (c : Cells) (first length : Nat), first + x.data.size ≤ length → C.size * length ≤ 2 ^ 41 →
      Cells.Fit C.size l c → Cells.Fixed c → x.rows < 2 ^ 63 → x.cols < 2 ^ 63 → x.data.size = x.rows * x.cols →
      P x (.obj before.size) (withArray w α C st z before (.matrix x.rows x.cols) x.data c first length)) :
    ∀ x v after, JuliaType.placed w x before v after → P x v after := by
  refine allPlacedMatrix (P := P) plain S id hs stored hl ?_
  intro x
  rw [show x.map id = x by cases x; simp [JuliaMatrix.map]]
  exact h x

/-- An array that a call leaves in memory. -/
theorem isArray {heap : Heap} {x : Array α} {xs : Array E} {a m first : Nat} {o : HeapObject} {md : MemoryData} {c : Cells} {n : BitVec 64}
    (shape : BitVec 64 → ArrayShape)
    (S : C.Stores w l val) (load : E → α) (hx : xs.map load = x)
    (ha : heap[a]? = some (arrayObject w α m ⟨C.size, first⟩ (shape n))) (hn : n = sizeBits xs)
    (hm : memoryObject heap m = some (o, md)) (ht : o.ty = .dt w.wk.genericMemory (JuliaVector.parameters w α))
    (hs : Stored md.storage C.size l) (ho : md.owner = none) (hc : md.cells = C.fill c first xs) (plain : Cells.Fit C.size l c)
    (hin : first + xs.size ≤ md.length) (hwin : C.size * md.length ≤ 2 ^ 41)
    (hr : ∀ e, JuliaType.represents w heap (load e) (val e)) : IsArray w heap x (.obj a) (shape (sizeBits x)) := by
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
    (ha : heap[a]? = some (arrayObject w α m ⟨size, first⟩ (.vector (sizeBits xs.toArray))))
    (hm : memoryObject heap m = some (o, md)) (ht : o.ty = .dt w.wk.genericMemory (JuliaVector.parameters w α))
    (hl : md.layout m = some (m, size)) (hin : first + xs.length ≤ md.length) (hwin : size * md.length ≤ 2 ^ 41)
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
