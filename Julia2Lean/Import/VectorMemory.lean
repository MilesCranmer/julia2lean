import Julia2Lean.Import.VectorCells

/-!
# What the interpreter does with a vector of any length

One theorem for each operation on the memory of a vector. The run uses them where the kernel cannot evaluate, because the
length, an index or the elements are not known. Conditions that hold for one Julia session, such as the layout of the
elements, are hypotheses that the kernel evaluates.
-/

namespace J2L.Import

/-- The length of a memory that is not known. The run never evaluates it. -/
def count (n : Nat) : Nat := n

/-- The pointer to element `i` of the memory at the address `a`, for elements of `size` bytes. -/
def elementAt (a size i : Nat) : BitVec 64 := BitVec.ofNat 64 (memoryAddress a + size * i)

/-- Julia's index `i`, counted from 0. -/
def index (i : BitVec 64) : Nat := i.toInt.toNat - 1

/-- The machine's elements `E` of a vector whose readable elements have the type `α`. -/
abbrev As (_α E : Type) : Type := E

/-- Element `i`, counted from 0. -/
def elem {E : Type} [Inhabited E] (xs : Array E) (i : Nat) : E := xs.getD i default

/-- A memory at the address `a` whose elements have `size` bytes and fit in the part of the address space for one object. -/
structure Sized (heap : Heap) (a size : Nat) (o : HeapObject) (md : MemoryData) : Prop where
  object : memoryObject heap a = some (o, md)
  layout : md.layout a = some (memoryAddress a, size)
  positive : 0 < size
  fits : size * md.length ≤ memoryWindow
  inRange : memoryAddress a + 2 * memoryWindow ≤ 2 ^ 63

/-- A memory with the storage `st` has elements of `size` bytes with the layout `l`. References to objects are boxed: each
is a word. -/
def Stored (st : ElementStorage) (size : Nat) (l : Layout) : Prop :=
  st = .inline size l ∨ st = .boxed ∧ size = 8 ∧ l = .ref

theorem Stored.elsize {st : ElementStorage} {size : Nat} {l : Layout} (h : Stored st size l) : st.elsize = size := by
  rcases h with rfl | ⟨rfl, rfl, rfl⟩ <;> rfl

theorem elementAt_toNat {a size i n : Nat} (hs : size * n ≤ memoryWindow) (hr : memoryAddress a + 2 * memoryWindow ≤ 2 ^ 63)
    (hi : i ≤ n) : (elementAt a size i).toNat = memoryAddress a + size * i := by
  have := Nat.mul_le_mul_left size hi
  rw [elementAt, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  simp only [memoryWindow] at *
  omega

variable {w : World} {heap : Heap} {cfg : Config} {a size : Nat} {o : HeapObject} {md : MemoryData}

/-! ## References to elements -/

private theorem Sized.refPointer_eq (h : Sized heap a size o md) (i : Nat) : refPointer md a i = memoryAddress a + size * i := by
  simp only [refPointer, h.layout]

private theorem Sized.refIndex_eq (h : Sized heap a size o md) {j : Nat} (hj : j ≤ md.length) :
    refIndex md a (elementAt a size j).toNat = j := by
  simp only [refIndex, h.layout, elementAt_toNat h.fits h.inRange hj, Nat.add_sub_cancel_left]
  exact Nat.mul_div_cancel_left _ h.positive

private theorem Sized.length_le (h : Sized heap a size o md) : md.length ≤ 2 ^ 41 :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ h.positive) h.fits

section
variable {n k : Nat} {ps : List TParam} {t : JType} {p i : BitVec 64} {bc : Val} {checked : Bool} {j K : Nat}

/-- `memoryref(ref, i)`, where `ref` is at element `j`: a reference to element `K`. -/
theorem refNew_ref (h : Sized heap a size o md) (hn : (n != w.wk.genericMemoryRef) = false) (hk : (k == w.wk.int64) = true)
    (hb : asBool w bc = some checked) (hp : p = elementAt a size j) (hj : j ≤ md.length)
    (hK : (K : Int) = j + i.toInt - 1) (hlt : K < md.length) :
    memoryRefNew w heap cfg [.struct_ (.dt n ps) [.bits t 64 p, .obj a], .bits (.dt k []) 64 i, bc] =
      .ok (.struct_ (.dt n ps) [ptrVal w (memoryAddress a + size * K), .obj a]) := by
  have hl := h.length_le
  have e : (j + ((i.toInt - 1) % 2 ^ 64).toNat) % 2 ^ 64 = K := by omega
  subst hp
  simp only [memoryRefNew, int64Arg, boolArg, bind, Result.bind, pure, hk, hb, hn, ite_true, Bool.false_eq_true, ite_false,
    h.object, h.refIndex_eq hj, e, Nat.not_le_of_lt hlt, h.refPointer_eq]

theorem refNew_ref_out (h : Sized heap a size o md) (hn : (n != w.wk.genericMemoryRef) = false) (hk : (k == w.wk.int64) = true)
    (hb : asBool w bc = some true) (hp : p = elementAt a size j) (hj : j ≤ md.length)
    (hK : ¬(1 ≤ j + i.toInt ∧ j + i.toInt ≤ md.length)) :
    memoryRefNew w heap cfg [.struct_ (.dt n ps) [.bits t 64 p, .obj a], .bits (.dt k []) 64 i, bc] =
      boundsError w (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) (.bits (.dt k []) 64 i) := by
  have hl := h.length_le
  have hi := i.toInt_lt
  have hi' := i.le_toInt
  have e : md.length ≤ (j + ((i.toInt - 1) % 2 ^ 64).toNat) % 2 ^ 64 := by omega
  subst hp
  simp only [memoryRefNew, int64Arg, boolArg, bind, Result.bind, pure, hk, hb, hn, ite_true, Bool.false_eq_true, ite_false,
    h.object, h.refIndex_eq hj, e]

/-- `memoryref(mem, i)`. -/
theorem refNew_memory (h : Sized heap a size o md) (ho : o.ty = .dt n ps) (hk : (k == w.wk.int64) = true)
    (hb : asBool w bc = some checked) (hK : (K : Int) = i.toInt - 1) (hlt : K < md.length) :
    memoryRefNew w heap cfg [.obj a, .bits (.dt k []) 64 i, bc] =
      .ok (.struct_ (.dt w.wk.genericMemoryRef ps) [ptrVal w (memoryAddress a + size * K), .obj a]) := by
  have hl := h.length_le
  have e : ((i.toInt - 1) % 2 ^ 64).toNat = K := by omega
  simp only [memoryRefNew, int64Arg, boolArg, bind, Result.bind, pure, hk, hb, ite_true, ite_false,
    h.object, ho, e, Nat.not_le_of_lt hlt, h.refPointer_eq]

theorem refNew_memory_out (h : Sized heap a size o md) (_ho : o.ty = .dt n ps) (hk : (k == w.wk.int64) = true)
    (hb : asBool w bc = some true) (hK : ¬(1 ≤ i.toInt ∧ i.toInt ≤ md.length)) :
    memoryRefNew w heap cfg [.obj a, .bits (.dt k []) 64 i, bc] = boundsError w (.obj a) (.bits (.dt k []) 64 i) := by
  have hl := h.length_le
  have hi := i.toInt_lt
  have hi' := i.le_toInt
  have e : md.length ≤ ((i.toInt - 1) % 2 ^ 64).toNat := by omega
  simp only [memoryRefNew, int64Arg, boolArg, bind, Result.bind, pure, hk, hb, ite_true, h.object, e]

theorem refOffset (h : Sized heap a size o md) (hn : (n != w.wk.genericMemoryRef) = false)
    (hp : p = elementAt a size j) (hj : j ≤ md.length) :
    memoryRefOffset w heap (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) = .ok (intVal w (j + 1)) := by
  subst hp
  simp only [memoryRefOffset, refTarget, bind, Result.bind, pure, hn, Bool.false_eq_true, ite_false, h.object,
    h.refIndex_eq hj]

end

/-! ## Loading and storing -/

/-- The layout of a memory whose elements have bytes. -/
theorem Stored.layout {l : Layout} (h : Stored md.storage size l) (positive : 0 < size) (owner : md.owner = none) :
    md.layout a = some (memoryAddress a, size) := by
  unfold MemoryData.layout
  rcases h with h | ⟨h, rfl, -⟩ <;> rw [h, owner]
  cases size with
  | zero => omega
  | succ k => rfl

/-- What is read from a memory where `x` is there. -/
theorem Stored.readElement_eq {E : Type} {C : Coding E} {l : Layout} {val : E → Val} (h : Stored md.storage C.size l)
    (S : C.Stores w l val) (fit : Cells.Fit C.size l md.cells) {elemTy : JType} {i : Nat} {x : E}
    (there : C.There md.cells.bytes (fun k => md.cells.refs[k]?) (C.size * i) x) : readElement w cfg elemTy a md i = .ok (val x) := by
  have hn := S.positive
  have hl := S.load_element fit (r := memoryRegion cfg a md) rfl rfl rfl there
  unfold readElement
  rcases h with h | ⟨h, h8, rfl⟩
  · generalize C.size = m at *
    cases m with
    | zero => omega
    | succ m => simp only [h, hl]
  · have hd := S.decode_element fit (r := memoryRegion cfg a md) rfl rfl rfl there
    rw [h8] at hd
    simp only [decode] at hd
    simp only [h, hd, bind, Result.bind, pure]

section
variable {E : Type} [Inhabited E] {C : Coding E} {l : Layout} {val : E → Val} {c : Cells} {off : Nat} {xs : Array E}
  {n s : Nat} {ps : List TParam} {t elemTy : JType} {p : BitVec 64} {bc : Val} {checked : Bool} {i K : Nat}

/-- What a load and a store have in common: the reference is to element `K`, which is element `i` of `xs`. -/
structure Access (w : World) (heap : Heap) (a : Nat) (o : HeapObject) (md : MemoryData) (C : Coding E) (l : Layout) (val : E → Val)
    (c : Cells) (off : Nat) (xs : Array E) (n s : Nat) (ps : List TParam) (elemTy : JType) (p : BitVec 64) (bc : Val)
    (checked : Bool) (i K : Nat) : Prop where
  sized : Sized heap a C.size o md
  stores : C.Stores w l val
  plain : Cells.Fit C.size l c
  storage : Stored md.storage C.size l
  cells : md.cells = C.fill c off xs
  owner : md.owner = none
  writable : md.readOnly = false
  isRef : (n != w.wk.genericMemoryRef) = false
  parts : memoryParts w (.dt n ps) = .ok (s, elemTy)
  notAtomic : (w.symbols[s]? == some "not_atomic") = true
  boundscheck : asBool w bc = some checked
  pointer : p = elementAt a C.size K
  isElement : K = off + i
  inLength : K < md.length

omit [Inhabited E] in
private theorem Access.access (h : Access w heap a o md C l val c off xs n s ps elemTy p bc checked i K)
    (op : String) (loading writing : Bool) :
    memoryAccess w heap cfg op loading writing (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) (.sym s) bc =
      .ok (elemTy, a, md, K, checked, false) := by
  have hp := h.pointer
  subst hp
  simp only [memoryAccess, refTarget, boolArg, bind, Result.bind, pure, h.isRef, Bool.false_eq_true, ite_false,
    h.sized.object, h.sized.refIndex_eq (Nat.le_of_lt h.inLength), h.boundscheck, h.parts, h.notAtomic, ite_true,
    bne_self_eq_false]

omit [Inhabited E] in
private theorem Access.nonempty (h : Access w heap a o md C l val c off xs n s ps elemTy p bc checked i K) :
    (md.length == 0) = false := by
  have := h.inLength
  simp only [beq_eq_false_iff_ne]
  omega

omit [Inhabited E] in
private theorem Access.set (h : Access w heap a o md C l val c off xs n s ps elemTy p bc checked i K) (x : E)
    (hx : isa w heap (val x) elemTy = .ok true) :
    memoryRefSet w heap cfg (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) (val x) (.sym s) bc =
      .ok (val x, heap.modify a fun o => { o with memory := some { md with cells := C.put (C.fill c off xs) K x } }) := by
  have hn := h.stores.positive
  have fit := Coding.fit_fill h.stores h.plain off xs
  have he := h.stores.encode_element fit heap K x
  simp only [memoryRefSet, h.access, bind, Result.bind, pure, h.nonempty, Bool.false_eq_true, ite_false, writeElement,
    h.stores.noAddress, hx, Bool.not_true, Bool.and_false]
  rcases h.storage with hs | ⟨hs, h8, hl⟩
  · generalize C.size = m at hn hs he
    cases m with
    | zero => omega
    | succ m => simp only [hs, h.cells, he, setMemory, h.writable, h.owner, Bool.false_eq_true, ite_false]
  · have h0 : (8 * K) % 8 = 0 := Nat.mul_mod_right 8 K
    rw [hl, h8] at he
    simp only [encode, h.stores.noAddress, h0, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, Result.ok.injEq] at he
    simp only [hs, h.cells, he, setMemory, h.writable, h.owner, Bool.false_eq_true, ite_false]

theorem refGet (h : Access w heap a o md C l val c off xs n s ps elemTy p bc checked i K) (hi : i < xs.size) :
    memoryRefGet w heap cfg (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) (.sym s) bc = .ok (val (elem xs i)) := by
  have e : elem xs i = xs[i] := by simp [elem, hi]
  have hr : readElement w cfg elemTy a md K = .ok (val xs[i]) :=
    h.storage.readElement_eq h.stores (h.cells ▸ Coding.fit_fill h.stores h.plain off xs)
      (by rw [h.cells, h.isElement]; exact Coding.fill_there h.stores c off xs hi)
  simp only [memoryRefGet, h.access, bind, Result.bind, h.nonempty, Bool.false_eq_true, ite_false, e, hr]

omit [Inhabited E] in
/-- Store `x` in the place of an element. -/
theorem refSet (h : Access w heap a o md C l val c off xs n s ps elemTy p bc checked i K) (hi : i < xs.size) (x : E)
    (hx : isa w heap (val x) elemTy = .ok true) :
    memoryRefSet w heap cfg (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) (val x) (.sym s) bc =
      .ok (val x, heap.modify a fun o => { o with memory := some { md with cells := C.fill c off (xs.setIfInBounds i x) } }) := by
  rw [h.set x hx, h.isElement, Coding.put_fill_set h.stores c off xs hi, Array.setIfInBounds, dite_eq_left hi]

omit [Inhabited E] in
/-- Store `x` right after the elements. -/
theorem refSet_push (h : Access w heap a o md C l val c off xs n s ps elemTy p bc checked i K) (hi : i = xs.size) (x : E)
    (hx : isa w heap (val x) elemTy = .ok true) :
    memoryRefSet w heap cfg (.struct_ (.dt n ps) [.bits t 64 p, .obj a]) (val x) (.sym s) bc =
      .ok (val x, heap.modify a fun o => { o with memory := some { md with cells := C.fill c off (xs.push x) } }) := by
  rw [h.set x hx, h.isElement, hi, Coding.put_fill_push]

end

/-! ## New memory -/

section
variable {E : Type} {C : Coding E} {l : Layout} {g k : Nat} {ps : List TParam} {b : BitVec 64} {info : DataTypeInfo}
  {st : ElementStorage} {zeroinit : Bool}

/-- What the kernel evaluates about a type of memory. -/
structure NewMemory (w : World) (cfg : Config) (g k : Nat) (ps : List TParam) (info : DataTypeInfo) (st : ElementStorage)
    (size : Nat) (l : Layout) (zeroinit : Bool) : Prop where
  isMemory : (g == w.wk.genericMemory) = true
  isInt : (k == w.wk.int64) = true
  known : typeInfo w (.dt g ps) = .ok info
  hasInstance : info.hasInstance = true
  storage : memoryStorage w (.dt g ps) = .ok (st, zeroinit)
  stored : Stored st size l
  positive : 0 < size
  small : size ≤ 2 ^ 20
  most : min cfg.maxAllocation memoryWindow = memoryWindow

/-- A `Memory` of `b` elements at the address `a`. None of them is written. -/
def newMemory (w : World) (C : Coding E) (g : Nat) (ps : List TParam) (st : ElementStorage) (zeroinit : Bool) (a : Nat)
    (b : BitVec 64) : HeapObject :=
  { ty := .dt g ps, fields := #[some (.bits (.dt w.wk.int64 []) 64 b), some (ptrVal w (memoryAddress a))]
    memory := some { storage := st, zeroinit, length := count b.toInt.toNat, isInstance := false, cells := C.fill {} 0 #[] } }

/-- What `memoryNew` does after it has looked up the type, for a length other than 0. -/
private theorem memoryNew_eq (h : NewMemory w cfg g k ps info st size l zeroinit) (hb : (b.toInt == 0) = false) :
    memoryNew w heap cfg (.type_ (.dt g ps)) (.bits (.dt k []) 64 b) =
      if (decide (b.toInt < 0) || decide (b.toInt.toNat * size > 2 ^ 63 - 2)) = true then
        raise w w.wk.argumentError [stringVal "invalid GenericMemory size: the number of elements is either negative or too large for system address width"]
      else if b.toInt.toNat * size > memoryWindow then
        match cfg.outOfMemoryException with
        | some k => raise w k []
        | none => .gap "missing OutOfMemoryError declaration"
      else if memoryAddress heap.size ≥ layoutBase then .gap "heap exceeds the modelled address space"
      else .ok (.obj heap.size, heap.push
        { ty := .dt g ps, fields := #[some (intVal w b.toInt.toNat), some (ptrVal w (memoryAddress heap.size))]
          memory := some { storage := st, zeroinit, length := b.toInt.toNat, isInstance := false } }) := by
  have h2 : (size == 0) = false := by have := h.positive; simp only [beq_eq_false_iff_ne]; omega
  have hs := h.storage
  have he := h.stored.elsize
  simp only [memoryNew, containsAddress, Bool.or_self, Bool.false_eq_true, ite_false, bind, Result.bind, pure, h.isMemory,
    h.isInt, ite_true, h.known, h.hasInstance, Bool.not_true, hs, he, hb, h2, h.most]
  rcases h.stored with rfl | ⟨rfl, -, -⟩ <;> (simp only [Nat.add_zero]; repeat' split) <;> simp_all

/-- `Memory{T}(undef, b)` for a positive number that fits. -/
theorem newMemory_some (h : NewMemory w cfg g k ps info st C.size l zeroinit) (hb : 0 < b.toInt) (hs : C.size * b.toInt.toNat ≤ memoryWindow)
    (ha : (memoryAddress heap.size ≥ layoutBase) = False) :
    memoryNew w heap cfg (.type_ (.dt g ps)) (.bits (.dt k []) 64 b) =
      .ok (.obj heap.size, heap.push (newMemory w C g ps st zeroinit heap.size b)) := by
  have h1 : (b.toInt == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  rw [Nat.mul_comm] at hs
  have h3 : ¬ b.toInt.toNat * C.size > 2 ^ 63 - 2 := by simp only [memoryWindow] at hs; omega
  have h4 : ¬ b.toInt < 0 := by omega
  rw [memoryNew_eq h h1]
  simp only [h3, h4, decide_false, Bool.or_self, Bool.false_eq_true, ite_false, gt_iff_lt, Nat.not_lt_of_le hs, ha]
  have h5 : intVal w (b.toInt.toNat : Int) = .bits (.dt w.wk.int64 []) 64 b := by
    rw [intVal, Int.toNat_of_nonneg (by omega), BitVec.ofInt_toInt]
  rw [show newMemory w C g ps st zeroinit heap.size b = { newMemory w C g ps st zeroinit heap.size b with
    fields := #[some (intVal w (b.toInt.toNat : Int)), some (ptrVal w (memoryAddress heap.size))] } by rw [h5]; rfl]
  rfl

theorem newMemory_none (hb : b.toInt = 0) :
    memoryNew w heap cfg (.type_ (.dt g ps)) (.bits (.dt k []) 64 b) =
      memoryNew w heap cfg (.type_ (.dt g ps)) (.bits (.dt k []) 64 0#64) := by
  rw [show b = 0#64 from BitVec.eq_of_toInt_eq hb]

theorem newMemory_negative (h : NewMemory w cfg g k ps info st size l zeroinit) (hb : b.toInt < 0) :
    memoryNew w heap cfg (.type_ (.dt g ps)) (.bits (.dt k []) 64 b) =
      raise w w.wk.argumentError [stringVal "invalid GenericMemory size: the number of elements is either negative or too large for system address width"] := by
  have h1 : (b.toInt == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [memoryNew_eq h h1, hb, decide_true, Bool.true_or, ite_true]

theorem newMemory_invalid (h : NewMemory w cfg g k ps info st size l zeroinit) (hs : 2 ^ 63 - 2 < size * b.toInt.toNat) :
    memoryNew w heap cfg (.type_ (.dt g ps)) (.bits (.dt k []) 64 b) =
      raise w w.wk.argumentError [stringVal "invalid GenericMemory size: the number of elements is either negative or too large for system address width"] := by
  rw [Nat.mul_comm] at hs
  have h1 : (b.toInt == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    intro e
    simp [e] at hs
  simp only [memoryNew_eq h h1, gt_iff_lt, hs, decide_true, Bool.or_true, ite_true]

theorem newMemory_tooLarge {e : Nat} (h : NewMemory w cfg g k ps info st size l zeroinit) (he : cfg.outOfMemoryException = some e)
    (hs : memoryWindow < size * b.toInt.toNat) (hs' : size * b.toInt.toNat ≤ 2 ^ 63 - 2) :
    memoryNew w heap cfg (.type_ (.dt g ps)) (.bits (.dt k []) 64 b) = raise w e [] := by
  rw [Nat.mul_comm] at hs hs'
  have h1 : (b.toInt == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    intro e
    simp [e] at hs
  have h4 : ¬ b.toInt < 0 := by
    intro e
    simp [Int.toNat_of_nonpos (Int.le_of_lt e)] at hs
  simp only [memoryNew_eq h h1, gt_iff_lt, Nat.not_lt_of_le hs', h4, decide_false, Bool.or_self, Bool.false_eq_true, ite_false, hs, ite_true, he]

end

/-- The size of an array as Julia stores it. -/
def sizeBits {E : Type} (xs : Array E) : BitVec 64 := BitVec.ofNat 64 xs.size

theorem size_known {k : Nat} {b : BitVec 64} (h : b.toInt = k) : b = BitVec.ofNat 64 k := by
  rw [← BitVec.ofInt_toInt (x := b), h, BitVec.ofInt_natCast]

theorem size_eq {E : Type} {xs : Array E} {b : BitVec 64} (h : b.toInt = xs.size) : b = sizeBits xs := by
  rw [sizeBits, ← BitVec.ofInt_toInt (x := b), h, BitVec.ofInt_natCast]

/-! ## Readable elements

`f` takes the number that a memory holds to the one that the reader sees. -/

section
variable {E α : Type} {f : E → α} {xs : Array E} {v : Array α}

theorem map_push_eq {e : E} {x : α} (h : xs.map f = v) (hx : f e = x) : (xs.push e).map f = v.push x := by
  subst h hx; exact Array.map_push

theorem map_set_eq {e : E} {x : α} (i : Nat) (h : xs.map f = v) (hx : f e = x) :
    (xs.setIfInBounds i e).map f = v.setIfInBounds i x := by
  subst h hx; exact Array.map_setIfInBounds

theorem map_pop_eq (h : xs.map f = v) : xs.pop.map f = v.pop := by rw [← h, Array.map_pop]
theorem map_extract_eq {i j j' : Nat} (h : xs.map f = v) (hj : j = j') : (xs.extract i j).map f = v.extract i j' := by
  subst hj; rw [← h, Array.map_extract]
theorem map_append_eq {ys : Array E} {u : Array α} (h : xs.map f = v) (h' : ys.map f = u) : (xs ++ ys).map f = v ++ u := by
  rw [← h, ← h', Array.map_append]
theorem map_stored {g : α → E} (hf : ∀ x, f (g x) = x) (v : Array α) : (v.map g).map f = v := by
  simp [Function.comp_def, hf]

variable [Inhabited E] [Inhabited α]

theorem elem_map (hf : f default = default) (i : Nat) : elem (xs.map f) i = f (elem xs i) := by
  unfold elem
  by_cases h : i < xs.size
  · simp [Array.getD, h]
  · simp [Array.getD, h, hf]

/-- An element of machine numbers, where `v` has the readable ones and `g` is the way back. -/
theorem elem_stored {g : α → E} (hg : ∀ e, g (f e) = e) (hf : f default = default) (h : xs.map f = v) (i : Nat) :
    elem xs i = g (elem v i) := by
  rw [← h, elem_map hf, hg]
end

theorem empty_of_size {α : Type} {v : Array α} (h : v.size.toInt64 = 0) (hv : v.size < 2 ^ 63) : v = #[] := by
  have h := congrArg Int64.toInt h
  rw [Int64.toInt_ofNat_of_lt hv] at h
  exact Array.eq_empty_of_size_eq_zero (by simpa using h)

theorem ite_eq_either {α : Type} {q : Prop} [Decidable q] {a b c : α} (h : q → a = c) (h' : ¬q → b = c) : (if q then a else b) = c := by
  split
  · exact h ‹_›
  · exact h' ‹_›

theorem inRange {i n : BitVec 64} (h : 0 ≤ n.toInt) : ((i - 1#64).toNat < n.toNat) = (1 ≤ i.toInt ∧ i.toInt ≤ n.toInt) := by
  have hi := BitVec.toInt_eq_toNat_cond i
  have hn := BitVec.toInt_eq_toNat_cond n
  have := i.isLt
  have := n.isLt
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, eq_iff_iff] at *
  split at hi <;> split at hn <;> omega

theorem inRange_from {i n : BitVec 64} (h : 0 ≤ n.toInt) (hi : 1 ≤ i.toInt) : ((i - 1#64).toNat < n.toNat) = (i.toInt ≤ n.toInt) := by
  rw [inRange h]; simp [hi]

end J2L.Import
