import Julia2Lean.Import.FixedCells
import Julia2Lean.Import.VectorSteps

/-! # Copying elements between vectors, and comparing references -/

namespace J2L.Import

variable {w : World} {heap : Heap} {cfg : Config} {E : Type} {C : Coding E} {l : Layout} {val : E → Val}

/-- Non-atomic accesses must avoid Julia's pending-finalizers flag. -/
structure Reachable (w : World) (a : Nat) : Prop where
  noFlag : (w.cGlobals.any fun (s, addr) => addr == a && w.symbols[s]? == some "jl_gc_have_pending_finalizers") = false

/-- The elements have no padding. -/
def Coding.Full (C : Coding E) : Prop := ∀ x, (C.bytes x).map (·.1) = List.range C.size

/-- The layout decides whether there is padding. -/
theorem Coding.StoresAt.full (S : C.StoresAt w l val) (h : (byteOffsets l == List.range C.size) = true) : C.Full :=
  fun x => (S.bytes_at x).trans (eq_of_beq h)

/-- Elements without padding have no references, because the coding has no bytes at a reference. -/
private theorem Coding.Full.noRefs (hf : C.Full) (S : C.Stores w l val) (x : E) : refOffsets l = [] := by
  cases e : refOffsets l with
  | nil => rfl
  | cons r rs =>
    have hr : r ∈ refOffsets l := e ▸ List.mem_cons_self
    have hlt : r ∈ byteOffsets l := by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ((S.refs_at x).symm ▸ hr)
      rw [← S.bytes_at x, hf x]
      exact List.mem_range.mpr (S.refs_inside x b hb)
    exact absurd (by simp only [wordOf, S.refs_word r hr, Nat.sub_zero]) (S.apart r hlt r hr)

/-- A sized memory holds its own data. -/
theorem Sized.raw {a size : Nat} {o : HeapObject} {md : MemoryData} (h : Sized heap a size o md) :
    heap[a]? = some o ∧ o.memory = some md ∧ (md.owner = none ∨ md.owner = some a) := by
  have ho := h.object
  have hl := h.layout
  unfold memoryObject at ho
  cases e : heap[a]? with
  | none => simp [e] at ho
  | some o₁ =>
    cases e₁ : o₁.memory with
    | none => simp [e, e₁] at ho
    | some m =>
      cases e₂ : m.owner with
      | none =>
        simp only [e, e₁, e₂, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        exact ⟨rfl, e₁, .inl e₂⟩
      | some b =>
        simp only [e, e₁, e₂, Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at ho
        obtain ⟨d, hd, rfl, rfl⟩ := ho
        have hb : b = a := by
          simp only [MemoryData.layout] at hl
          split at hl <;> simp_all
        subst hb
        simp only [e, Option.bind_some, e₁, Option.some.injEq] at hd
        subst hd
        cases m
        cases e₂
        exact ⟨rfl, e₁, .inr rfl⟩

private theorem Sized.le_extent {a size : Nat} {o : HeapObject} {md : MemoryData} (h : Sized heap a size o md) :
    size * md.length ≤ md.extent := by
  have hl := h.layout
  rw [Nat.mul_comm]
  unfold MemoryData.extent
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_eq ?_)) (Nat.le_add_right _ _)
  unfold MemoryData.layout at hl
  split at hl <;> simp_all [ElementStorage.elsize]

private theorem Sized.offset_bytes {a size j : Nat} {o : HeapObject} {md : MemoryData}
    (h : Sized heap a size o md) (hj : j ≤ md.length) : (Offset.mk size j).bytes = size * j := by
  have hm := Nat.le_trans (Nat.mul_le_mul_left size hj) h.fits
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hm (by decide))

private theorem offsetDifference_self {a : Nat} {x : Int} (hin : inAllocation w heap (.object a, x) = true) :
    offsetDifference w heap (.object a, x) (.object a, x) = .ok 0 := by
  simp [offsetDifference, hin, pure]

/-- Distinct memory objects can represent the same instance exactly when
both have length zero and they have the same type. -/
theorem identical_memory {a b : Nat} {o o' : HeapObject} {md md' : MemoryData} {ps ps' : List TParam} {both : Bool}
    (ha : heap[a]? = some o) (hb : heap[b]? = some o') (hne : (a == b) = false)
    (ht : o.ty = .dt w.wk.genericMemory ps) (ht' : o'.ty = .dt w.wk.genericMemory ps')
    (hm : o.memory = some md) (hm' : o'.memory = some md')
    (hc : canonicalEgal w heap cfg (.obj a) (.obj b) = .ok false)
    (h : decide (md.length = 0 ∧ md'.length = 0) = both) :
    identical w heap cfg (.obj a) (.obj b) = .ok (both && typeEgal [] o.ty o'.ty true) := by
  have e : sameEmptyMemory w heap a b = (decide (md.length = 0 ∧ md'.length = 0) && typeEgal [] o.ty o'.ty true) := by
    by_cases x : md.length = 0 <;> by_cases y : md'.length = 0 <;>
      simp [sameEmptyMemory, emptyMemoryType, guard, ha, hb, ht, ht', hm, hm', x, y] <;> rfl
  simp only [identical, hne, Bool.false_eq_true, ite_false, e, h, hc]
  cases both <;> cases typeEgal [] o.ty o'.ty true <;> rfl

/-- A reference to an element is identical to itself: its pointer lies inside the memory. -/
theorem identical_ref {a size j : Nat} {o : HeapObject} {md : MemoryData} {tag t : JType} (h : Sized heap a size o md)
    (hj : j ≤ md.length) (hs : sameType w tag tag (ofValues := true) = .ok true)
    (ht : typeEgal [] t t true = true) (hchoice : cfg.addressChoice = none) :
    identical w heap cfg (.struct_ tag [.pointer t (.object a) ⟨size, j⟩, .obj a])
      (.struct_ tag [.pointer t (.object a) ⟨size, j⟩, .obj a]) = .ok true := by
  have hm := Nat.le_trans (Nat.mul_le_mul_left size hj) h.le_extent
  obtain ⟨h1, h2, -⟩ := h.raw
  have hin : inAllocation w heap (.object a, Int.ofNat (size * j)) = true := by
    simp only [inAllocation, h1, Int.ofNat_eq_natCast]
    split
    · rfl
    · rw [ite_eq_right (Int.not_lt.mpr (Int.natCast_nonneg _))]
      obtain ⟨ty, fields, memory, unexported⟩ := o
      cases h2
      exact decide_eq_true hm
  have hd := offsetDifference_self hin
  have hp : addressEqual w heap cfg (.addr (.object a) ⟨size, j⟩) (.addr (.object a) ⟨size, j⟩) = .ok true := by
    simp only [addressEqual, emptyAlias, bne_self_eq_false, Bool.false_and, hchoice, Option.isSome_none,
      Bool.false_eq_true, ite_false, Pointer.location, h.offset_bytes hj, beq_self_eq_true, ite_true, hd]
    rfl
  unfold identical
  simp [hs, identicalFields, bind, Result.bind, identical, ht, hp]

theorem Sized.place {a size j k : Nat} {o : HeapObject} {md : MemoryData} (h : Sized heap a size o md)
    (r : Reachable w a) (hj : j + k ≤ md.length) :
    place w heap (.addr (.object a) ⟨size, j⟩) (size * k) = .ok (.memory a md (size * j)) := by
  have hm := Nat.le_trans (Nat.mul_le_mul_left size hj) h.le_extent
  rw [Nat.mul_add] at hm
  have hbound : ∀ nul, size * j + size * k ≤ md.extent + nul := fun _ => Nat.le_trans hm (Nat.le_add_right _ _)
  simp [J2L.place, h.offset_bytes (j := j) (by omega), h.object, r.noFlag, hbound, pure]

/-- Bytes as `moveBytes` stores them. -/
private def setBytes (m : IdMap UInt8) (base : Nat) (bs : List (Option UInt8)) : IdMap UInt8 :=
  (bs.zipIdx base).foldl (fun m (b, k) => m.set k b) m

private theorem setBytes_append (m : IdMap UInt8) (base : Nat) (as bs : List (Option UInt8)) :
    setBytes m base (as ++ bs) = setBytes (setBytes m base as) (base + as.length) bs := by
  simp only [setBytes, List.zipIdx_append, List.foldl_append]

private theorem setBytes_eq (base : Nat) : ∀ (bs : List (Nat × UInt8)) (i : Nat) (m : IdMap UInt8),
    bs.map (·.1) = List.range' i bs.length → setBytes m (base + i) (bs.map fun b => some b.2) = writeBytes m base bs
  | [], _, _, _ => rfl
  | b :: bs, i, m, h => by
    rw [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at h
    have := setBytes_eq base bs (i + 1) (m.insert (base + b.1) b.2) h.2
    rw [← Nat.add_assoc] at this
    rw [← h.1] at this ⊢
    exact this

/-- One element, whose bytes `g` finds from `d` on. -/
private theorem setBytes_put (hf : C.Full) (g : Nat → Option UInt8) (d j : Nat) (c : Cells) (x : E) (hx : C.refs x = [])
    (h : ∀ b ∈ C.bytes x, g (d + b.1) = some b.2) :
    { c with bytes := setBytes c.bytes (C.size * j) ((List.range C.size).map fun k => g (d + k)) } = C.put c j x := by
  have hl : (C.bytes x).length = C.size := by simpa using congrArg List.length (hf x)
  have e : (List.range C.size).map (fun k => g (d + k)) = (C.bytes x).map fun b => some b.2 := by
    rw [← hf x, List.map_map]
    exact List.map_congr_left h
  rw [e, Coding.put, Coding.write, hx, ← setBytes_eq _ _ 0 _ (by rw [hf x, hl, List.range_eq_range']), Nat.add_zero]
  rfl

private theorem setBytes_fill (hf : C.Full) (hx : ∀ x, C.refs x = []) (g : Nat → Option UInt8) (c : Cells) (off i : Nat) (xs ys : Array E) : ∀ k,
    (hi : i + k ≤ xs.size) → (∀ j (_ : j < k), ∀ b ∈ C.bytes (xs[i + j]'(by omega)), g (C.size * j + b.1) = some b.2) →
    { C.fill c off ys with bytes := setBytes (C.fill c off ys).bytes (C.size * (off + ys.size)) ((List.range (C.size * k)).map g) } =
      C.fill c off (ys ++ xs.extract i (i + k))
  | 0, _, _ => by
    have e : xs.extract i (i + 0) = #[] := Array.eq_empty_of_size_eq_zero (by rw [Array.size_extract]; omega)
    rw [e, Array.append_empty]
    rfl
  | k + 1, hi, h => by
    have ih := setBytes_fill hf hx g c off i xs ys k (by omega) fun j hj => h j (by omega)
    have one := setBytes_put hf g (C.size * k) (off + ys.size + k) (C.fill c off (ys ++ xs.extract i (i + k)))
      (xs[i + k]'(by omega)) (hx _) (h k (by omega))
    have hs : off + ys.size + k = off + (ys ++ xs.extract i (i + k)).size := by
      simp only [Array.size_append, Array.size_extract]; omega
    rw [← Nat.add_assoc, Array.extract_succ_right (by omega) (by omega), Array.append_push, ← Coding.put_fill_push, ← hs, ← one, ← ih,
      Nat.mul_succ, List.range_add, List.map_append, setBytes_append, List.map_map, List.length_map, List.length_range,
      ← Nat.mul_add]
    rfl

private theorem setBytes_some (S : C.Stores w l val) (hf : C.Full) {g : Nat → Option UInt8} {i k : Nat} {xs : Array E} (hi : i + k ≤ xs.size)
    (h : ∀ j (_ : j < k), ∀ b ∈ C.bytes (xs[i + j]'(by omega)), g (C.size * j + b.1) = some b.2) :
    ((List.range (C.size * k)).map g).any Option.isNone = false := by
  rw [List.any_eq_false]
  intro v hv
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hv
  rw [List.mem_range] at hn
  have hq : n / C.size < k := Nat.div_lt_of_lt_mul hn
  have hm : n % C.size ∈ (C.bytes (xs[i + n / C.size]'(by omega))).map (·.1) := by
    rw [hf]; exact List.mem_range.mpr (Nat.mod_lt _ S.positive)
  obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
  have := h _ hq b hb
  rw [e, Nat.div_add_mod] at this
  simp [this]

theorem Sized.setMemory {a size : Nat} {o : HeapObject} {md : MemoryData} (h : Sized heap a size o md) (hr : md.readOnly = false)
    (c : Cells) : setMemory heap a { md with cells := c } =
      .ok (heap.modify a fun o => { o with memory := some { md with cells := c } }) := by
  obtain ⟨h1, h2, h3 | h3⟩ := h.raw
  · simp only [J2L.setMemory, hr, h3, Bool.false_eq_true, ite_false]
  · simp only [J2L.setMemory, hr, h3, Bool.false_eq_true, ite_false]
    congr 1
    apply Array.ext_getElem?
    intro i
    simp only [Array.getElem?_modify]
    split
    · rename_i e
      subst e
      simp [h1, h2, h3, hr]
    · rfl

/-- The byte `k` of the source, as `moveBytes` reads it. -/
private def sourceByte (r : Region) (k : Nat) : Option UInt8 :=
  match r.bytes[k]? with
  | some b => some b
  | none => if r.filled then some (UInt8.ofNat (r.byte k)) else none

/-- `moveBytes` without references or addresses. An uninitialized destination can receive absent bytes. -/
private theorem moveBytes_plain {d s : Pointer} {n i j a a' : Nat} {md md' : MemoryData} {m : IdMap UInt8} {heap' : Heap} (hn : (n == 0) = false)
    (hs : place w heap s n = .ok (.memory a md i)) (hd : place w heap d n = .ok (.memory a' md' j))
    (hp : md.cells.refs = .empty ∧ md.cells.addresses = .empty) (hp' : md'.cells.refs = .empty ∧ md'.cells.addresses = .empty)
    (hgap : ((memoryRegion cfg a' md').filled &&
      ((List.range n).map fun k => sourceByte (memoryRegion cfg a md) (i + k)).any Option.isNone) = false)
    (hm : setBytes md'.cells.bytes j ((List.range n).map fun k => sourceByte (memoryRegion cfg a md) (i + k)) = m)
    (hset : setMemory heap a' { md' with cells := { md'.cells with bytes := m } } = .ok heap') :
    moveBytes w heap cfg d s n = .ok heap' := by
  have hw : (wordsOf i n).filter (fun k =>
      ((memoryRegion cfg a md).ref k).isSome || ((memoryRegion cfg a md).address k).isSome) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k _
    simp only [memoryRegion, hp.1, hp.2]
    exact Bool.false_ne_true
  have hrel : md'.cells.release j n = .ok md'.cells := by
    rw [Cells.release, hp'.1, hp'.2]
  have hz : (md'.cells.refs.size + md'.cells.addresses.size != 0) = false := by
    rw [hp'.1, hp'.2]; rfl
  subst hm
  simp only [moveBytes, hn, Bool.false_eq_true, ite_false, bind, Result.bind, pure, hs, hd,
    Place.region, hw, List.any_nil, List.map_nil, List.isEmpty_nil, Bool.not_true,
    Bool.false_and, updatePlace, hrel, List.foldl_nil, hz, Bool.and_false]
  exact (ite_eq_right fun e => Bool.false_ne_true (hgap.symm.trans e)).trans hset

/-- `memmove` of `k` elements from element `i` of `xs` to right behind the elements `ys` of a memory, which can be the same one. -/
theorem moveBytes_append {a a' i k off off' : Nat} {o o' : HeapObject} {md md' : MemoryData} {c c' : Cells} {xs ys : Array E}
    (S : C.Stores w l val) (h : Sized heap a C.size o md) (h' : Sized heap a' C.size o' md')
    (hc : md.cells = C.fill c off xs) (hp : Cells.Fit C.size l c) (hc' : md'.cells = C.fill c' off' ys) (hp' : Cells.Fit C.size l c')
    (hr : md'.readOnly = false) (hi : i + k ≤ xs.size) (hin : off + i + k ≤ md.length) (hin' : off' + ys.size + k ≤ md'.length) (hk : 0 < k)
    (hf : C.Full) (r : Reachable w a) (r' : Reachable w a') :
    moveBytes w heap cfg (.addr (.object a') ⟨C.size, off' + ys.size⟩) (.addr (.object a) ⟨C.size, off + i⟩) (C.size * k) =
      .ok (heap.modify a' fun o => { o with memory := some { md' with cells := C.fill c' off' (ys ++ xs.extract i (i + k)) } }) := by
  have hn : (C.size * k == 0) = false := by
    have := Nat.mul_pos S.positive hk
    simp only [beq_eq_false_iff_ne]; omega
  have noRefs := hf.noRefs S (xs[i]'(by omega))
  have hx : ∀ x, C.refs x = [] := fun x => List.map_eq_nil_iff.mp ((S.refs_at x).trans noRefs)
  have plain {c : Cells} (h : Cells.Fit C.size l c) : c.refs = .empty ∧ c.addresses = .empty := h.2.1 noRefs
  have hb : ∀ j (_ : j < k), ∀ b ∈ C.bytes (xs[i + j]'(by omega)),
      sourceByte (memoryRegion cfg a md) (C.size * (off + i) + (C.size * j + b.1)) = some b.2 := by
    intro j hj b hb
    have := (Coding.fill_there S c off xs (i := i + j) (by omega)).1 b hb
    rw [← Nat.add_assoc, Nat.mul_add, Nat.add_assoc, ← hc] at this
    have e : (memoryRegion cfg a md).bytes = md.cells.bytes := rfl
    simp only [sourceByte, e, this]
  have hany := setBytes_some S hf (g := fun k => sourceByte (memoryRegion cfg a md) (C.size * (off + i) + k)) hi hb
  have hfin := setBytes_fill hf hx (fun k => sourceByte (memoryRegion cfg a md) (C.size * (off + i) + k)) c' off' i xs ys k hi hb
  rw [← hc'] at hfin
  refine moveBytes_plain hn (h.place r hin) (h'.place r' hin') (plain (hc ▸ Coding.fit_fill S hp off xs)) (plain (hc' ▸ Coding.fit_fill S hp' off' ys))
    (by rw [hany, Bool.and_false]) rfl ?_
  rw [hfin]
  exact h'.setMemory hr _

private theorem heapCFunction_memmove (ret : JType) (d s n : Val) :
    heapCFunction w heap cfg "memmove" ret [d, s, n] =
      (pointerArg w cfg d).bind fun d => (pointerResult w cfg ret d).bind fun v => (pointerArg w cfg s).bind fun s =>
        (nativeArg w n).bind fun n => (moveBytes w heap cfg d s n).bind fun h => .ok (v, h) := rfl

private theorem get?_setBytes (m : IdMap UInt8) (base : Nat) (f : Nat → Option UInt8) {k n : Nat} (hk : k < n) :
    (setBytes m base ((List.range n).map f))[base + k]? = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, setBytes_append, List.length_map, List.length_range]
    change ((setBytes m base ((List.range n).map f)).set (base + n) (f n))[base + k]? = f k
    by_cases h : k = n
    · subst k; exact IdMap.get?_set_self _ _ _
    · rw [IdMap.get?_set_ne _ (by omega)]
      exact ih (by omega)

/-- The copied bytes include the padding, even where the source has no byte. The source and
destination here are snapshots before the write, so their ranges can overlap. -/
def copiedCells (cfg : Config) (a : Nat) (src dst : MemoryData) (i j n : Nat) : Cells :=
  { bytes := setBytes dst.cells.bytes j ((List.range n).map fun k => sourceByte (memoryRegion cfg a src) (i + k)) }

theorem fit_copiedCells (size : Nat) (l : Layout) (cfg : Config) (a : Nat) (src dst : MemoryData) (i j n : Nat) :
    Cells.Fit size l (copiedCells cfg a src dst i j n) :=
  fit_empty

theorem fixed_copiedCells (cfg : Config) (a : Nat) (src dst : MemoryData) (i j n : Nat) : Cells.Fixed (copiedCells cfg a src dst i j n) :=
  fun _ => rfl

theorem copiedCells_get {cfg : Config} {a : Nat} {src dst : MemoryData} {i j n k : Nat} {v : UInt8}
    (hk : k < n) (h : src.cells.bytes[i + k]? = some v) :
    (copiedCells cfg a src dst i j n).bytes[j + k]? = some v := by
  simp only [copiedCells, get?_setBytes _ _ _ hk, sourceByte, memoryRegion, h]

/-- Moving a whole vector of reference-free elements. Only the field bytes need to be present. -/
theorem memmove_padded {a a' k off K K' : Nat} {o o' : HeapObject} {md md' : MemoryData} {c : Cells} {xs : Array E}
    {t t' t₃ ret : JType} {p p' : Offset} {m : Nat} {n : BitVec m}
    (S : C.Stores w l val) (h : Sized heap a C.size o md) (h' : Sized heap a' C.size o' md')
    (hc : md.cells = C.fill c off xs) (hp : Cells.Fit C.size l c) (hd : Cells.Fit C.size l md'.cells)
    (hr : md'.readOnly = false) (hi : k = xs.size) (hin : K + k ≤ md.length) (hin' : K' + k ≤ md'.length) (hk : 0 < k)
    (hK : K = off) (hn : n.toNat = C.size * k)
    (hsrc : p = ⟨C.size, K⟩) (hdst : p' = ⟨C.size, K'⟩)
    (ht : isPointerType w t = true) (ht' : isPointerType w t' = true) (ht₃ : isPointerType w t₃ = false) (hret : isPointerType w ret = true)
    (noRefs : refOffsets l = []) (unfilled : (memoryRegion cfg a' md').filled = false) (r : Reachable w a) (r' : Reachable w a') :
    heapCFunction w heap cfg "memmove" ret [.pointer t' (.object a') p', .pointer t (.object a) p, .bits t₃ m n] =
      .ok (.pointer ret (.object a') p', heap.modify a' fun o =>
        { o with memory := some { md' with cells := C.fill (copiedCells cfg a md md' (C.size * off) (C.size * K') (C.size * k)) K' xs } }) := by
  subst hsrc hdst K hi
  let bg := copiedCells cfg a md md' (C.size * off) (C.size * K') (C.size * xs.size)
  have same : bg = C.fill bg K' xs := by
    refine Coding.eq_fill S bg K' xs fun j hj => ⟨fun b hb => ?_, ?_⟩
    · have lt : C.size * j + b.1 < C.size * xs.size := by
        have := Nat.mul_le_mul_left C.size (Nat.succ_le_of_lt hj)
        rw [Nat.mul_succ] at this
        have := S.inside _ _ hb
        omega
      have src := (Coding.fill_there S c off xs hj).1 b hb
      rw [← hc, Nat.mul_add, Nat.add_assoc] at src
      rw [Nat.mul_add, Nat.add_assoc]
      exact copiedCells_get lt src
    · have e := List.map_eq_nil_iff.mp ((S.refs_at xs[j]).trans noRefs)
      simp only [e, List.not_mem_nil, false_implies, implies_true]
  have plain {c : Cells} (fit : Cells.Fit C.size l c) : c.refs = .empty ∧ c.addresses = .empty := fit.2.1 noRefs
  have hn₀ : (C.size * xs.size == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.mul_pos S.positive hk))
  have hm : moveBytes w heap cfg (.addr (.object a') ⟨C.size, K'⟩) (.addr (.object a) ⟨C.size, off⟩) (C.size * xs.size) =
      .ok (heap.modify a' fun o => { o with memory := some { md' with cells := C.fill bg K' xs } }) := by
    refine moveBytes_plain (m := bg.bytes) hn₀ (h.place r hin) (h'.place r' hin') (plain (hc ▸ Coding.fit_fill S hp off xs))
      (plain hd) (by rw [unfilled, Bool.false_and]) rfl ?_
    have e : { md'.cells with bytes := bg.bytes } = bg := by
      change Cells.mk bg.bytes md'.cells.refs md'.cells.addresses = bg
      rw [(plain hd).1, (plain hd).2]
      rfl
    rw [e, ← same]
    exact h'.setMemory hr _
  rw [← hn] at hm
  simp only [heapCFunction_memmove, pointerArg, ht, ht', nativeArg, ht₃, pointerResult, hret, ite_true, Bool.false_eq_true, ite_false,
    Result.bind, Pointer.val, hm, bg]

/-- The same as a call of the C function, whose third argument is the number of bytes. -/
theorem memmove_append {a a' i k off off' K K' : Nat} {o o' : HeapObject} {md md' : MemoryData} {c c' : Cells} {xs ys : Array E}
    {t t' t₃ ret : JType} {p p' : Offset} {m : Nat} {n : BitVec m}
    (S : C.Stores w l val) (h : Sized heap a C.size o md) (h' : Sized heap a' C.size o' md')
    (hc : md.cells = C.fill c off xs) (hp : Cells.Fit C.size l c) (hc' : md'.cells = C.fill c' off' ys) (hp' : Cells.Fit C.size l c')
    (hr : md'.readOnly = false) (hi : i + k ≤ xs.size) (hin : K + k ≤ md.length) (hin' : K' + k ≤ md'.length) (hk : 0 < k)
    (hK : K = off + i) (hK' : K' = off' + ys.size) (hn : n.toNat = C.size * k)
    (hsrc : p = ⟨C.size, K⟩) (hdst : p' = ⟨C.size, K'⟩)
    (ht : isPointerType w t = true) (ht' : isPointerType w t' = true) (ht₃ : isPointerType w t₃ = false) (hret : isPointerType w ret = true)
    (hf : C.Full) (r : Reachable w a) (r' : Reachable w a') :
    heapCFunction w heap cfg "memmove" ret [.pointer t' (.object a') p', .pointer t (.object a) p, .bits t₃ m n] =
      .ok (.pointer ret (.object a') p', heap.modify a' fun o => { o with memory := some { md' with cells := C.fill c' off' (ys ++ xs.extract i (i + k)) } }) := by
  subst hsrc hdst hK hK'
  have hm := moveBytes_append (cfg := cfg) S h h' hc hp hc' hp' hr hi hin hin' hk hf r r'
  rw [← hn] at hm
  simp only [heapCFunction_memmove, pointerArg, ht, ht', nativeArg, ht₃, pointerResult, hret, ite_true, Bool.false_eq_true, ite_false, Result.bind,
    Pointer.val, hm]

theorem foreign_memmove {bindings : List (Nat × Nat)} {ret : JType} {args : List Val} {v : Val} {heap' : Heap}
    (h : heapCFunction w heap cfg "memmove" ret args = .ok (v, heap')) (h₀ : containAddresses args = false) :
    cFunctionWithIdSet w heap bindings cfg "memmove" ret args = .ok (v, heap', bindings) := by
  have hc : cFunction w heap bindings cfg "memmove" ret args = .ok (v, heap', bindings) := by
    simp [cFunction, h, bind, Result.bind, pure]
  simp [cFunctionWithIdSet, h₀, hc, LocalOp.unsupported]

private theorem evalArg_slot (fr : Frame) (slot : Option Nat) : evalArg w { fr with resultSlot := slot } = evalArg w fr := by
  funext a
  cases a <;> rfl

section
variable {fr : Frame} {rest : List Frame} {exceptions : List Val} {scope : Val} {muladds : ChoiceCount} {nextTVar : Nat}
  {bindings b : List (Nat × Nat)} {name : String} {x : Option String} {ret : JType} {as : List Arg} {args : List Val} {v : Val} {heap' : Heap}

/-- A statement that calls a C function and drops the result. -/
theorem step_foreigncall (hpc : (fr.pc == 0) = false) (hs : fr.body.code[fr.pc - 1]? = some (.eval (.foreigncall name x ret as)))
    (ha : as.mapM (evalArg w fr) = .ok args) (hr : (freeType ret).isEmpty = true)
    (hf : cFunctionWithIdSet w heap bindings cfg name (foreignReturnType w fr ret) args = .ok (v, heap', b)) :
    run 1 ⟨w, cfg, heap, fr :: rest, exceptions, scope, .running, muladds, nextTVar, bindings⟩ =
      ⟨w, cfg, heap', { fr with resultSlot := none } :: rest, exceptions, scope, .returning (foreignResult cfg.memcmpSizes muladds.calls name v),
        if name == "memcmp" then { muladds with calls := muladds.calls + 1 } else muladds, nextTVar, b⟩ := by
  have ht : foreignReturnType w { fr with resultSlot := none } ret = foreignReturnType w fr ret := rfl
  simp only [run, step, hpc, Bool.false_eq_true, ite_false, hs, stepStatement, evalRhs, evalArg_slot, ha, hr, Bool.not_true,
    Bool.and_false, Bool.false_and, ht, hf, bind, Result.bind, pure, State.complete, completeAction, Rhs.nextChoice]

/-- A foreign allocation that asks for more memory than the model provides. -/
theorem step_foreigncall_oom {slot : Option Nat} (hpc : (fr.pc == 0) = false)
    (hs : fr.body.code[fr.pc - 1]? = some (match slot with
      | none => .eval (.foreigncall name x ret as)
      | some i => .assign i (.foreigncall name x ret as)))
    (ha : as.mapM (evalArg w fr) = .ok args) (hr : (freeType ret).isEmpty = true)
    (hf : cFunctionWithIdSet w heap bindings cfg name (foreignReturnType w fr ret) args = .gap outOfMemoryGap) :
    (run 1 ⟨w, cfg, heap, fr :: rest, exceptions, scope, .running, muladds, nextTVar, bindings⟩).control =
      .finished (.gap outOfMemoryGap) := by
  have ht : foreignReturnType w { fr with resultSlot := slot } ret = foreignReturnType w fr ret := rfl
  cases slot <;> simp only [run, step, hpc, Bool.false_eq_true, ite_false, hs, stepStatement, evalRhs, evalArg_slot, ha,
    hr, Bool.not_true, Bool.and_false, Bool.false_and, ht, hf, bind, Result.bind, State.complete]

/-- A statement that assigns the result of a C function to slot `i`. -/
theorem step_foreigncall_assign {i : Nat} (hpc : (fr.pc == 0) = false)
    (hs : fr.body.code[fr.pc - 1]? = some (.assign i (.foreigncall name x ret as)))
    (ha : as.mapM (evalArg w fr) = .ok args) (hr : (freeType ret).isEmpty = true)
    (hf : cFunctionWithIdSet w heap bindings cfg name (foreignReturnType w fr ret) args = .ok (v, heap', b)) :
    run 1 ⟨w, cfg, heap, fr :: rest, exceptions, scope, .running, muladds, nextTVar, bindings⟩ =
      ⟨w, cfg, heap', { fr with resultSlot := some i } :: rest, exceptions, scope, .returning (foreignResult cfg.memcmpSizes muladds.calls name v),
        if name == "memcmp" then { muladds with calls := muladds.calls + 1 } else muladds, nextTVar, b⟩ := by
  have ht : foreignReturnType w { fr with resultSlot := some i } ret = foreignReturnType w fr ret := rfl
  simp only [run, step, hpc, Bool.false_eq_true, ite_false, hs, stepStatement, evalRhs, evalArg_slot, ha, hr, Bool.not_true,
    Bool.and_false, Bool.false_and, ht, hf, bind, Result.bind, pure, State.complete, completeAction, Rhs.nextChoice]

end

theorem builtin_identical {bindings : List (Nat × Nat)} {a b : Val} {r : Bool} (h : identical w heap cfg a b = .ok r) :
    builtin w heap cfg .«===» [a, b] none bindings = .ok (.value (boolVal w r) heap) := by
  have : builtin w heap cfg .«===» [a, b] none bindings = ((identical w heap cfg a b).bind fun r => .ok (boolVal w r)).bind fun v => .ok (.value v heap) := by
    unfold builtin; rfl
  rw [this, h]; rfl

/-- `memmove_append` for all elements of `xs` and a memory without elements. -/
theorem memmove_all {a a' k off off' K K' : Nat} {o o' : HeapObject} {md md' : MemoryData} {c c' : Cells} {xs : Array E}
    {t t' t₃ ret : JType} {p p' : Offset} {m : Nat} {n : BitVec m}
    (S : C.Stores w l val) (h : Sized heap a C.size o md) (h' : Sized heap a' C.size o' md')
    (hc : md.cells = C.fill c off xs) (hp : Cells.Fit C.size l c) (hc' : md'.cells = C.fill c' off' #[]) (hp' : Cells.Fit C.size l c')
    (hr : md'.readOnly = false) (hi : k = xs.size) (hin : K + k ≤ md.length) (hin' : K' + k ≤ md'.length) (hk : 0 < k)
    (hK : K = off) (hK' : K' = off') (hn : n.toNat = C.size * k)
    (hsrc : p = ⟨C.size, K⟩) (hdst : p' = ⟨C.size, K'⟩)
    (ht : isPointerType w t = true) (ht' : isPointerType w t' = true) (ht₃ : isPointerType w t₃ = false) (hret : isPointerType w ret = true)
    (hf : C.Full) (r : Reachable w a) (r' : Reachable w a') :
    heapCFunction w heap cfg "memmove" ret [.pointer t' (.object a') p', .pointer t (.object a) p, .bits t₃ m n] =
      .ok (.pointer ret (.object a') p', heap.modify a' fun o => { o with memory := some { md' with cells := C.fill c' off' xs } }) := by
  subst hi
  have := memmove_append (cfg := cfg) (i := 0) (ys := #[]) (k := xs.size) S h h' hc hp hc' hp' hr (by omega) hin hin' hk (by omega) (by simpa using hK')
    hn hsrc hdst ht ht' ht₃ hret hf r r'
  simpa using this

/-- A foreign call on memory, with the slot that gets the result. -/
def Frame.memoryCall? (fr : Frame) : Option (String × Option Nat × Option String × JType × List Arg) := do
  let (name, slot, x, ret, as) ← match fr.body.code[fr.pc - 1]? with
    | some (.eval (.foreigncall name x ret as)) => some (name, none, x, ret, as)
    | some (.assign i (.foreigncall name x ret as)) => some (name, some i, x, ret, as)
    | _ => none
  guard (name == "memmove" || name == "jl_genericmemory_copyto" || name == "jl_string_ptr" || name == "memcmp" || name == "memchr" ||
    name == "jl_alloc_string" || name == "jl_pchar_to_string" || name == "jl_genericmemory_to_string")
  return (name, slot, x, ret, as)

end J2L.Import
