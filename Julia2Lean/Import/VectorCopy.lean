import Julia2Lean.Import.VectorSteps

/-! # Copying elements between vectors, and comparing references -/

namespace J2L.Import

variable {w : World} {heap : Heap} {cfg : Config} {E : Type} {C : Coding E} {l : Layout} {val : E → Val}

/-- The object at `a` is where every access finds it: below the addresses of Julia's layouts, and not the flag of the
pending finalizers. -/
structure Reachable (w : World) (a : Nat) : Prop where
  low : memoryAddress a < layoutBase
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

private theorem memoryAddress_inj {a b : Nat} (h : memoryAddress a = memoryAddress b) : a = b := by
  simp only [memoryAddress, memoryWindow] at h; omega

/-- A sized memory holds its own data. -/
private theorem Sized.raw {a size : Nat} {o : HeapObject} {md : MemoryData} (h : Sized heap a size o md) :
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
          all_goals first | exact memoryAddress_inj hl.1 | exact memoryAddress_inj hl
        subst hb
        simp only [e, Option.bind_some, e₁, Option.some.injEq] at hd
        subst hd
        obtain ⟨_, _, _, _, _, _, _⟩ := m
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

private theorem location_element {a x : Nat} (h : memoryAddress a < layoutBase) (hx : x + pointerSlack < memoryWindow) :
    location (memoryAddress a + x) = some (.object a, (x : Int)) := by
  have e1 : memoryWindow = 2199023255552 := rfl
  have e2 : layoutBase = 4611686018427387904 := rfl
  have e3 : pointerSlack = 8192 := rfl
  have e4 : memoryAddress a = (a + 1) * 2199023255552 := rfl
  rw [e1, e3] at hx
  rw [e2] at h
  generalize hm : memoryAddress a = m at *
  have h1 : isOpaque (m + x) = false := by
    rw [isOpaque, Bool.and_eq_false_iff]
    right
    rw [decide_eq_false_iff_not, show opaqueBase + 2 ^ 16 = 1487574597632 from rfl]
    omega
  have h2 : ¬ ((decide (m + x + pointerSlack < memoryWindow) || decide (2 ^ 63 ≤ m + x)) = true) := by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, e1, e3]; omega
  have h3 : ¬ layoutBase ≤ m + x := by rw [e2]; omega
  have h4 : (m + x + pointerSlack) / memoryWindow - 1 = a := by rw [e1, e3]; omega
  have h5 : Int.ofNat (m + x) - Int.ofNat m = (x : Int) := by simp only [Int.ofNat_eq_natCast]; omega
  have hp : pointee (m + x) = .object a x := by
    rw [pointee, h1, ite_eq_right Bool.false_ne_true, ite_eq_right h2, ite_eq_right h3]
    simp only [h4, hm, h5]
  rw [location, hp]

private theorem offsetDifference_self {a : Nat} {x : Int} (hin : inAllocation w heap (.object a, x) = true)
    (hr : ((heap[a]?).bind (·.memory)).any (·.readOnly) = false) :
    offsetDifference w heap (.object a, x) (.object a, x) = .ok 0 := by
  simp [offsetDifference, hin, hr, pure]

private theorem addressEqual_self {a p : Nat} {x : Int} (hl : location p = some (.object a, x))
    (hin : inAllocation w heap (.object a, x) = true) (hr : ((heap[a]?).bind (·.memory)).any (·.readOnly) = false) :
    addressEqual w heap cfg p p = .ok true := by
  simp [addressEqual, hl, offsetDifference_self hin hr, bind, Result.bind, pure]

private theorem identical_bits {t : JType} {p : BitVec 64} (ht : typeEgal [] t t true = true)
    (hp : addressEqual w heap cfg p.toNat p.toNat = .ok true) :
    identical w heap cfg (.bits t 64 p) (.bits t 64 p) = .ok true := by
  have e : identical w heap cfg (.bits t 64 p) (.bits t 64 p) =
      if 64 != 64 || !typeEgal [] t t true then .ok false
      else if cfg.addressChoice.isNone && isPointerType w t then addressEqual w heap cfg p.toNat p.toNat
      else .ok (p.toNat == p.toNat) := rfl
  rw [e, bne_self_eq_false, ht, hp, beq_self_eq_true, ite_self]
  rfl

private theorem identical_obj {a : Nat} : identical w heap cfg (.obj a) (.obj a) = .ok true := by
  simp only [identical, canonicalVal]
  split <;> simp [egal]

private theorem identical_of_location {tag t : JType} {a : Nat} {p : BitVec 64} {x : Int}
    (hs : sameType w tag tag (ofValues := true) = .ok true) (ht : typeEgal [] t t true = true)
    (hl : location p.toNat = some (.object a, x))
    (hin : inAllocation w heap (.object a, x) = true) (hr : ((heap[a]?).bind (·.memory)).any (·.readOnly) = false) :
    identical w heap cfg (.struct_ tag [.bits t 64 p, .obj a]) (.struct_ tag [.bits t 64 p, .obj a]) = .ok true := by
  have hb := identical_bits ht (addressEqual_self (cfg := cfg) hl hin hr)
  unfold identical
  simp only [hs, identicalFields, hb, identical_obj, bind, Result.bind, ite_true]

/-- A reference to an element is identical to itself: its pointer lies inside the memory. -/
theorem identical_ref {a size j : Nat} {o : HeapObject} {md : MemoryData} {tag t : JType} (h : Sized heap a size o md)
    (hj : j ≤ md.length) (hr : md.readOnly = false) (hs : sameType w tag tag (ofValues := true) = .ok true)
    (ht : typeEgal [] t t true = true) (hlow : memoryAddress a < layoutBase)
    (hroom : size * md.length + pointerSlack < memoryWindow) :
    identical w heap cfg (.struct_ tag [.bits t 64 (elementAt a size j), .obj a]) (.struct_ tag [.bits t 64 (elementAt a size j), .obj a]) =
      .ok true := by
  have hm := Nat.mul_le_mul_left size hj
  have hx := h.le_extent
  obtain ⟨h1, h2, -⟩ := h.raw
  have he := elementAt_toNat h.fits h.inRange hj
  generalize elementAt a size j = p at *
  generalize size * j = x at *
  have hl := location_element (x := x) hlow (Nat.lt_of_le_of_lt (Nat.add_le_add_right hm _) hroom)
  clear hlow hroom
  generalize memoryAddress a = m at *
  have hin : inAllocation w heap (.object a, (x : Int)) = true := by
    simp only [inAllocation, h1]
    split
    · rfl
    · rw [ite_eq_right (by omega)]
      obtain ⟨ty, fields, memory, unexported⟩ := o
      cases h2
      simp only [Int.toNat_natCast, decide_eq_true_eq]
      omega
  exact identical_of_location hs ht (he ▸ hl) hin (by simp [h1, h2, hr])

private theorem Sized.place {a size j k : Nat} {o : HeapObject} {md : MemoryData} (h : Sized heap a size o md)
    (r : Reachable w a) (hk : 0 < k) (hj : j + k ≤ md.length) :
    place w heap (elementAt a size j).toNat (size * k) = .ok (.memory a md (size * j)) := by
  have hn := Nat.mul_pos h.positive hk
  have hm := Nat.mul_le_mul_left size hj
  rw [Nat.mul_add] at hm
  have hx := h.le_extent
  have hf := h.fits
  have hl := r.low
  have h1 : ¬ memoryAddress a + size * j ≥ layoutBase := by
    simp only [memoryAddress, memoryWindow, layoutBase] at *; omega
  have h2 : memoryOfAddress (memoryAddress a + size * j) = some (a, size * j) := by
    have e1 : memoryWindow ≤ memoryAddress a + size * j ∧ memoryAddress a + size * j < layoutBase := by
      simp only [memoryAddress, memoryWindow, layoutBase] at *; omega
    have e2 : (memoryAddress a + size * j) / memoryWindow - 1 = a := by
      simp only [memoryAddress, memoryWindow] at *; omega
    have e3 : (memoryAddress a + size * j) % memoryWindow = size * j := by
      simp only [memoryAddress, memoryWindow] at *; omega
    simp only [memoryOfAddress, Bool.and_eq_true, decide_eq_true_eq, e1, and_self, ite_true, e2, e3]
  have h3 : ∀ nul, size * j + size * k ≤ md.extent + nul := by omega
  rw [elementAt_toNat h.fits h.inRange (by omega)]
  simp only [J2L.place, h1, ite_false, h2, h.object, r.noFlag, Bool.not_false, Bool.true_and, Bool.false_eq_true, h3, ite_true]
  rfl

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

private theorem Sized.setMemory {a size : Nat} {o : HeapObject} {md : MemoryData} (h : Sized heap a size o md) (hr : md.readOnly = false)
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

/-- `moveBytes` of plain bytes that are all there. -/
private theorem moveBytes_plain {d s n i j a a' : Nat} {md md' : MemoryData} {m : IdMap UInt8} {heap' : Heap} (hn : (n == 0) = false)
    (hs : place w heap s n = .ok (.memory a md i)) (hd : place w heap d n = .ok (.memory a' md' j))
    (hp : md.cells.refs = .empty ∧ md.cells.addresses = .empty) (hp' : md'.cells.refs = .empty ∧ md'.cells.addresses = .empty)
    (hany : ((List.range n).map fun k => sourceByte (memoryRegion cfg a md) (i + k)).any Option.isNone = false)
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
  have hgap : ((memoryRegion cfg a' md').filled &&
      ((List.range n).map fun k => sourceByte (memoryRegion cfg a md) (i + k)).any Option.isNone) = false := by
    rw [hany, Bool.and_false]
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
    moveBytes w heap cfg (elementAt a' C.size (off' + ys.size)).toNat (elementAt a C.size (off + i)).toNat (C.size * k) =
      .ok (heap.modify a' fun o => { o with memory := some { md' with cells := C.fill c' off' (ys ++ xs.extract i (i + k)) } }) := by
  have hn : (C.size * k == 0) = false := by
    have := Nat.mul_pos S.positive hk
    simp only [beq_eq_false_iff_ne]; omega
  have noRefs := hf.noRefs S (xs[i]'(by omega))
  have hx : ∀ x, C.refs x = [] := fun x => List.map_eq_nil_iff.mp ((S.refs_at x).trans noRefs)
  have plain {c : Cells} (h : Cells.Fit C.size l c) : c.refs = .empty ∧ c.addresses = .empty := ⟨h.2.1 noRefs, h.1⟩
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
  refine moveBytes_plain hn (h.place r hk hin) (h'.place r' hk hin') (plain (hc ▸ Coding.fit_fill S hp off xs)) (plain (hc' ▸ Coding.fit_fill S hp' off' ys))
    hany rfl ?_
  rw [hfin]
  exact h'.setMemory hr _

private theorem heapCFunction_memmove (ret : JType) (d s n : Val) :
    heapCFunction w heap cfg "memmove" ret [d, s, n] =
      (pointerArg w cfg d).bind fun d => (pointerResult w cfg ret d).bind fun v => (pointerArg w cfg s).bind fun s =>
        (nativeArg w n).bind fun n => (moveBytes w heap cfg d s n).bind fun h => .ok (v, h) := rfl

/-- The same as a call of the C function, whose third argument is the number of bytes. -/
theorem memmove_append {a a' i k off off' K K' : Nat} {o o' : HeapObject} {md md' : MemoryData} {c c' : Cells} {xs ys : Array E}
    {t t' t₃ ret : JType} {p p' : BitVec 64} {m : Nat} {n : BitVec m}
    (S : C.Stores w l val) (h : Sized heap a C.size o md) (h' : Sized heap a' C.size o' md')
    (hc : md.cells = C.fill c off xs) (hp : Cells.Fit C.size l c) (hc' : md'.cells = C.fill c' off' ys) (hp' : Cells.Fit C.size l c')
    (hr : md'.readOnly = false) (hi : i + k ≤ xs.size) (hin : K + k ≤ md.length) (hin' : K' + k ≤ md'.length) (hk : 0 < k)
    (hK : K = off + i) (hK' : K' = off' + ys.size) (hn : n.toNat = C.size * k)
    (hsrc : p = elementAt a C.size K) (hdst : p' = elementAt a' C.size K')
    (ht : isPointerType w t = true) (ht' : isPointerType w t' = true) (ht₃ : isPointerType w t₃ = false) (hret : isPointerType w ret = true)
    (hf : C.Full) (r : Reachable w a) (r' : Reachable w a') :
    heapCFunction w heap cfg "memmove" ret [.bits t' 64 p', .bits t 64 p, .bits t₃ m n] =
      .ok (.bits ret 64 p', heap.modify a' fun o => { o with memory := some { md' with cells := C.fill c' off' (ys ++ xs.extract i (i + k)) } }) := by
  subst hsrc hdst hK hK'
  have hm := moveBytes_append (cfg := cfg) S h h' hc hp hc' hp' hr hi hin hin' hk hf r r'
  rw [← hn] at hm
  simp only [heapCFunction_memmove, pointerArg, ht, ht', nativeArg, ht₃, pointerResult, hret, ite_true, Bool.false_eq_true, ite_false, Result.bind,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, hm]

theorem foreign_memmove {bindings : List (Nat × Nat)} {ret : JType} {args : List Val} {v : Val} {heap' : Heap}
    (h : heapCFunction w heap cfg "memmove" ret args = .ok (v, heap')) (h₀ : containAddresses args = false) :
    cFunctionWithIdSet w heap bindings cfg "memmove" ret args = .ok (v, heap', bindings) := by
  have hc : cFunction w heap bindings cfg "memmove" ret args = .ok (v, heap', bindings) := by
    simp [cFunction, h, bind, Result.bind, pure]
  simp [cFunctionWithIdSet, h₀, hc]

private theorem evalArg_slot (fr : Frame) (slot : Option Nat) : evalArg w { fr with resultSlot := slot } = evalArg w fr := by
  funext a
  cases a <;> rfl

section
variable {fr : Frame} {rest : List Frame} {exceptions : List Val} {scope : Val} {muladds : Nat} {nextTVar : Nat}
  {bindings b : List (Nat × Nat)} {name : String} {x : Option String} {ret : JType} {as : List Arg} {args : List Val} {v : Val} {heap' : Heap}

/-- A statement that calls a C function and drops the result. -/
theorem step_foreigncall (hpc : (fr.pc == 0) = false) (hs : fr.body.code[fr.pc - 1]? = some (.eval (.foreigncall name x ret as)))
    (ha : as.mapM (evalArg w fr) = .ok args)
    (hf : cFunctionWithIdSet w heap bindings cfg name (foreignReturnType w fr ret) args = .ok (v, heap', b)) :
    run 1 ⟨w, cfg, heap, fr :: rest, exceptions, scope, .running, muladds, nextTVar, bindings⟩ =
      ⟨w, cfg, heap', { fr with resultSlot := none } :: rest, exceptions, scope, .returning v, muladds, nextTVar, b⟩ := by
  have ht : foreignReturnType w { fr with resultSlot := none } ret = foreignReturnType w fr ret := rfl
  simp only [run, step, hpc, Bool.false_eq_true, ite_false, hs, stepStatement, evalRhs, evalArg_slot, ha, ht, hf, bind, Result.bind,
    pure, State.complete, completeAction]

/-- A statement that assigns the result of a C function to slot `i`. -/
theorem step_foreigncall_assign {i : Nat} (hpc : (fr.pc == 0) = false)
    (hs : fr.body.code[fr.pc - 1]? = some (.assign i (.foreigncall name x ret as)))
    (ha : as.mapM (evalArg w fr) = .ok args)
    (hf : cFunctionWithIdSet w heap bindings cfg name (foreignReturnType w fr ret) args = .ok (v, heap', b)) :
    run 1 ⟨w, cfg, heap, fr :: rest, exceptions, scope, .running, muladds, nextTVar, bindings⟩ =
      ⟨w, cfg, heap', { fr with resultSlot := some i } :: rest, exceptions, scope, .returning v, muladds, nextTVar, b⟩ := by
  have ht : foreignReturnType w { fr with resultSlot := some i } ret = foreignReturnType w fr ret := rfl
  simp only [run, step, hpc, Bool.false_eq_true, ite_false, hs, stepStatement, evalRhs, evalArg_slot, ha, ht, hf, bind, Result.bind,
    pure, State.complete, completeAction]

end

theorem builtin_identical {bindings : List (Nat × Nat)} {a b : Val} {r : Bool} (h : identical w heap cfg a b = .ok r) :
    builtin w heap cfg .«===» [a, b] none bindings = .ok (.value (boolVal w r) heap) := by
  have : builtin w heap cfg .«===» [a, b] none bindings = ((identical w heap cfg a b).bind fun r => .ok (boolVal w r)).bind fun v => .ok (.value v heap) := by
    unfold builtin; rfl
  rw [this, h]; rfl

/-- `memmove_append` for all elements of `xs` and a memory without elements. -/
theorem memmove_all {a a' k off off' K K' : Nat} {o o' : HeapObject} {md md' : MemoryData} {c c' : Cells} {xs : Array E}
    {t t' t₃ ret : JType} {p p' : BitVec 64} {m : Nat} {n : BitVec m}
    (S : C.Stores w l val) (h : Sized heap a C.size o md) (h' : Sized heap a' C.size o' md')
    (hc : md.cells = C.fill c off xs) (hp : Cells.Fit C.size l c) (hc' : md'.cells = C.fill c' off' #[]) (hp' : Cells.Fit C.size l c')
    (hr : md'.readOnly = false) (hi : k = xs.size) (hin : K + k ≤ md.length) (hin' : K' + k ≤ md'.length) (hk : 0 < k)
    (hK : K = off) (hK' : K' = off') (hn : n.toNat = C.size * k)
    (hsrc : p = elementAt a C.size K) (hdst : p' = elementAt a' C.size K')
    (ht : isPointerType w t = true) (ht' : isPointerType w t' = true) (ht₃ : isPointerType w t₃ = false) (hret : isPointerType w ret = true)
    (hf : C.Full) (r : Reachable w a) (r' : Reachable w a') :
    heapCFunction w heap cfg "memmove" ret [.bits t' 64 p', .bits t 64 p, .bits t₃ m n] =
      .ok (.bits ret 64 p', heap.modify a' fun o => { o with memory := some { md' with cells := C.fill c' off' xs } }) := by
  subst hi
  have := memmove_append (cfg := cfg) (i := 0) (ys := #[]) (k := xs.size) S h h' hc hp hc' hp' hr (by omega) hin hin' hk (by omega) (by simpa using hK')
    hn hsrc hdst ht ht' ht₃ hret hf r r'
  simpa using this

theorem bitsCoding64_full : (bitsCoding 64 8).Full := fun _ => rfl
theorem bitsCoding32_full : (bitsCoding 32 4).Full := fun _ => rfl
theorem bitsCoding16_full : (bitsCoding 16 2).Full := fun _ => rfl
theorem bitsCoding8_full : (bitsCoding 8 1).Full := fun _ => rfl
theorem boolCoding_full : boolCoding.Full := fun _ => rfl

/-- If the frame is at a call of `memmove`: the slot that gets the result, and the call. -/
def Frame.memmove? (fr : Frame) : Option (Option Nat × Option String × JType × List Arg) :=
  match fr.body.code[fr.pc - 1]? with
  | some (.eval (.foreigncall "memmove" x ret as)) => some (none, x, ret, as)
  | some (.assign i (.foreigncall "memmove" x ret as)) => some (some i, x, ret, as)
  | _ => none

end J2L.Import
