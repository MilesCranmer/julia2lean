import Julia2Lean.Import.StringCells
import Julia2Lean.Import.StringCopy

/-! # Reading a heap string and copying a byte prefix into a fresh string -/

namespace J2L.Import

variable {w : World} {heap : Heap} {a : Nat} {o : HeapObject} {md : MemoryData}
  {c : Cells} {xs : Array (BitVec 8)}

private theorem byteStores (w : World) :
    (bitsCoding 8 1).Stores w (.bits (.dt w.wk.uint8 []) 8) (fun b => .bits (.dt w.wk.uint8 []) 8 b) :=
  bitsCoding_stores (by decide) rfl rfl rfl

private theorem byteAt (w : World) (hc : md.cells = (bitsCoding 8 1).fill c 0 xs) {i : Nat} (hi : i < xs.size) :
    md.cells.bytes[i]? = some (UInt8.ofBitVec xs[i]) := by
  have h := (Coding.fill_there (byteStores w) c 0 xs hi).1 (0, UInt8.ofNat (xs[i].toNat % 256)) List.mem_cons_self
  change ((bitsCoding 8 1).fill c 0 xs).bytes[1 * (0 + i) + 0]? = some (UInt8.ofNat (xs[i].toNat % 256)) at h
  rw [Nat.zero_add, Nat.one_mul, Nat.add_zero, ← hc, Nat.mod_eq_of_lt (show xs[i].toNat < 256 from xs[i].isLt)] at h
  exact h.trans (congrArg some (UInt8.ofNat_toNat (x := UInt8.ofBitVec xs[i])))

private theorem known_of_bytes (r : Region) (base n : Nat)
    (h : ∀ i, base ≤ i → i < base + n → (r.bytes[i]?).isSome = true) : r.known base n = true := by
  induction n generalizing base r with
  | zero =>
    change (r.filled || true) = true
    exact Bool.or_true _
  | succ n ih =>
    change (r.filled || (r.bytes[base]?).isSome && ({ r with filled := false } : Region).known (base + 1) n) = true
    rw [h base (by omega) (by omega), ih { r with filled := false } (base + 1) (fun i hl hu => h i (by omega) (by omega)),
      Bool.true_and, Bool.or_true]

theorem stringBytes_fill (h : memoryObject heap a = some (o, md)) (hty : o.ty = stringType w)
    (hc : md.cells = (bitsCoding 8 1).fill c 0 xs) (hlen : md.length = xs.size) :
    stringBytes w heap {} (.obj a) = some (xs.map UInt8.ofBitVec).toList := by
  have ht : typeEgal [] o.ty (stringType w) = true := by simp [hty, stringType, typeEgal, paramsEgal]
  have hk : (memoryRegion {} a md).known 0 xs.size = true := by
    apply known_of_bytes
    intro i _ hu
    change (md.cells.bytes[i]?).isSome = true
    rw [byteAt w hc (by omega)]; rfl
  simp only [stringBytes, canonicalObject, h, ht, ite_true, hlen, hk, Option.some.injEq]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList, Array.getElem_map,
    memoryRegion, byteAt w hc hi, UInt8.ofNat_toNat]

theorem unowned_push (h : memoryObject heap a = some (o, md)) (ho : md.owner = none) (s : HeapObject) :
    memoryObject (heap.push s) a = some (o, md) := by
  unfold memoryObject at h ⊢
  cases e : heap[a]? with
  | none => simp [e] at h
  | some m =>
    have ha : a ≠ heap.size := by rintro rfl; simp at e
    rw [Array.getElem?_push, ite_eq_right ha, e]
    cases f : m.memory with
    | none => simp [e, f] at h
    | some d =>
      cases g : d.owner with
      | none => simpa only [e, f, Option.bind_some, g] using h
      | some b =>
        simp only [e, f, Option.bind_some, g, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨_, _, _, rfl⟩ := h
        exact absurd ho (by simp)

theorem modify_last (s : HeapObject) (f : HeapObject → HeapObject) :
    (heap.push s).modify heap.size f = heap.push (f s) := by
  apply Array.ext_getElem?
  intro i
  by_cases h : i = heap.size
  · subst i
    simp only [Array.getElem?_modify, Array.getElem?_push_size, ite_true, Option.map_some]
  · simp only [Array.getElem?_modify, Array.getElem?_push, ite_eq_right (Ne.symm h), ite_eq_right h]

variable {cfg : Config} {bindings : List (Nat × Nat)} {ret t : JType} {n : BitVec 64}

private theorem foreign_of_memoryToString {v : Val} {heap' : Heap} (ht : isPointerType w t = false)
    (h : memoryToString w heap cfg (.obj a) n.toNat = .ok (v, heap')) :
    cFunctionWithIdSet w heap bindings cfg "jl_genericmemory_to_string" ret [.obj a, .bits t 64 n] =
      .ok (v, heap', bindings) := by
  have hm : heapCFunction w heap cfg "jl_genericmemory_to_string" ret [.obj a, .bits t 64 n] = .ok (v, heap') := by
    change (nativeArg w (.bits t 64 n)).bind (memoryToString w heap cfg (.obj a)) = _
    simp only [nativeArg, ht, Bool.false_eq_true, ite_false, Result.bind, h]
  simp [cFunctionWithIdSet, LocalOp.unsupported, containAddresses, containsAddress, cFunction, hm, bind, Result.bind, pure]

theorem foreign_memoryToString_zero (h : memoryObject heap a = some (o, md)) (ht : isPointerType w t = false)
    (hz : n.toNat = 0) :
    cFunctionWithIdSet w heap bindings cfg "jl_genericmemory_to_string" ret [.obj a, .bits t 64 n] =
      .ok (.str [], heap, bindings) := by
  apply foreign_of_memoryToString ht
  simp [hz, memoryToString, h, bind, Result.bind, pure]

theorem foreign_memoryToString {tag : JType} (h : memoryObject heap a = some (o, md)) (ho : md.owner = none)
    (hs : md.storage = .inline 1 (.bits tag 8))
    (hc : md.cells = (bitsCoding 8 1).fill c 0 xs) (hp : Cells.Fit 1 (.bits tag 8) c)
    (ht : isPointerType w t = false) (hi : n.toNat ≤ xs.size) (hin : n.toNat ≤ md.length)
    (hk : 0 < n.toNat) (hmax : cfg.maxAllocation = 2 ^ 41) (ha : n.toNat < 2 ^ 41)
    (r : Reachable w a) (r' : Reachable w heap.size) :
    cFunctionWithIdSet w heap bindings cfg "jl_genericmemory_to_string" ret [.obj a, .bits t 64 n] =
      .ok (.obj heap.size, heap.push
        { ty := stringType w, fields := #[]
          memory := some
            { storage := .inline 1 (.bits (.dt w.wk.uint8 []) 8), zeroinit := false, length := count n.toNat
              cells := (bitsCoding 8 1).fill (writeLE {} n.toNat 1 0) 0 (xs.extract 0 n.toNat) } }, bindings) := by
  apply foreign_of_memoryToString ht
  have hknown : (memoryRegion cfg a md).known 0 n.toNat = true := by
    apply known_of_bytes
    intro i _ hu
    change (md.cells.bytes[i]?).isSome = true
    rw [byteAt w hc (by omega)]; rfl
  let d : MemoryData :=
    { storage := .inline 1 (.bits (.dt w.wk.uint8 []) 8), zeroinit := false, length := n.toNat
      cells := writeLE {} n.toNat 1 0 }
  let s : HeapObject := { ty := stringType w, fields := #[], memory := some d }
  have hm := moveBytes_string (cfg := cfg) (i := 0) (ys := #[]) (off := 0) (k := n.toNat)
    (p := ⟨1, 0⟩) (p' := ⟨1, 0⟩) (md' := d) (o' := s) (a' := heap.size)
    (unowned_push h ho s) hs hc hp (by rw [Array.getElem?_push_size]) rfl rfl rfl rfl rfl
    (fit_terminator n.toNat _) rfl rfl (by omega) (by omega) (by simp [d]) r r'
  simp only [Nat.zero_add, Array.empty_append, modify_last] at hm
  have halloc : allocString w heap cfg n.toNat = .ok (.obj heap.size, heap.push s) := by
    have hfit : (decide (n.toNat + 9 ≥ 2 ^ 64) || decide (n.toNat + 1 > cfg.maxAllocation)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [allocString, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hk), hfit, Bool.false_eq_true, ite_false]
    rfl
  simp only [memoryToString, h, pure, bind, Result.bind, Nat.not_lt.mpr hin, ite_false,
    beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hk), Bool.false_eq_true, hknown, Bool.not_true, ho, halloc, MemoryData.base,
    Option.getD_none, Pointer.object, hm, count]
  rfl

end J2L.Import
