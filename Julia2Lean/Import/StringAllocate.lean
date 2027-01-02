import Julia2Lean.Import.StringOutput

/-! # Allocating strings and copying bytes from a pointer -/

namespace J2L.Import

variable {w : World} {heap : Heap} {cfg : Config} {bindings : List (Nat × Nat)}
  {ret t : JType} {n : BitVec 64} {len : Nat}

private theorem allocString_ok (hk : 0 < len) (hmax : cfg.maxAllocation = 2 ^ 41) (ha : len < 2 ^ 41) :
    allocString w heap cfg len = .ok (.obj heap.size, (pushString w heap len {} false).2) := by
  have hfit : (decide (len + 9 ≥ 2 ^ 64) || decide (len + 1 > cfg.maxAllocation)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [allocString, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hk), hfit, Bool.false_eq_true, ite_false]
  rfl

private theorem allocString_oom (hmax : cfg.maxAllocation = 2 ^ 41) (ha : 2 ^ 41 ≤ len)
    (hassume : cfg.assumeMemory = true) : allocString w heap cfg len = .gap outOfMemoryGap := by
  have hfit : cfg.maxAllocation < len + 1 := by omega
  simp [allocString, show len ≠ 0 by omega, hfit, outOfMemory, hassume]

private theorem foreign_allocString_eq (ht : isPointerType w t = false) (hn : n.toNat = len) :
    cFunctionWithIdSet w heap bindings cfg "jl_alloc_string" ret [.bits t 64 n] =
      (allocString w heap cfg len).bind fun (v, h) => .ok (v, h, bindings) := by
  have h : heapCFunction w heap cfg "jl_alloc_string" ret [.bits t 64 n] = allocString w heap cfg len := by
    change (nativeArg w (.bits t 64 n)).bind (allocString w heap cfg) = _
    simp only [nativeArg, ht, Bool.false_eq_true, ite_false, Result.bind, hn]
  simp [cFunctionWithIdSet, LocalOp.unsupported, containAddresses, containsAddress, cFunction, h, bind, pure]

theorem foreign_allocString_zero (ht : isPointerType w t = false) (hn : n.toNat = len) (hz : len = 0) :
    cFunctionWithIdSet w heap bindings cfg "jl_alloc_string" ret [.bits t 64 n] =
      .ok (.str [], heap, bindings) := by
  rw [foreign_allocString_eq ht hn, hz]; rfl

theorem foreign_allocString (ht : isPointerType w t = false) (hn : n.toNat = len)
    (hk : 0 < len) (hmax : cfg.maxAllocation = 2 ^ 41) (ha : len < 2 ^ 41) :
    cFunctionWithIdSet w heap bindings cfg "jl_alloc_string" ret [.bits t 64 n] =
      .ok (.obj heap.size, heap.push
        { ty := stringType w, fields := #[]
          memory := some
            { storage := .inline 1 (.bits (.dt w.wk.uint8 []) 8), zeroinit := false, length := count len
              cells := (bitsCoding 8 1).fill (writeLE {} len 1 0) 0 #[] } }, bindings) := by
  rw [foreign_allocString_eq ht hn, allocString_ok hk hmax ha]; rfl

theorem foreign_allocString_oom (ht : isPointerType w t = false) (hn : n.toNat = len)
    (hmax : cfg.maxAllocation = 2 ^ 41) (ha : 2 ^ 41 ≤ len) (hassume : cfg.assumeMemory = true) :
    cFunctionWithIdSet w heap bindings cfg "jl_alloc_string" ret [.bits t 64 n] = .gap outOfMemoryGap := by
  rw [foreign_allocString_eq ht hn, allocString_oom hmax ha hassume]; rfl

variable {a : Nat} {tp : JType} {p : Offset}

private theorem foreign_pcharToString_eq (hptr : isPointerType w tp = true) (ht : isPointerType w t = false)
    (hn : n.toNat = len) :
    cFunctionWithIdSet w heap bindings cfg "jl_pchar_to_string" ret [.pointer tp (.object a) p, .bits t 64 n] =
      (copyString w heap cfg (.addr (.object a) p) len).bind fun (v, h) => .ok (v, h, bindings) := by
  have haddr : containAddresses [.pointer tp (.object a) p, .bits t 64 n] = false := by
    unfold isPointerType at hptr
    split at hptr <;> first | rfl | contradiction
  have h : heapCFunction w heap cfg "jl_pchar_to_string" ret [.pointer tp (.object a) p, .bits t 64 n] =
      copyString w heap cfg (.addr (.object a) p) len := by
    change ((pointerArg w cfg (.pointer tp (.object a) p)).bind fun q =>
      (nativeArg w (.bits t 64 n)).bind (copyString w heap cfg q)) = _
    simp only [pointerArg, hptr, ite_true, nativeArg, ht, Bool.false_eq_true, ite_false, Result.bind, hn]
  simp [cFunctionWithIdSet, LocalOp.unsupported, haddr, cFunction, h, bind, pure]

theorem foreign_pcharToString_zero (hptr : isPointerType w tp = true) (ht : isPointerType w t = false)
    (hn : n.toNat = len) (hz : len = 0) :
    cFunctionWithIdSet w heap bindings cfg "jl_pchar_to_string" ret [.pointer tp (.object a) p, .bits t 64 n] =
      .ok (.str [], heap, bindings) := by
  rw [foreign_pcharToString_eq hptr ht hn, hz]; rfl

theorem foreign_pcharToString_oom (hptr : isPointerType w tp = true) (ht : isPointerType w t = false)
    (hn : n.toNat = len) (hmax : cfg.maxAllocation = 2 ^ 41) (ha : 2 ^ 41 ≤ len) (hassume : cfg.assumeMemory = true) :
    cFunctionWithIdSet w heap bindings cfg "jl_pchar_to_string" ret [.pointer tp (.object a) p, .bits t 64 n] =
      .gap outOfMemoryGap := by
  rw [foreign_pcharToString_eq hptr ht hn, copyString, allocString_oom hmax ha hassume]; rfl

theorem foreign_pcharToString {o : HeapObject} {md : MemoryData} {c : Cells} {xs : Array (BitVec 8)} {off i : Nat} {tag : JType}
    (hptr : isPointerType w tp = true) (ht : isPointerType w t = false) (hn : n.toNat = len)
    (hk : 0 < len) (hmax : cfg.maxAllocation = 2 ^ 41) (ha : len < 2 ^ 41)
    (h : memoryObject heap a = some (o, md)) (ho : md.owner = none)
    (hs : md.storage = .inline 1 (.bits tag 8)) (hc : md.cells = (bitsCoding 8 1).fill c off xs)
    (hp : Cells.Fit 1 (.bits tag 8) c) (hsrc : p.bytes = off + i)
    (hi : i + len ≤ xs.size) (hin : off + i + len ≤ md.length) (r : Reachable w a) (r' : Reachable w heap.size) :
    cFunctionWithIdSet w heap bindings cfg "jl_pchar_to_string" ret [.pointer tp (.object a) p, .bits t 64 n] =
      .ok (.obj heap.size, heap.push
        { ty := stringType w, fields := #[]
          memory := some
            { storage := .inline 1 (.bits (.dt w.wk.uint8 []) 8), zeroinit := false, length := count len
              cells := (bitsCoding 8 1).fill (writeLE {} len 1 0) 0 (xs.extract i (i + len)) } }, bindings) := by
  let d : MemoryData :=
    { storage := .inline 1 (.bits (.dt w.wk.uint8 []) 8), zeroinit := false, length := len
      cells := writeLE {} len 1 0 }
  let s : HeapObject := { ty := stringType w, fields := #[], memory := some d }
  have hm := moveBytes_string (cfg := cfg) (ys := #[]) (p := p) (p' := ⟨1, 0⟩) (md' := d) (o' := s) (a' := heap.size)
    (unowned_push h ho s) hs hc hp (by rw [Array.getElem?_push_size]) rfl rfl rfl rfl rfl
    (fit_terminator len _) hsrc rfl hi hin (by simp [d]) r r'
  simp only [Array.empty_append, modify_last] at hm
  have halloc : allocString w heap cfg len = .ok (.obj heap.size, heap.push s) := allocString_ok hk hmax ha
  rw [foreign_pcharToString_eq hptr ht hn]
  simp only [copyString, halloc, bind, Result.bind, pure, Pointer.object, hm]
  rfl

theorem foreign_stringPtr_obj {o : HeapObject} (h : heap[a]? = some o) (hty : o.ty = stringType w)
    (hp : isPointerType w ret = true) :
    cFunctionWithIdSet w heap bindings cfg "jl_string_ptr" ret [.obj a] =
      .ok (.pointer ret (.object a) ⟨1, 0⟩, heap, bindings) := by
  have ht : typeEgal [] o.ty (stringType w) = true := by simp [hty, stringType, typeEgal, paramsEgal]
  have hm : heapCFunction w heap cfg "jl_string_ptr" ret [.obj a] = .ok (.pointer ret (.object a) ⟨1, 0⟩, heap) := by
    change ((stringObject w heap cfg (.obj a)).bind fun (b, h) =>
      (pointerResult w cfg ret (.object b)).bind fun v => .ok (v, h)) = _
    simp only [stringObject, h, ht, ite_true, Result.bind, pointerResult, hp, Pointer.object, Pointer.val]
  simp [cFunctionWithIdSet, LocalOp.unsupported, containAddresses, containsAddress, cFunction, hm, bind, Result.bind, pure]

end J2L.Import
