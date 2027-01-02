import Julia2Lean.Import.VectorMemory

/-! A string literal occupies one byte per element, followed by a NUL byte. -/

namespace J2L.Import

theorem fit_terminator (n : Nat) (t : JType) : Cells.Fit 1 (.bits t 8) (writeLE {} n 1 0) :=
  fit_empty

private theorem put_byte (c : Cells) (i : Nat) (b : UInt8) :
    (bitsCoding 8 1).put c i b.toBitVec = { c with bytes := c.bytes.insert i b } := by
  change { c with bytes := c.bytes.insert (1 * i) (UInt8.ofNat (b.toNat % 256)) } = _
  rw [Nat.one_mul, Nat.mod_eq_of_lt b.toNat_lt, UInt8.ofNat_toNat]

private theorem fill_bytes (n : Nat) (bs : List UInt8) (i : Nat) (c : Cells) (h : i + bs.length ≤ n) :
    writeLE ((bs.zipIdx i).foldl (fun c (b, k) => { c with bytes := c.bytes.insert k b }) c) n 1 0 =
      (bitsCoding 8 1).fillFrom i (bs.map UInt8.toBitVec) (writeLE c n 1 0) := by
  induction bs generalizing i c with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons] at h
    rw [List.zipIdx_cons, List.foldl_cons, List.map_cons, Coding.fillFrom, ih (i + 1) _ (by omega), put_byte]
    simp only [writeLE, IdMap.insert_comm c.bytes (show i ≠ n by omega)]

theorem stringObject_bytes (w : World) (heap : Heap) (cfg : Config) (bs : List UInt8) (h : cfg.addressChoice = none) :
    stringObject w heap cfg (.str bs) = .ok (heap.size, heap.push
      { ty := stringType w, fields := #[]
        memory := some
          { storage := .inline 1 (.bits (.dt w.wk.uint8 []) 8), zeroinit := false, length := count bs.length
            cells := (bitsCoding 8 1).fill (writeLE {} bs.length 1 0) 0 (bs.toArray.map UInt8.toBitVec)
            readOnly := true } }) := by
  simp only [stringObject, h, Option.isNone_none, Bool.true_or, ite_true, pushString, Coding.fill,
    Array.toList_map, fill_bytes bs.length bs 0 {} (by simp), count]

private theorem heapCFunction_stringPtr (w : World) (heap : Heap) (cfg : Config) (ret : JType) (s : Val) :
    heapCFunction w heap cfg "jl_string_ptr" ret [s] =
      (stringObject w heap cfg s).bind fun (a, h) =>
        (pointerResult w cfg ret (.object a)).bind fun v => .ok (v, h) := rfl

theorem foreign_stringPtr {w : World} {heap : Heap} {cfg : Config} {bindings : List (Nat × Nat)}
    {ret : JType} {bs : List UInt8} (h : cfg.addressChoice = none) (hp : isPointerType w ret = true) :
    cFunctionWithIdSet w heap bindings cfg "jl_string_ptr" ret [.str bs] =
      .ok (.pointer ret (.object heap.size) ⟨1, 0⟩, heap.push
        { ty := stringType w, fields := #[]
          memory := some
            { storage := .inline 1 (.bits (.dt w.wk.uint8 []) 8), zeroinit := false, length := count bs.length
              cells := (bitsCoding 8 1).fill (writeLE {} bs.length 1 0) 0 (bs.toArray.map UInt8.toBitVec)
              readOnly := true } }, bindings) := by
  simp [cFunctionWithIdSet, LocalOp.unsupported, containAddresses, containsAddress, cFunction,
    heapCFunction_stringPtr, stringObject_bytes w heap cfg bs h, pointerResult, hp, Pointer.object, Pointer.val,
    bind, Result.bind, pure]

end J2L.Import
