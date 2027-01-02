import Julia2Lean.Import.VectorCopy

/-! # Copying initialized bytes into an unowned string

Only the two pointer offsets need to fit in a machine word. A string argument
can be larger than the limit on a new allocation. -/

namespace J2L.Import

variable {w : World} {heap : Heap} {cfg : Config}

private def writeSlice (c : Cells) (d : Nat) (bs : List (Option UInt8)) : Cells :=
  { c with bytes := (bs.zipIdx d).foldl (fun m (b, k) => m.set k b) c.bytes }

private theorem writeSlice_push (c : Cells) (d : Nat) (bs : List (Option UInt8)) (x : BitVec 8) :
    writeSlice c d (bs ++ [some (UInt8.ofNat (x.toNat % 256))]) =
      (bitsCoding 8 1).put (writeSlice c d bs) (d + bs.length) x := by
  simp only [writeSlice, List.zipIdx_append, List.foldl_append, Coding.put,
    show (bitsCoding 8 1).size = 1 from rfl, Nat.one_mul]
  rfl

private theorem writeSlice_fill (g : Nat → Option UInt8) (c : Cells) (xs ys : Array (BitVec 8)) (i k : Nat)
    (hi : i + k ≤ xs.size)
    (h : ∀ j (_ : j < k), g j = some (UInt8.ofNat ((xs[i + j]'(by omega)).toNat % 256))) :
    writeSlice ((bitsCoding 8 1).fill c 0 ys) ys.size ((List.range k).map g) =
      (bitsCoding 8 1).fill c 0 (ys ++ xs.extract i (i + k)) := by
  induction k with
  | zero =>
    rw [show xs.extract i (i + 0) = #[] from Array.eq_empty_of_size_eq_zero (by rw [Array.size_extract]; omega),
      Array.append_empty]
    rfl
  | succ k ih =>
    have hs : ys.size + k = 0 + (ys ++ xs.extract i (i + k)).size := by
      simp only [Array.size_append, Array.size_extract]; omega
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, h k (by omega), writeSlice_push,
      List.length_map, List.length_range, ih (by omega) (fun j hj => h j (by omega)), hs,
      Coding.put_fill_push, ← Nat.add_assoc i k 1, Array.extract_succ_right (by omega) (by omega), Array.append_push]

private def readSliceByte (r : Region) (k : Nat) : Option UInt8 :=
  match r.bytes[k]? with
  | some b => some b
  | none => if r.filled then some (UInt8.ofNat (r.byte k)) else none

private theorem place_bytes {a i k : Nat} {o : HeapObject} {md : MemoryData} {t : JType} {p : Offset}
    (h : memoryObject heap a = some (o, md)) (hs : md.storage = .inline 1 (.bits t 8))
    (hp : p.bytes = i) (hin : i + k ≤ md.length) (r : Reachable w a) :
    place w heap (.addr (.object a) p) k = .ok (.memory a md i) := by
  have bound : ∀ nul, i + k ≤ md.extent + nul := by
    intro nul
    simp only [MemoryData.extent, hs, ElementStorage.elsize, Nat.mul_one, Nat.add_zero]
    omega
  simp [place, h, hp, r.noFlag, bound, pure]

variable {a a' i k off : Nat} {o o' : HeapObject} {md md' : MemoryData} {c c' : Cells}
  {xs ys : Array (BitVec 8)} {p p' : Offset} {tag : JType}

/-- Copying zero bytes leaves the heap unchanged, even when the source is empty. -/
theorem moveBytes_string (h : memoryObject heap a = some (o, md)) (hs : md.storage = .inline 1 (.bits tag 8))
    (hc : md.cells = (bitsCoding 8 1).fill c off xs) (hp : Cells.Fit 1 (.bits tag 8) c)
    (hd : heap[a']? = some o') (hm : o'.memory = some md') (ho' : md'.owner = none) (hr : md'.readOnly = false)
    (hs' : md'.storage = .inline 1 (.bits (.dt w.wk.uint8 []) 8))
    (hc' : md'.cells = (bitsCoding 8 1).fill c' 0 ys) (hp' : Cells.Fit 1 (.bits (.dt w.wk.uint8 []) 8) c')
    (hsrc : p.bytes = off + i) (hdst : p'.bytes = ys.size) (hi : i + k ≤ xs.size)
    (hin : off + i + k ≤ md.length) (hin' : ys.size + k ≤ md'.length) (r : Reachable w a) (r' : Reachable w a') :
    moveBytes w heap cfg (.addr (.object a') p') (.addr (.object a) p) k =
      .ok (heap.modify a' fun o =>
        { o with memory := some { md' with cells := (bitsCoding 8 1).fill c' 0 (ys ++ xs.extract i (i + k)) } }) := by
  by_cases hk : k = 0
  · subst k
    rw [show xs.extract i (i + 0) = #[] from Array.eq_empty_of_size_eq_zero (by rw [Array.size_extract]; omega),
      Array.append_empty, ← hc']
    change Result.ok heap = Result.ok _
    congr 1
    apply Array.ext_getElem?
    intro j
    rw [Array.getElem?_modify]
    split
    · rename_i eq
      subst j
      rw [hd, Option.map_some, ← hm] <;> rfl
    · rfl
  have src := place_bytes h hs hsrc hin r
  have dst := place_bytes (heap := heap) (o := o') (by rw [memoryObject, hd]; simp [hm, ho']) hs' hdst hin' r'
  have S := bitsCoding_stores (w := w) (t := .dt w.wk.uint8 []) (n := 8) (k := 1) (by decide) rfl rfl rfl
  have fit : Cells.Fit 1 (.bits tag 8) md.cells := hc ▸ Coding.fit_fill S hp off xs
  have fit' : Cells.Fit 1 (.bits (.dt w.wk.uint8 []) 8) md'.cells := hc' ▸ Coding.fit_fill S hp' 0 ys
  let g := fun j => readSliceByte (memoryRegion cfg a md) (off + i + j)
  have hb (j : Nat) (hj : j < k) : g j = some (UInt8.ofNat ((xs[i + j]'(by omega)).toNat % 256)) := by
    have hv := (Coding.fill_there S c off xs (i := i + j) (by omega)).1 _ List.mem_cons_self
    change ((bitsCoding 8 1).fill c off xs).bytes[1 * (off + (i + j)) + 0]? =
      some (UInt8.ofNat ((xs[i + j]'(by omega)).toNat % 256)) at hv
    rw [Nat.one_mul, Nat.add_zero, ← Nat.add_assoc, ← hc] at hv
    simp only [g, readSliceByte, memoryRegion, hv]
  have hany : ((List.range k).map g).any Option.isNone = false := by
    rw [List.any_eq_false]
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    simp [hb j (List.mem_range.mp hj)]
  have hw : (wordsOf (off + i) k).filter (fun j =>
      ((memoryRegion cfg a md).ref j).isSome || ((memoryRegion cfg a md).address j).isSome) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j _
    simp only [memoryRegion, (fit.2.1 rfl).1, (fit.2.1 rfl).2]
    exact Bool.false_ne_true
  have hrel : md'.cells.release ys.size k = .ok md'.cells := by
    rw [Cells.release, (fit'.2.1 rfl).1, (fit'.2.1 rfl).2]
  have hz : (md'.cells.refs.size + md'.cells.addresses.size != 0) = false := by
    rw [(fit'.2.1 rfl).1, (fit'.2.1 rfl).2]; rfl
  have hgap : ((memoryRegion cfg a' md').filled && ((List.range k).map g).any Option.isNone) = false := by
    rw [hany, Bool.and_false]
  have hwritten := writeSlice_fill g c' xs ys i k hi hb
  rw [← hc'] at hwritten
  simp only [moveBytes, beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ite_false, bind, Result.bind, pure, src, dst,
    Place.region, hw, List.any_nil, List.map_nil, List.isEmpty_nil, Bool.not_true, Bool.false_and, updatePlace,
    hrel, List.foldl_nil, hz, Bool.and_false]
  refine (ite_eq_right fun e => Bool.false_ne_true (hgap.symm.trans e)).trans ?_
  change setMemory heap a' { md' with cells := writeSlice md'.cells ys.size ((List.range k).map g) } = _
  simp only [hwritten, setMemory, hr, ho', Bool.false_eq_true, ite_false]

variable {t t' t₃ ret : JType} {m : Nat} {n : BitVec m}

private theorem heap_memmove (ret : JType) (d s n : Val) :
    heapCFunction w heap cfg "memmove" ret [d, s, n] =
      (pointerArg w cfg d).bind fun d => (pointerResult w cfg ret d).bind fun v => (pointerArg w cfg s).bind fun s =>
        (nativeArg w n).bind fun n => (moveBytes w heap cfg d s n).bind fun h => .ok (v, h) := rfl

theorem memmove_zero (hn : n.toNat = 0) (ht : isPointerType w t = true) (ht' : isPointerType w t' = true)
    (ht₃ : isPointerType w t₃ = false) (hret : isPointerType w ret = true) :
    heapCFunction w heap cfg "memmove" ret [.pointer t' (.object a') p', .pointer t (.object a) p, .bits t₃ m n] =
      .ok (.pointer ret (.object a') p', heap) := by
  simp only [heap_memmove, pointerArg, ht, ht', nativeArg, ht₃, pointerResult, hret, ite_true,
    Bool.false_eq_true, ite_false, Result.bind, Pointer.val, hn]
  rfl

theorem byteCount_add {x y : BitVec 64} {a b : Nat} (hx : x.toNat = a) (hy : y.toNat = b)
    (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : (x + y).toNat = a + b := by
  rw [BitVec.toNat_add, hx, hy, Nat.mod_eq_of_lt (by omega)]

theorem byteCount_pos {n k : Nat} (h : n = k) (nz : n ≠ 0) : 0 < k := h ▸ Nat.pos_of_ne_zero nz

theorem byteOffset {j K : Nat} (h : j = K) (hlt : j < 2 ^ 64) : (Offset.mk 1 j).bytes = K := by
  rw [Offset.bytes, Nat.one_mul, Nat.mod_eq_of_lt hlt, h]

theorem wholeSlice (xs : Array (BitVec 8)) (hi : i = 0) (hk : k = xs.size) : xs.extract i (i + k) = xs := by
  rw [hi, hk, Nat.zero_add, Array.extract_size]

theorem startSlice {ys zs : Array (BitVec 8)} (h : ys = #[]) : ys ++ zs = zs := by
  rw [h, Array.empty_append]

theorem memmove_string {zs : Array (BitVec 8)}
    (h : memoryObject heap a = some (o, md)) (hs : md.storage = .inline 1 (.bits tag 8))
    (hc : md.cells = (bitsCoding 8 1).fill c off xs) (hp : Cells.Fit 1 (.bits tag 8) c)
    (hd : heap[a']? = some o') (hm : o'.memory = some md') (ho' : md'.owner = none) (hr : md'.readOnly = false)
    (hs' : md'.storage = .inline 1 (.bits (.dt w.wk.uint8 []) 8))
    (hc' : md'.cells = (bitsCoding 8 1).fill c' 0 ys) (hp' : Cells.Fit 1 (.bits (.dt w.wk.uint8 []) 8) c')
    (hsrc : p.bytes = off + i) (hdst : p'.bytes = ys.size) (hi : i + k ≤ xs.size)
    (hin : off + i + k ≤ md.length) (hin' : ys.size + k ≤ md'.length) (r : Reachable w a) (r' : Reachable w a')
    (hn : n.toNat = k) (ht : isPointerType w t = true) (ht' : isPointerType w t' = true)
    (ht₃ : isPointerType w t₃ = false) (hret : isPointerType w ret = true) (hzs : ys ++ xs.extract i (i + k) = zs) :
    heapCFunction w heap cfg "memmove" ret [.pointer t' (.object a') p', .pointer t (.object a) p, .bits t₃ m n] =
      .ok (.pointer ret (.object a') p', heap.modify a' fun o =>
        { o with memory := some { md' with cells := (bitsCoding 8 1).fill c' 0 zs } }) := by
  have copy := moveBytes_string (cfg := cfg) h hs hc hp hd hm ho' hr hs' hc' hp' hsrc hdst hi hin hin' r r'
  rw [hzs] at copy
  simp only [heap_memmove, pointerArg, ht, ht', nativeArg, ht₃, pointerResult, hret, ite_true,
    Bool.false_eq_true, ite_false, Result.bind, Pointer.val, hn, copy]

end J2L.Import
