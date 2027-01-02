import Julia2Lean.Import.VectorCopy

/-! # Copying whole elements with reference fields

The interpreter copies every byte, including those under reference slots. Keep the resulting
cells as the background of the copied array: the element coding constrains only the bytes
and references that a read can observe. -/

namespace J2L.Import

private def copyRefs (src : IdMap Val) (i j : Nat) (ks : List Nat) (dst : IdMap Val) : IdMap Val :=
  ks.foldl (fun m k => if src[k]?.isSome then m.set (j + (k - i)) src[k]? else m) dst

private theorem copied_ref (src : IdMap Val) (i j k : Nat) {v : Val} (h : src[i + k]? = some v)
    (ks : List Nat) (dst : IdMap Val) (hks : ∀ p ∈ ks, i ≤ p)
    (hk : i + k ∈ ks ∨ dst[j + k]? = some v) : (copyRefs src i j ks dst)[j + k]? = some v := by
  induction ks generalizing dst with
  | nil => exact hk.resolve_left (by simp)
  | cons p ps ih =>
    rw [copyRefs, List.foldl_cons]
    apply ih _ (fun q hq => hks q (List.mem_cons_of_mem _ hq))
    by_cases e : i + k = p
    · subst p
      right
      simp only [h, Option.isSome_some, ite_true, Nat.add_sub_cancel_left, IdMap.get?_set_self]
    · have hp := hks p List.mem_cons_self
      simp only [List.mem_cons, e, false_or] at hk
      rcases hk with hk | hk
      · exact .inl hk
      · right; split
        · rw [IdMap.get?_set_ne _ (by omega), hk]
        · exact hk

private theorem words_bounds {i n : Nat} (hi : i % 8 = 0) (hn : n % 8 = 0) {p : Nat} (hp : p ∈ wordsOf i n) :
    i ≤ p ∧ p + 8 ≤ i + n := by
  simp only [wordsOf, hi, Nat.sub_zero, Nat.zero_add] at hp
  split at hp
  · contradiction
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [List.mem_range] at hq
  omega

private theorem words_mem {i n k : Nat} (hi : i % 8 = 0) (hk : k < n) (ha : k % 8 = 0) : i + k ∈ wordsOf i n := by
  have hn : (n == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp only [wordsOf, hn, Bool.false_eq_true, ite_false, hi, Nat.zero_add, Nat.sub_zero]
  exact List.mem_map.mpr ⟨k / 8, List.mem_range.mpr (by omega), by omega⟩

private theorem aligned_mul {size : Nat} (h : size % 8 = 0) (j : Nat) : size * j % 8 = 0 := by
  rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]

private def clearWord (c : Cells) (k : Nat) : Cells :=
  if c.refs[k]?.isNone then c else
    { c with refs := c.refs.set k none, addresses := c.addresses.set k none }

private theorem fit_clearWord {size : Nat} {l : Layout} {c : Cells} (h : Cells.Fit size l c) (k : Nat) :
    Cells.Fit size l (clearWord c k) := by
  unfold clearWord
  split
  · exact h
  · rename_i occupied
    refine ⟨fun p => ?_, fun e => ?_, fun p v hv => ?_⟩
    · by_cases eq : p = k
      · subst p; exact IdMap.get?_set_self _ _ _
      · exact (IdMap.get?_set_ne _ eq _).trans (h.1 p)
    · rw [(h.2.1 e).1] at occupied; exact absurd rfl occupied
    · by_cases eq : p = k
      · subst p; exact absurd ((IdMap.get?_set_self _ _ _).symm.trans hv) (by simp)
      · exact h.2.2 p v ((IdMap.get?_set_ne _ eq _).symm.trans hv)

private theorem fit_clearWords {size : Nat} {l : Layout} {c : Cells} (h : Cells.Fit size l c) (ks : List Nat) :
    Cells.Fit size l (ks.foldl clearWord c) := by
  induction ks generalizing c with
  | nil => exact h
  | cons k ks ih => exact ih (fit_clearWord h k)

private theorem release_words {size j n : Nat} {l : Layout} {c : Cells} (h : Cells.Fit size l c)
    (hj : j % 8 = 0) (hn : n % 8 = 0) :
    c.release j n = .ok ((wordsOf j n).foldl clearWord c) ∧
      ((wordsOf j n).foldl clearWord c).bytes = c.bytes := by
  have go (ks : List Nat) (c : Cells) (hc : Cells.Fit size l c) (hk : ∀ k ∈ ks, j ≤ k ∧ k + 8 ≤ j + n) :
      (ks.foldlM (init := c) fun c k =>
        if (c.refs[k]?).isNone && (c.addresses[k]?).isNone then Result.ok c
        else if j ≤ k && k + 8 ≤ j + n then
          Result.ok { c with refs := c.refs.set k none, addresses := c.addresses.set k none }
        else Result.gap partialPointerGap) = .ok (ks.foldl clearWord c) ∧
      (ks.foldl clearWord c).bytes = c.bytes := by
    induction ks generalizing c with
    | nil => exact ⟨rfl, rfl⟩
    | cons k ks ih =>
      have bound := hk k List.mem_cons_self
      have ih' := ih _ (fit_clearWord hc k) (fun p hp => hk p (List.mem_cons_of_mem _ hp))
      rw [List.foldlM_cons, List.foldl_cons]
      simp only [hc.1, Option.isNone_none, Bool.and_true, bound.1, bound.2, decide_true, ite_true]
      rw [← apply_ite Result.ok]
      refine ⟨ih'.1, ih'.2.trans ?_⟩
      unfold clearWord; split <;> rfl
  have done := go (wordsOf j n) c h fun _ hk => words_bounds hj hn hk
  refine ⟨?_, done.2⟩
  unfold Cells.release
  split
  · rename_i hr _
    have same (ks : List Nat) : ks.foldl clearWord c = c := by
      induction ks with
      | nil => rfl
      | cons k ks ih =>
        have he : clearWord c k = c := by unfold clearWord; rw [hr]; rfl
        rw [List.foldl_cons, he, ih]
    rw [same]
  · exact done.1

/-- Copy at element offsets `i` and `j`, using the source before releasing any overlapping words. -/
def copiedRefCells (cfg : Config) (a : Nat) (src dst : MemoryData) (size i j n : Nat) : Cells :=
  let words := (wordsOf (size * i) (size * n)).filter fun k => src.cells.refs[k]?.isSome
  let released := (wordsOf (size * j) (size * n)).foldl clearWord dst.cells
  { copiedCells cfg a src dst (size * i) (size * j) (size * n) with
    refs := copyRefs src.cells.refs (size * i) (size * j) words released.refs
    addresses := released.addresses }

theorem fit_copiedRefCells {size i j n : Nat} {l : Layout} {cfg : Config} {a : Nat} {src dst : MemoryData}
    (h : Cells.Fit size l src.cells) (hd : Cells.Fit size l dst.cells) (ha : size % 8 = 0) :
    Cells.Fit size l (copiedRefCells cfg a src dst size i j n) := by
  let released := (wordsOf (size * j) (size * n)).foldl clearWord dst.cells
  have go (ks : List Nat) (refs : IdMap Val) (hks : ∀ p ∈ ks, size * i ≤ p)
      (hd : Cells.Fit size l { released with refs }) :
      Cells.Fit size l { released with refs := copyRefs src.cells.refs (size * i) (size * j) ks refs } := by
    induction ks generalizing refs with
    | nil => exact hd
    | cons p ps ih =>
      rw [copyRefs, List.foldl_cons]
      apply ih _ (fun q hq => hks q (List.mem_cons_of_mem _ hq))
      split
      · rename_i hp
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hp
        have hr := h.2.2 p v hv
        have he : (size * j + (p - size * i)) % size = p % size := by
          have eq : size * i + (p - size * i) = p := Nat.add_sub_of_le (hks p List.mem_cons_self)
          exact (Nat.mul_add_mod _ _ _).trans ((Nat.mul_add_mod size i _).symm.trans (congrArg (· % size) eq))
        refine ⟨hd.1, fun e => by rw [e] at hr; contradiction, ?_⟩
        intro q u hu
        by_cases eq : q = size * j + (p - size * i)
        · rwa [eq, he]
        · exact hd.2.2 q u ((IdMap.get?_set_ne _ eq _).symm.trans hu)
      · exact hd
  refine go ((wordsOf (size * i) (size * n)).filter fun k => src.cells.refs[k]?.isSome) released.refs ?_ (fit_clearWords hd _)
  intro p hp
  exact (words_bounds (aligned_mul ha i) (aligned_mul ha n) (List.mem_filter.mp hp).1).1

private theorem fixed_clearWords {c : Cells} (h : Cells.Fixed c) (ks : List Nat) : Cells.Fixed (ks.foldl clearWord c) := by
  induction ks generalizing c with
  | nil => exact h
  | cons k ks ih =>
    refine ih ?_
    unfold clearWord
    split
    · exact h
    · exact .of_parts (fun f => by rw [IdMap.map_set, h.refs]; rfl) (fun f => by rw [IdMap.map_set, h.addresses]; rfl)

theorem fixed_copiedRefCells {cfg : Config} {a : Nat} {src dst : MemoryData} (h : Cells.Fixed src.cells) (hd : Cells.Fixed dst.cells)
    (size i j n : Nat) : Cells.Fixed (copiedRefCells cfg a src dst size i j n) := by
  have released := fixed_clearWords hd (wordsOf (size * j) (size * n))
  refine .of_parts (fun f => ?_) released.addresses
  have go (ks : List Nat) (refs : IdMap Val) (hr : refs.map (Val.move f) = refs) :
      (copyRefs src.cells.refs (size * i) (size * j) ks refs).map (Val.move f) = copyRefs src.cells.refs (size * i) (size * j) ks refs := by
    induction ks generalizing refs with
    | nil => exact hr
    | cons k ks ih =>
      rw [copyRefs, List.foldl_cons]
      refine ih _ ?_
      split
      · rw [IdMap.map_set, hr, ← IdMap.getElem?_map, h.refs]
      · exact hr
  exact go _ _ (released.refs f)

variable {w : World} {heap : Heap} {cfg : Config} {E : Type} {C : Coding E} {l : Layout} {val : E → Val}

private theorem copied_fill (S : C.Stores w l val) {i j n : Nat} {xs : Array E} {c : Cells} (ha : C.size % 8 = 0)
    (hn : xs.size = n) {a : Nat} {src dst : MemoryData} (hc : src.cells = C.fill c i xs) :
    copiedRefCells cfg a src dst C.size i j n = C.fill (copiedRefCells cfg a src dst C.size i j n) j xs := by
  refine Coding.eq_fill S _ _ _ fun k hk => ?_
  have atSource := Coding.fill_there S c i xs hk
  rw [← hc, Nat.mul_add] at atSource
  rw [Nat.mul_add]
  have inside (p : Nat) (hp : p < C.size) : C.size * k + p < C.size * n := by
    have h := Nat.mul_le_mul_left C.size (show k + 1 ≤ n by omega)
    rw [Nat.mul_succ] at h
    omega
  constructor
  · intro b hb
    rw [Nat.add_assoc]
    have h := atSource.1 b hb
    rw [Nat.add_assoc] at h
    exact copiedCells_get (inside _ (S.inside _ _ hb)) h
  · intro b hb
    rw [Nat.add_assoc]
    have h := atSource.2 b hb
    dsimp only at h
    rw [Nat.add_assoc] at h
    have aligned : (C.size * k + b.1) % 8 = 0 := by
      have hr := S.refs_word b.1 ((S.refs_at _).symm ▸ List.mem_map_of_mem hb)
      have := aligned_mul ha k
      omega
    apply copied_ref _ _ _ _ h
    · intro p hp
      exact (words_bounds (aligned_mul ha i) (aligned_mul ha n) (List.mem_filter.mp hp).1).1
    · exact .inl (List.mem_filter.mpr ⟨words_mem (aligned_mul ha i) (inside _ (S.refs_inside _ _ hb)) aligned, by rw [h]; rfl⟩)

private theorem copySlots (src : IdMap Val) (i j : Nat) (ks : List Nat) (dst : Cells) :
    ((ks.map fun k => (k - i, src[k]?, (none : Option (Allocation × Offset)))).foldl (fun (c : Cells) (k, v, p) =>
      { c with refs := if v.isSome then c.refs.set (j + k) v else c.refs
               addresses := if p.isSome then c.addresses.set (j + k) p else c.addresses }) dst) =
      { dst with refs := copyRefs src i j ks dst.refs } := by
  induction ks generalizing dst with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, List.foldl_cons, ih]
    rfl

theorem move_refs {a a' off i j n : Nat} {o o' : HeapObject} {md md' : MemoryData} {c : Cells} {xs : Array E}
    (S : C.Stores w l val) (h : Sized heap a C.size o md) (h' : Sized heap a' C.size o' md')
    (hc : md.cells = C.fill c off xs) (hi : i = off) (hp : Cells.Fit C.size l c) (hd : Cells.Fit C.size l md'.cells)
    (hz : md.zeroinit = true) (hr : md'.readOnly = false)
    (hstr : (heap[md'.base a']?).any (fun o => typeEgal [] o.ty (.dt w.wk.string [])) = false)
    (ha : C.size % 8 = 0) (hn : xs.size = n) (hin : i + n ≤ md.length) (hin' : j + n ≤ md'.length)
    (r : Reachable w a) (r' : Reachable w a') :
    moveBytes w heap cfg (.addr (.object a') ⟨C.size, j⟩) (.addr (.object a) ⟨C.size, i⟩) (C.size * n) =
      .ok (heap.modify a' fun o => { o with memory := some { md' with
        cells := C.fill (copiedRefCells cfg a md md' C.size i j n) j xs } }) := by
  subst off
  by_cases hk : n = 0
  · subst hk
    rw [Array.eq_empty_of_size_eq_zero hn]
    have he : copiedRefCells cfg a md md' C.size i j 0 = md'.cells := by
      unfold copiedRefCells copiedCells
      rw [Nat.mul_zero]
      rfl
    rw [he]
    simp only [Nat.mul_zero, moveBytes, beq_self_eq_true, ite_true, pure, Result.ok.injEq]
    apply Array.ext_getElem?
    intro k
    rw [Array.getElem?_modify]
    split
    · rename_i e; subst k; rw [h'.raw.1, Option.map_some]
      change some o' = some { o' with memory := some md' }
      rw [← h'.raw.2.1]
    · rfl
  have hpos : (C.size * n == 0) = false := by
    have := Nat.mul_pos S.positive (Nat.pos_of_ne_zero hk)
    simp only [beq_eq_false_iff_ne]; omega
  have haddr : (memoryRegion cfg a md).address = fun _ => none := by
    have hfit : Cells.Fit C.size l md.cells := hc ▸ Coding.fit_fill S hp i xs
    exact funext hfit.1
  have href : (memoryRegion cfg a md).ref = fun k => md.cells.refs[k]? := rfl
  have hbytes : ((List.range (C.size * n)).map fun k => match (memoryRegion cfg a md).bytes[C.size * i + k]? with
      | some b => some b
      | none => if (memoryRegion cfg a md).filled then some (UInt8.ofNat ((memoryRegion cfg a md).byte (C.size * i + k))) else none) =
      (List.range (C.size * n)).map fun k => some (md.cells.bytes[C.size * i + k]?.getD 0) := by
    apply List.map_congr_left
    intro k _
    simp only [memoryRegion, hz, Bool.true_or, ite_true]
    cases md.cells.bytes[C.size * i + k]? <;> rfl
  have hwords : ((wordsOf (C.size * i) (C.size * n)).filter fun k => md.cells.refs[k]?.isSome).any
      (fun k => k < C.size * i || C.size * i + C.size * n < k + 8) = false := by
    rw [List.any_eq_false]
    intro k hk
    have := words_bounds (aligned_mul ha i) (aligned_mul ha n) (List.mem_filter.mp hk).1
    simp [Nat.not_lt.mpr this.1, Nat.not_lt.mpr this.2]
  have hany : ((List.range (C.size * n)).map fun k => some (md.cells.bytes[C.size * i + k]?.getD 0)).any Option.isNone = false := by
    simp [List.any_map]
  have hgap := (congrArg (fun bs => List.any bs Option.isNone) hbytes).trans hany
  have rel := release_words hd (aligned_mul ha j) (aligned_mul ha n)
  rw [← copied_fill S ha hn hc]
  simp only [moveBytes, hpos, Bool.false_eq_true, ite_false, bind, Result.bind, pure, h.place r hin, h'.place r' hin',
    Place.region, haddr, href, Option.isSome_none, Bool.or_false, Bool.and_false, updatePlace,
    aligned_mul ha i, aligned_mul ha j, bne_self_eq_false, rel.1, rel.2, copySlots, hstr, Bool.false_and]
  erw [hwords, hgap, Bool.and_false, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
  exact h'.setMemory hr (copiedRefCells cfg a md md' C.size i j n)

/-- The pointer form of `jl_genericmemory_copyto` counts elements, unlike C `memmove`. -/
theorem foreign_ref_copy {a a' size i j n : Nat} {o o' : HeapObject} {md md' : MemoryData}
    {bindings : List (Nat × Nat)} {ret : JType} {args : List Val} {heap' : Heap} {dp sp len : Val}
    (h : Sized heap a size o md) (h' : Sized heap a' size o' md') (hs : Stored md'.storage size l)
    (hargs : args = [.obj a', dp, .obj a, sp, len]) (ht : typeEgal [] o'.ty o.ty = true)
    {m : Nat} {b : BitVec m} (hb : nativeArg w len = .ok b.toNat) (hn : b.toNat = n)
    (hd : pointerArg w cfg dp = .ok (.addr (.object a') ⟨size, j⟩))
    (hp : pointerArg w cfg sp = .ok (.addr (.object a) ⟨size, i⟩))
    (h₀ : containAddresses args = false)
    (hm : moveBytes w heap cfg (.addr (.object a') ⟨size, j⟩) (.addr (.object a) ⟨size, i⟩) (size * n) = .ok heap') :
    cFunctionWithIdSet w heap bindings cfg "jl_genericmemory_copyto" ret args = .ok (nothingVal w, heap', bindings) := by
  have hc : heapCFunction w heap cfg "jl_genericmemory_copyto" ret args = .ok (nothingVal w, heap') := by
    rw [Nat.mul_comm] at hm
    rw [hn] at hb
    rw [hargs]
    conv => lhs; whnf
    simp only [h'.object, h.object, bind, Result.bind, pure, ht, Bool.not_true, Bool.false_eq_true,
      ite_false, hb, hd, hp]
    rcases hs with hs | ⟨hs, rfl, rfl⟩ <;> simp only [hs, ElementStorage.elsize, hm]
  have hf : cFunction w heap bindings cfg "jl_genericmemory_copyto" ret args = .ok (nothingVal w, heap', bindings) := by
    simp [cFunction, hc, bind, Result.bind, pure]
  simp [cFunctionWithIdSet, h₀, hf, LocalOp.unsupported]

end J2L.Import
