import Julia2Lean.Import.UnionValues

/-! Unboxed union arrays have two regions. Payloads occupy `width * capacity` bytes;
the byte at `width * capacity + i` selects the active layout at `width * i`.
The unused bytes of a payload are written as unknown. -/

namespace J2L.Import

structure UnionSlot where
  selector : Nat
  tag : JType
  layout : Layout
  bytes : List (Nat × UInt8)

structure Packing (E : Type) where
  width : Nat
  slot : E → UnionSlot

namespace Packing

variable {E A B : Type} {w : World} {n : Nat} {ts : List JType} {ls : List Layout}

/-- The static layout check includes the inactive tail, so that replacing a slot
forgets every byte that is not part of its new value. -/
def covers (n : Nat) (l : Layout) : Bool :=
  let ks := padding n l ++ byteOffsets l
  (ks.all (· < n)) && (List.range n).all (ks.contains ·) && decide (byteOffsets l).Nodup

structure Member (w : World) (n : Nat) (ts : List JType) (ls : List Layout) (s : UnionSlot) (v : Val) : Prop where
  tag : ts[s.selector]? = some s.tag
  layout : ls[s.selector]? = some s.layout
  small : s.selector < 256
  find : ts.findIdx? (typeEgal [] · s.tag) = some s.selector
  typed : ∀ heap, typeOf w heap v = .ok s.tag
  plain : containsAddress v = false
  offsets : s.bytes.map (·.1) = byteOffsets s.layout
  covered : covers n s.layout = true
  empty : n = 0 → v = .struct_ s.tag []
  encode : ∀ heap base (c : Cells), c.addresses = .empty → c.refs = .empty →
    J2L.encode w heap base s.layout v c = .ok { c with bytes := writeBytes c.bytes base s.bytes }
  load : ∀ (r : Region) base, (∀ k, r.address k = none) → (∀ k, r.ref k = none) →
    (∀ b ∈ s.bytes, r.bytes[base + b.1]? = some b.2) → loadElement w r base s.layout = .ok v

def leaf (C : Coding A) (n j : Nat) (t : JType) (l : Layout) : Packing A :=
  ⟨n, fun x => ⟨j, t, l, C.bytes x⟩⟩

def choice (L : Packing A) (R : Packing B) : Packing (A ⊕ B) :=
  ⟨L.width, Sum.elim L.slot R.slot⟩

def Stores (C : Packing E) (w : World) (ts : List JType) (ls : List Layout) (val : E → Val) : Prop :=
  ∀ x, Member w C.width ts ls (C.slot x) (val x)

theorem nonempty {n : Nat} (h : 0 < n) (v : Val) (t : JType) : n = 0 → v = .struct_ t [] := by omega

theorem leaf_stores {C : Coding A} {t : JType} {l : Layout} {j : Nat} {val : A → Val}
    (S : C.StoresAt w l val) (tag : ts[j]? = some t) (layout : ls[j]? = some l) (small : j < 256)
    (find : ts.findIdx? (typeEgal [] · t) = some j) (typed : ∀ heap x, typeOf w heap (val x) = .ok t)
    (covered : covers n l = true) (refs : refOffsets l = []) (empty : ∀ x, n = 0 → val x = .struct_ t []) :
    (leaf C n j t l).Stores w ts ls val := by
  intro x
  have noRefs : C.refs x = [] := List.map_eq_nil_iff.mp ((S.refs_at x).trans refs)
  refine ⟨tag, layout, small, find, fun h => typed h x, S.noAddress x, S.bytes_at x, covered, empty x, ?_, ?_⟩
  · intro heap base c ha hr
    have room : Cells.Room c base (byteOffsets l) (refOffsets l) := by
      rw [refs]
      exact ⟨fun _ => by rw [ha]; rfl, fun _ _ => by rw [hr]; rfl, by simp, by simp⟩
    rw [show (leaf C n j t l |>.slot x).layout = l from rfl, S.encode heap base x c room, Coding.write, noRefs]
    rfl
  · intro r base ha hr hb
    have hd := S.decode r base x ha (fun _ _ => hr _) ⟨hb, by simp [noRefs]⟩
    simp only [leaf, loadElement, refs, hd, bind, Result.bind, pure]

theorem choice_stores {L : Packing A} {R : Packing B} {f : A → Val} {g : B → Val}
    (left : L.Stores w ts ls f) (right : R.Stores w ts ls g) (size : L.width = R.width) :
    (choice L R).Stores w ts ls (choiceVal f g) := by
  intro x
  cases x with
  | inl x => exact left x
  | inr x =>
    change Member w L.width ts ls (R.slot x) (g x)
    rw [size]; exact right x

abbrev Edits := List (Nat × Option UInt8)
abbrev Bytes := IdMap UInt8

def applyEdits (m : Bytes) (xs : Edits) : Bytes := xs.foldl (fun m x => m.set x.1 x.2) m

private theorem commute_one (k : Nat) (v : Option UInt8) : ∀ (xs : Edits) (m : Bytes), k ∉ xs.map Prod.fst →
    (applyEdits m xs).set k v = applyEdits (m.set k v) xs
  | [], _, _ => rfl
  | x :: xs, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    change (applyEdits (m.set x.1 x.2) xs).set k v = applyEdits ((m.set k v).set x.1 x.2) xs
    rw [commute_one k v xs _ h.2]
    exact congrArg (fun m => applyEdits m xs) (IdMap.setBits_comm _ _ _ _ _ _ _ (Ne.symm h.1))

private theorem commute (xs : Edits) : ∀ (ys : Edits) (m : Bytes),
    (∀ k ∈ ys.map Prod.fst, k ∉ xs.map Prod.fst) → applyEdits (applyEdits m xs) ys = applyEdits (applyEdits m ys) xs
  | [], _, _ => rfl
  | y :: ys, m, h => by
    change applyEdits ((applyEdits m xs).set y.1 y.2) ys = applyEdits (applyEdits (m.set y.1 y.2) ys) xs
    rw [commute_one _ _ _ _ (h _ (by simp)), commute xs ys _ (fun k hk => h k (by simp [hk]))]

private theorem absorb_one (k : Nat) (v : Option UInt8) : ∀ (ys : Edits) (m : Bytes), k ∈ ys.map Prod.fst →
    applyEdits (m.set k v) ys = applyEdits m ys
  | [], _, h => by simp at h
  | y :: ys, m, h => by
    change applyEdits ((m.set k v).set y.1 y.2) ys = applyEdits (m.set y.1 y.2) ys
    by_cases e : k = y.1
    · subst k; exact congrArg (fun m => applyEdits m ys) (IdMap.setBits_setBits _ _ _ _ _)
    · have eq : (m.set k v).set y.1 y.2 = (m.set y.1 y.2).set k v := IdMap.setBits_comm _ _ _ _ _ _ _ e
      rw [eq, absorb_one _ _ ys _ (by simpa [e] using h)]

theorem absorb (ys : Edits) : ∀ (xs : Edits) (m : Bytes),
    (∀ k ∈ xs.map Prod.fst, k ∈ ys.map Prod.fst) → applyEdits (applyEdits m xs) ys = applyEdits m ys
  | [], _, _ => rfl
  | x :: xs, m, h => by
    change applyEdits (applyEdits (m.set x.1 x.2) xs) ys = _
    rw [absorb ys xs _ (fun k hk => h k (by simp [hk])), absorb_one _ _ _ _ (h _ (by simp))]

variable (C : Packing E) (len : Nat)

def edits (i : Nat) (x : E) : Edits :=
  let s := C.slot x
  (padding C.width s.layout).map (fun k => (C.width * i + k, none)) ++
  s.bytes.map (fun b => (C.width * i + b.1, some b.2)) ++
  [(len * C.width + i, some (UInt8.ofNat (s.selector % 256)))]

def put (c : Cells) (i : Nat) (x : E) : Cells :=
  if i < len then { c with bytes := applyEdits c.bytes (C.edits len i x) } else c

def fillFrom : Nat → List E → Cells → Cells
  | _, [], c => c
  | i, x :: xs, c => fillFrom (i + 1) xs (C.put len c i x)

def fill (c : Cells) (off : Nat) (xs : Array E) : Cells := C.fillFrom len off xs.toList c

private theorem fillFrom_append (x : E) : ∀ (xs : List E) (i : Nat) (c : Cells),
    C.fillFrom len i (xs ++ [x]) c = C.put len (C.fillFrom len i xs c) (i + xs.length) x
  | [], _, _ => rfl
  | y :: xs, i, c => by
    rw [List.cons_append, fillFrom, fillFrom, fillFrom_append x xs, List.length_cons, Nat.add_right_comm, Nat.add_assoc]

theorem put_fill_push (c : Cells) (off : Nat) (xs : Array E) (x : E) :
    C.put len (C.fill len c off xs) (off + xs.size) x = C.fill len c off (xs.push x) := by
  rw [fill, fill, Array.toList_push, fillFrom_append, Array.length_toList]

variable {C} {len} {val : E → Val}

theorem keys (S : C.Stores w ts ls val) (len i k : Nat) (x : E) :
    k ∈ (C.edits len i x).map Prod.fst ↔
      C.width * i ≤ k ∧ k < C.width * i + C.width ∨ k = len * C.width + i := by
  have hc := (S x).covered
  simp only [covers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.mem_range] at hc
  have hk : (C.edits len i x).map Prod.fst =
      (padding C.width (C.slot x).layout ++ byteOffsets (C.slot x).layout).map (C.width * i + ·) ++ [len * C.width + i] := by
    rw [← (S x).offsets]
    simp [edits, List.map_map, Function.comp_def]
  rw [hk, List.mem_append, List.mem_singleton, List.mem_map]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨b, hb, rfl⟩
    have := hc.1.1 b hb; omega
  · intro h
    exact ⟨k - C.width * i, hc.1.2 _ (by omega), by omega⟩

private theorem put_comm (S : C.Stores w ts ls val) (c : Cells) {i j : Nat} (h : i ≠ j) (x y : E) :
    C.put len (C.put len c i x) j y = C.put len (C.put len c j y) i x := by
  by_cases hi : i < len <;> by_cases hj : j < len <;> simp only [put, hi, hj, ite_false, ite_true]
  congr 1
  apply commute
  intro k hk hn
  rw [keys S, Nat.mul_comm len] at hk hn
  have bounds (a b : Nat) (h : a < b) : C.width * a + C.width ≤ C.width * b := Nat.mul_succ C.width a ▸ Nat.mul_le_mul_left _ h
  have := bounds i len hi
  have := bounds j len hj
  rcases Nat.lt_or_gt_of_ne h with h | h <;> have := bounds _ _ h <;> omega

private theorem put_put (S : C.Stores w ts ls val) (c : Cells) (i : Nat) (x y : E) :
    C.put len (C.put len c i x) i y = C.put len c i y := by
  by_cases hi : i < len <;> simp only [put, hi, ite_false, ite_true]
  congr 1
  exact absorb _ _ _ fun k hk => (keys S _ _ _ _).mpr ((keys S _ _ _ _).mp hk)

private theorem put_fillFrom (S : C.Stores w ts ls val) (x : E) : ∀ (xs : List E) (i k : Nat) (c : Cells), k < i →
    C.put len (C.fillFrom len i xs c) k x = C.fillFrom len i xs (C.put len c k x)
  | [], _, _, _, _ => rfl
  | y :: xs, i, k, c, h => by
    rw [fillFrom, fillFrom, put_fillFrom S x xs _ _ _ (by omega), put_comm S c (by omega)]

private theorem fillFrom_set (S : C.Stores w ts ls val) (x : E) : ∀ (xs : List E) (i : Nat) (c : Cells) (j : Nat),
    j < xs.length → C.put len (C.fillFrom len i xs c) (i + j) x = C.fillFrom len i (xs.set j x) c
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | y :: xs, i, c, 0, _ => by
    show C.put len (C.fillFrom len (i + 1) xs (C.put len c i y)) i x = C.fillFrom len (i + 1) xs (C.put len c i x)
    rw [put_fillFrom S x xs _ _ _ (by omega), put_put S]
  | y :: xs, i, c, j + 1, h => by
    rw [List.set_cons_succ, fillFrom, fillFrom, ← fillFrom_set S x xs _ _ _ (Nat.lt_of_succ_lt_succ h)]
    congr 1; omega

theorem put_fill_set (S : C.Stores w ts ls val) (c : Cells) (off : Nat) (xs : Array E) {i : Nat} (h : i < xs.size) (x : E) :
    C.put len (C.fill len c off xs) (off + i) x = C.fill len c off (xs.set i x) := by
  rw [fill, fill, Array.toList_set]
  exact fillFrom_set S x xs.toList off c i (by simpa using h)

theorem fit_fill {size : Nat} {l : Layout} {c : Cells} (h : Cells.Fit size l c) (C : Packing E) (len off : Nat) (xs : Array E) :
    Cells.Fit size l (C.fill len c off xs) := by
  unfold fill
  induction xs.toList generalizing c off with
  | nil => exact h
  | cons x xs ih =>
    rw [fillFrom]
    apply ih
    unfold put
    split <;> exact h

theorem put_eq (C : Packing E) (c : Cells) {i : Nat} (hi : i < len) (x : E) :
    C.put len c i x = writeLE
      { c with bytes := writeBytes (c.clearPadding (C.width * i) C.width (C.slot x).layout).bytes (C.width * i) (C.slot x).bytes }
      (len * C.width + i) 1 (C.slot x).selector := by
  simp only [put, hi, ite_true, edits, applyEdits, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil,
    writeLE, Cells.clearPadding, writeBytes]
  rfl

variable {md : MemoryData} {c : Cells} {off : Nat} {xs : Array E}

theorem read (S : C.Stores w ts ls val) (cfg : Config) (elem : JType) (a : Nat)
    (hs : md.storage = .union C.width ts ls)
    (plain : Cells.Fit (C.width + 1) (.union C.width ts ls) c)
    (hc : md.cells = C.fill md.length c off xs) {i : Nat} (hi : i < xs.size) (hin : off + i < md.length) :
    readElement w cfg elem a md (off + i) = .ok (val xs[i]) := by
  let x := xs[i]
  let k := off + i
  let s := C.slot x
  have M := S x
  have fit := fit_fill plain C md.length off xs
  rw [← hc] at fit
  obtain ⟨hr, ha⟩ := fit.2.1 rfl
  have written : md.cells = C.put md.length md.cells k x := by
    rw [hc, put_fill_set S _ _ _ hi, Array.set_getElem_self]
  rw [put_eq C _ hin] at written
  let r := memoryRegion cfg a md
  have sel : md.cells.bytes[md.length * C.width + k]? = some (UInt8.ofNat (s.selector % 256)) := by
    rw [written, writeLE, writeLE]
    exact IdMap.get?_insert_self _ _ _
  have index : r.loadByte (md.length * C.width + k) = .ok s.selector := by
    have ht : s.selector < 256 := M.small
    simp [r, Region.loadByte, memoryRegion, hr, ha, sel, Nat.mod_eq_of_lt ht]
    rfl
  have hb : ∀ b ∈ s.bytes, r.bytes[C.width * k + b.1]? = some b.2 := by
    intro b bh
    have offset : b.1 ∈ byteOffsets s.layout := M.offsets ▸ List.mem_map_of_mem (f := Prod.fst) bh
    have covered := M.covered
    simp only [covers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at covered
    have lt := covered.1.1 b.1 (List.mem_append_right _ offset)
    have ne : C.width * k + b.1 ≠ md.length * C.width + k := by
      have h := Nat.mul_le_mul_left C.width (show k + 1 ≤ md.length from hin)
      rw [Nat.mul_succ] at h
      rw [Nat.mul_comm md.length]; omega
    change md.cells.bytes[_]? = _
    rw [written, writeLE, writeLE]
    rw [IdMap.get?_insert_ne _ ne]
    apply get?_writeBytes _ _ _ _ _ bh
    rw [M.offsets]; exact covered.2
  have loaded := M.load r (C.width * k) (fun _ => by simp [r, memoryRegion, ha]; rfl) (fun _ => by simp [r, memoryRegion, hr]; rfl) hb
  simp only [readElement, hs]
  rw [index]
  simp only [bind, Result.bind, pure]
  rw [M.tag, M.layout]
  by_cases h : C.width = 0
  · simpa only [h, beq_self_eq_true, ite_true] using congrArg Result.ok (M.empty h).symm
  · simpa only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ite_false] using loaded

theorem write (S : C.Stores w ts ls val) (heap : Heap) (op : String) (elem : JType) (a : Nat)
    (hs : md.storage = .union C.width ts ls)
    (plain : Cells.Fit (C.width + 1) (.union C.width ts ls) md.cells)
    (owner : md.owner = none) (writable : md.readOnly = false)
    {i : Nat} (hi : i < md.length) (x : E) (hx : isa w heap (val x) elem = .ok true) :
    writeElement w heap op elem a md i (val x) = .ok (heap.modify a fun o => { o with
      memory := some { md with zeroinit := false, cells := C.put md.length md.cells i x } }) := by
  have M := S x
  have enc := M.encode heap (C.width * i) (md.cells.clearPadding (C.width * i) C.width (C.slot x).layout)
    (plain.2.1 rfl).2 (plain.2.1 rfl).1
  rw [put_eq C _ hi]
  simp only [writeElement, M.plain, hx, Bool.not_true, Bool.and_false, bind, Result.bind, pure, hs, M.typed, M.find,
    M.layout, Bool.false_eq_true, ite_false, setMemory, writable, owner, ElementStorage.zeroAfterStore]
  split
  · rename_i h
    have he := M.covered
    have h0 : C.width = 0 := by simpa using h
    simp only [covers, h0, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at he
    have empty : (C.slot x).bytes = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun b hb => Nat.not_lt_zero _ (he.1.1 b.1 (List.mem_append_right _ (M.offsets ▸ List.mem_map_of_mem (f := Prod.fst) hb)))
    have pad : padding C.width (C.slot x).layout = [] := by
      rw [h0]
      exact List.eq_nil_iff_forall_not_mem.mpr fun k hk => Nat.not_lt_zero _ (he.1.1 k (List.mem_append_left _ hk))
    simp only [Cells.clearPadding, pad, empty, writeBytes, List.foldl_nil]
  · rw [enc]; rfl

end Packing
end J2L.Import
