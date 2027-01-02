import Julia2Lean.Import.PlaceAlgebra
import Julia2Lean.Import.PlaceAddresses

/-!
# Moving memory regions

A region keeps the same bytes and offsets. Only the values in reference slots
and the allocations named by pointers move. Unwritten bytes and conversions
between pointers and numbers must not depend on the choice of addresses.
-/

namespace J2L

variable (f : Nat → Nat)

theorem boundsError_move {α β : Type} (g : α → β) (w : World) (v i : Val) :
    boundsError w (v.move f) (i.move f) = (boundsError w v i).move f g :=
  raise_move f g w w.wk.boundsError [v, i]

def Region.move (r : Region) : Region :=
  { r with ref := fun k => (r.ref k).map (Val.move f),
           address := fun k => (r.address k).map fun a => (a.1.move f, a.2) }

@[simp] theorem MemoryData.base_move (m : MemoryData) (addr : Nat) :
    (m.move f).base (f addr) = f (m.base addr) := by
  simp only [MemoryData.base, MemoryData.move]
  cases m.owner <;> rfl

theorem memoryRegion_move {cfg : Config} (hc : cfg.uninitializedByte = none) (addr : Nat) (m : MemoryData) :
    memoryRegion cfg (f addr) (m.move f) = (memoryRegion cfg addr m).move f := by
  simp only [memoryRegion, Region.move, MemoryData.move, Cells.move, IdMap.getElem?_map,
    Config.unwrittenByte, hc]

theorem cellsRegion_move {cfg : Config} (hc : cfg.uninitializedByte = none) (addr : Nat) (c : Cells) :
    cellsRegion cfg (f addr) (c.move f) = (cellsRegion cfg addr c).move f := by
  simp only [cellsRegion, Region.move, Cells.move, IdMap.getElem?_map, Config.unwrittenByte, hc]

theorem writeLE_move (c : Cells) (base count n : Nat) :
    writeLE (c.move f) base count n = (writeLE c base count n).move f := by
  induction count generalizing c base n with
  | zero => rfl
  | succ k ih =>
    rw [writeLE, writeLE]
    exact ih { c with bytes := c.bytes.insert base (UInt8.ofNat (n % 256)) } _ _

theorem readLE_move (r : Region) (base count : Nat) :
    readLE (r.move f) base count = readLE r base count := by
  induction count generalizing base with
  | zero => rfl
  | succ k ih => rw [readLE, readLE, ih]; rfl

private theorem foldCells_move (step : Cells → Nat → Result Cells)
    (hs : ∀ c k, step (c.move f) k = (step c k).move f (Cells.move f)) (c : Cells) (ks : List Nat) :
    ks.foldlM step (c.move f) = (ks.foldlM step c).move f (Cells.move f) := by
  induction ks generalizing c with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldlM_cons, List.foldlM_cons, hs]
    exact Result.bind_move ih

theorem Cells.clearPadding_move (c : Cells) (base size : Nat) (l : Layout) :
    (c.move f).clearPadding base size l = (c.clearPadding base size l).move f := rfl

theorem Cells.release_move (c : Cells) (base count : Nat) :
    (c.move f).release base count = (c.release base count).move f (Cells.move f) := by
  let step := fun (c : Cells) (k : Nat) =>
    if (c.refs[k]?).isNone && (c.addresses[k]?).isNone then Result.ok c
    else if base ≤ k && k + 8 ≤ base + count then
      Result.ok { c with refs := c.refs.set k none, addresses := c.addresses.set k none }
    else Result.gap partialPointerGap
  have hs : ∀ c k, step (c.move f) k = (step c k).move f (Cells.move f) := by
    intro c k
    simp only [step, Cells.move, IdMap.getElem?_map, Option.isNone_map]
    split
    · rfl
    split <;> simp [Cells.move]
  obtain ⟨bytes, refs, addresses⟩ := c
  cases refs <;> cases addresses <;> first | rfl | exact foldCells_move f step hs _ _

theorem Cells.store_move (c : Cells) (base count n : Nat) :
    (c.move f).store base count n = (c.store base count n).move f (Cells.move f) := by
  unfold store
  rw [release_move]
  apply Result.bind_move
  intro c
  simp only [writeLE_move, Result.move_pure]

theorem Cells.setRef_move (c : Cells) (base : Nat) (v : Option Val) :
    (c.move f).setRef base (v.map (Val.move f)) = (c.setRef base v).move f := by
  have hb : (c.move f).bytes = c.bytes := rfl
  simp only [setRef, hb, Option.isNone_map, writeLE_move]
  split <;> simp [Cells.move, apply_ite (IdMap.map _)]

theorem Cells.markAddress_move (c : Cells) (base : Nat) (p : Allocation × Offset) :
    (c.move f).markAddress base (p.1.move f, p.2) = (c.markAddress base p).move f (Cells.move f) := by
  unfold markAddress
  split <;> simp [Cells.move]

theorem Region.plain_move (r : Region) (base count : Nat) :
    (r.move f).plain base count = r.plain base count := by
  simp only [plain, move, Option.isNone_map]

theorem Region.known_move (r : Region) (base count : Nat) :
    (r.move f).known base count = r.known base count := rfl

theorem Region.loadByte_move (r : Region) (ha : r.cfg.addressChoice = none) (k : Nat) :
    (r.move f).loadByte k = (r.loadByte k).move f id := by
  simp only [loadByte, move]
  cases r.ref (k - k % 8) with
  | some => rfl
  | none =>
    cases r.address (k - k % 8) with
    | none => simp [apply_ite (Result.move f id)]
    | some a =>
      obtain ⟨a, x⟩ := a
      cases a <;> simp [Allocation.move, Config.addressNumber, ha] <;> rfl

theorem Region.load_move (r : Region) (ha : r.cfg.addressChoice = none) (base count : Nat) :
    (r.move f).load base count = (r.load base count).move f id := by
  unfold load
  rw [plain_move]
  cases r.plain base count with
  | true =>
    rw [readLE_move]
    simp [Region.move, apply_ite (Result.move f id)]
    rfl
  | false =>
    have h := Result.mapM_move (g := id) (k := fun k => r.loadByte (base + k))
      (k' := fun k => (r.move f).loadByte (base + k)) (h := id)
      (fun k => loadByte_move f r ha (base + k)) (List.range count)
    simp only [List.map_id_fun, id_eq] at h
    rw [h]
    apply Result.bind_move
    intro x
    rfl

theorem Region.loadPointer_move (r : Region) (ha : r.cfg.addressChoice = none) (base : Nat) :
    (r.move f).loadPointer base = (r.loadPointer base).move f (Pointer.move f) := by
  unfold loadPointer
  have h : (r.move f).address base = (r.address base).map fun a => (a.1.move f, a.2) := rfl
  rw [h]
  cases r.address base with
  | some a => cases a; rfl
  | none =>
    simp only [Option.map_none, load_move f r ha]
    apply Result.bind_move
    intro n
    simp [Region.move, Config.numberPointer, ha, Pointer.move]

theorem Region.reference_move (r : Region) (ha : r.cfg.addressChoice = none) (base : Nat) :
    (r.move f).reference base = (r.reference base).move f (Option.map (Val.move f)) := by
  unfold reference
  have hr : (r.move f).ref base = (r.ref base).map (Val.move f) := rfl
  rw [hr]
  cases r.ref base with
  | some => rfl
  | none =>
    have hb : (r.move f).bytes = r.bytes := rfl
    simp only [Option.map_none, hb, load_move f r ha]
    split
    · rfl
    apply Result.bind_move
    intro n
    simp [apply_ite (Result.move f (Option.map (Val.move f)))]

namespace Result

private theorem move_mapM_id {α β : Type} (xs : List α) (k : α → Result β)
    (hk : ∀ x, (k x).move f id = k x) : (xs.mapM k).move f id = xs.mapM k := by
  simpa only [List.map_id_fun, id_eq] using
    (mapM_move (g := id) (k := k) (k' := k) (fun a => (hk a).symm) xs).symm

@[simp] theorem move_typeInfo (w : World) (t : JType) :
    (typeInfo w t).move f id = typeInfo w t := by
  unfold typeInfo
  split <;> rfl

@[simp] theorem move_namedTupleNames (ps : List TParam) :
    (namedTupleNames ps).move f id = namedTupleNames ps := by
  unfold namedTupleNames
  split
  · apply move_mapM_id
    intro v
    cases v <;> rfl
  · rfl

@[simp] theorem move_fieldTypes (w : World) (t : JType) :
    (fieldTypes w t).move f id = fieldTypes w t := by
  unfold fieldTypes
  repeat' first
    | rfl
    | apply move_mapM_id; intro p; cases p <;> rfl
    | split
    | simp only [move_bind, move_namedTupleNames, move_pure, id_eq]

@[simp] theorem move_layoutOf (w : World) (fuel : Nat) (t : JType) :
    (layoutOf w fuel t).move f id = layoutOf w fuel t := by
  induction fuel generalizing t with
  | zero => rfl
  | succ fuel ih =>
    rw [layoutOf]
    split
    · rfl
    rw [move_bind, move_typeInfo]
    congr 1
    funext info
    rw [move_bind, move_fieldTypes]
    congr 1
    funext fts
    split
    · rfl
    rw [move_bind]
    congr 1
    · apply move_mapM_id
      rintro ⟨d,ft⟩
      dsimp only
      split
      · rfl
      split
      · rw [move_bind, move_mapM_id f _ _ ih]
        rfl
      · apply ih

end Result

theorem definedPrefix_move (vs : List (Option Val)) :
    definedPrefix (vs.map (Option.map (Val.move f))) = (definedPrefix vs).map (List.map (Val.move f)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | none => simp [definedPrefix, Function.comp_def, apply_ite (Option.map _)]
    | some v => simp [definedPrefix, ih, Function.comp_def]

mutual
  theorem decode_move (w : World) (r : Region) (ha : r.cfg.addressChoice = none) (base : Nat) (l : Layout) :
      decode w (r.move f) base l = (decode w r base l).move f (Option.map (Val.move f)) := by
    cases l with
    | bits t width =>
      simp only [decode]
      cases isPointerType w t with
      | false =>
        rw [Region.load_move f r ha]
        apply Result.bind_move
        intro n
        rfl
      | true =>
        rw [Region.loadPointer_move f r ha]
        apply Result.bind_move
        intro p
        simp
    | ref => exact Region.reference_move f r ha base
    | struct_ t offs fs =>
      simp only [decode, decodeFields_move w r ha base offs fs]
      apply Result.bind_move
      intro vs
      rw [definedPrefix_move]
      cases definedPrefix vs <;> simp [Val.move]
    | union size types ms =>
      simp only [decode, Region.loadByte_move f r ha]
      apply Result.bind_move
      intro sel
      exact decodeMember_move w r ha base sel ms
  termination_by structural l

  theorem decodeFields_move (w : World) (r : Region) (ha : r.cfg.addressChoice = none)
      (base : Nat) (offsets : List Nat) (fs : List Layout) :
      decodeFields w (r.move f) base offsets fs =
        (decodeFields w r base offsets fs).move f (List.map (Option.map (Val.move f))) := by
    cases fs with
    | nil => rfl
    | cons l fs =>
      cases offsets with
      | nil => rfl
      | cons off offs =>
        simp only [decodeFields, decode_move w r ha (base+off) l, decodeFields_move w r ha base offs fs]
        apply Result.bind_move
        intro v
        apply Result.bind_move
        intro vs
        rfl
  termination_by structural fs

  theorem decodeMember_move (w : World) (r : Region) (ha : r.cfg.addressChoice = none)
      (base sel : Nat) (ms : List Layout) :
      decodeMember w (r.move f) base sel ms = (decodeMember w r base sel ms).move f (Option.map (Val.move f)) := by
    cases ms with
    | nil => rfl
    | cons l ms =>
      rw [decodeMember, decodeMember]
      split
      · exact decode_move w r ha base l
      · exact decodeMember_move w r ha base (sel-1) ms
  termination_by structural ms
end

section
variable {w : World} {heap heap' : Heap}

mutual
  theorem encode_move (ht : ∀ x : Val, typeOf w heap' (x.move f) = (typeOf w heap x).move f id)
      (base : Nat) (l : Layout) (v : Val) (c : Cells) :
      encode w heap' base l (v.move f) (c.move f) = (encode w heap base l v c).move f (Cells.move f) := by
    cases l with
    | bits t width =>
      cases v with
      | bits =>
        simp only [Val.move, encode]
        split
        · exact Cells.store_move f c _ _ _
        · rfl
      | pointer _ a x =>
        simp only [Val.move, encode]
        split
        · rfl
        rw [Cells.store_move]
        apply Result.bind_move
        intro c
        exact Cells.markAddress_move f c base (a,x)
      | _ => rfl
    | ref =>
      simp only [encode, containsAddress_move]
      split
      · rfl
      split
      · exact congrArg Result.ok (Cells.setRef_move f c base (some v))
      · rfl
    | struct_ _ offs fs =>
      cases v with
      | struct_ _ vs =>
        simp only [encode, Val.move, Val.moveList_eq_map]
        exact encodeFields_move ht base offs fs vs c
      | _ => rfl
    | union size types ms =>
      simp only [encode, ht]
      apply Result.bind_move
      intro t
      exact encodeMember_move ht base size t v 0 types ms c
  termination_by structural l

  theorem encodeFields_move (ht : ∀ x : Val, typeOf w heap' (x.move f) = (typeOf w heap x).move f id)
      (base : Nat) (offsets : List Nat) (fs : List Layout) (vs : List Val) (c : Cells) :
      encodeFields w heap' base offsets fs (vs.map (Val.move f)) (c.move f) =
        (encodeFields w heap base offsets fs vs c).move f (Cells.move f) := by
    cases fs with
    | nil => rfl
    | cons l fs =>
      cases offsets with
      | nil => rfl
      | cons off offs =>
        cases vs with
        | nil =>
          simp only [List.map_nil, encodeFields]
          cases l <;> first
            | exact encodeFields_move ht base offs fs [] c
            | simpa only [← Cells.setRef_move, Option.map_none, List.map_nil] using
                encodeFields_move ht base offs fs [] (c.setRef (base+off) none)
        | cons v vs =>
          simp only [List.map_cons, encodeFields, encode_move ht (base+off) l v c]
          apply Result.bind_move
          intro c
          exact encodeFields_move ht base offs fs vs c
  termination_by structural fs

  theorem encodeMember_move (ht : ∀ x : Val, typeOf w heap' (x.move f) = (typeOf w heap x).move f id)
      (base size : Nat) (t : JType) (v : Val) (j : Nat)
      (types : List JType) (ms : List Layout) (c : Cells) :
      encodeMember w heap' base size t (v.move f) j types ms (c.move f) =
        (encodeMember w heap base size t v j types ms c).move f (Cells.move f) := by
    cases ms with
    | nil => rfl
    | cons l ms =>
      cases types with
      | nil => rfl
      | cons m types =>
        rw [encodeMember, encodeMember]
        split
        · rw [encode_move ht base l v c]
          apply Result.bind_move
          intro c
          simp only [writeLE_move, Result.move_pure]
        · exact encodeMember_move ht base size t v (j+1) types ms c
  termination_by structural ms
end

end

theorem Placement.Good.encode {p : Placement} {w : World} {heap : Heap} (hp : p.Good w) (hn : p.n ≤ heap.size)
    (base : Nat) (l : Layout) (v : Val) (c : Cells) :
    J2L.encode w (p.heap heap) base l (v.move p.addr) (c.move p.addr) =
      (J2L.encode w heap base l v c).move p.addr (Cells.move p.addr) :=
  encode_move p.addr (hp.typeOf hn) base l v c

end J2L
