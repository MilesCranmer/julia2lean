import Julia2Lean.Import.PlaceMemory
import Julia2Lean.Import.PlaceRegions
import Julia2Lean.Import.PlaceWorld

/-!
# Relocating pointer operations

A place keeps its layout and byte offset. References and pointer slots move with
its allocation, including in a temporary copy made by `memmove`.
-/

namespace J2L

variable {w : World} {heap : Heap} {p : Placement} {cfg : Config}

def Place.move (f : Nat → Nat) : Place → Place
  | .memory a md off => .memory (f a) (md.move f) off
  | .object a c os ls us off => .object (f a) (c.move f) os ls us off
  | .layout c off => .layout (c.move f) off

private theorem size_map {α β : Type} (f : α → β) (m : IdMap α) :
    (m.map f).size = m.size := by
  induction m <;> simp [IdMap.map, IdMap.size, *]

theorem bind_ok_of_eq {α β : Type} {r : Result α} {k : α → Result β} {b : β}
    (h : (r >>= k) = .ok b) : ∃ a, r = .ok a ∧ k a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | _ => contradiction

section
variable (f : Nat → Nat) (w : World)

theorem nativeArg_move (v : Val) : nativeArg w (v.move f) = (nativeArg w v).move f id := by
  cases v <;> first | rfl | simp only [nativeArg, Val.move]; split <;> rfl

theorem pointerArg_move (hc : cfg.Plain) (v : Val) :
    pointerArg w cfg (v.move f) = (pointerArg w cfg v).move f (Pointer.move f) := by
  cases v <;> first | rfl | simp only [pointerArg, Val.move]; split <;> first | rfl | exact hc.numberPointer f _

theorem pointerResult_move (hc : cfg.Plain) (ret : JType) (ptr : Pointer) :
    pointerResult w cfg ret (ptr.move f) = (pointerResult w cfg ret ptr).move f (Val.move f) := by
  unfold pointerResult
  simp only [hc.addressNumber, Pointer.val_move, apply_ite (Result.move f (Val.move f)),
    Result.move_ok, Val.move_nothingVal, Result.move_bind, Result.move_pure,
    Result.move_gap]
  cases ptr <;> rfl

theorem ptrArg_move (op : String) (v : Val) :
    ptrArg w op (v.move f) = (ptrArg w op v).move f (fun (t, ptr, pt) => (t, ptr.move f, pt)) := by
  have he := typeError_move f (fun (x : JType × Pointer × JType) => (x.1, x.2.1.move f, x.2.2))
    w op (typeNameWrapper w w.wk.ptr) v ""
  cases v <;> try exact he
  all_goals
    rename_i t _ _
    cases t <;> try exact he
    rename_i n ps
    cases ps <;> try exact he
    rename_i x xs
    cases x <;> try exact he
    cases xs <;> try exact he
    simp only [ptrArg, Val.move]
    split <;> first | contradiction | exact he | rfl | split <;> first | rfl | exact he

theorem pointerOffset_move (hc : cfg.Plain) (op : String) (subtract : Bool) (v o : Val) :
    pointerOffset w cfg op subtract (v.move f) (o.move f) =
      (pointerOffset w cfg op subtract v o).move f (Val.move f) := by
  unfold pointerOffset
  rw [ptrArg_move]
  apply Result.bind_move
  rintro ⟨_, ptr, pt⟩
  let shift := fun (q : Pointer) (off : Nat) => do
    let q' ← cfg.movePointer q (if subtract then -Int.ofNat off else Int.ofNat off)
    pure (q'.val pt)
  have hs (r : Result Nat) :
      (r.move f id >>= shift (ptr.move f)) = (r >>= shift ptr).move f (Val.move f) := by
    apply Result.bind_move
    intro n
    simp only [shift, id_eq, hc.movePointer]
    apply Result.bind_move
    intro q
    exact congrArg Result.ok (Pointer.val_move f q pt)
  have he := hs (typeError w op (.dt w.wk.uint64 []) o)
  rw [← typeError_move] at he
  cases o <;> try exact he
  simp only [Val.move]
  split <;> first | exact he | split <;> first | exact he | exact hs (.ok _)

theorem Place.region_move (hc : cfg.Plain) (pl : Place) :
    (pl.move f).region cfg = ((pl.region cfg).1.move f, (pl.region cfg).2) := by
  cases pl with
  | memory => simp only [Place.move, region, memoryRegion_move f hc.uninitializedByte]
  | object => simp only [Place.move, region, cellsRegion_move f hc.uninitializedByte]
  | layout c off =>
    have hz : cellsRegion cfg 0 (c.move f) = cellsRegion cfg (f 0) (c.move f) := by
      simp only [cellsRegion, Config.unwrittenByte, hc.uninitializedByte]
    simp only [Place.move, region, hz, cellsRegion_move f hc.uninitializedByte]

theorem Place.region_cfg (cfg : Config) (pl : Place) :
    (pl.region cfg).1.cfg = { cfg with localOnly := false, assumeMemory := false } := by
  cases pl <;> rfl

end

private theorem bind_moved {α β : Type} {f : Nat → Nat} {g : α → α} {h : β → β}
    {r r' : Result α} {k k' : α → Result β} (hr : r' = r.move f g)
    (hk : ∀ a, k' (g a) = (k a).move f h) : (r' >>= k') = (r >>= k).move f h := by
  rw [hr]
  exact Result.bind_move hk

private theorem bind_fixed {α β : Type} {f : Nat → Nat} {g : β → β} {r : Result α}
    {k k' : α → Result β} (hr : r.move f id = r)
    (hk : ∀ a, k' a = (k a).move f g) : (r >>= k') = (r >>= k).move f g := by
  rw [Result.move_bind, hr]
  exact congrArg (r >>= ·) (funext hk)

private theorem mapM_fixed {α β : Type} {f : Nat → Nat} {g : β → β}
    {k k' : α → Result β} {xs : List α} (hk : ∀ a, k' a = (k a).move f g) :
    xs.mapM k' = (xs.mapM k).move f (List.map g) := by
  simpa only [List.map_id] using Result.mapM_move (g := id) hk xs

theorem pointerStride_move (f : Nat → Nat) (w : World) (op : String) (ety : JType) :
    pointerStride w op ety = (pointerStride w op ety).move f id := by
  unfold pointerStride
  apply bind_fixed (Result.move_isConcrete f _ _)
  intro b
  split
  · simp
  split <;> simp only [Result.move_bind, Result.move_typeInfo, Result.move_layoutWord, Result.move_layoutOf,
    Result.move_errorResult, Result.move_pure, id_eq, apply_ite (Result.move f id)]

private theorem move_unionSize (f : Nat → Nat) (w : World) (ms : List JType) :
    (unionSize w ms).move f id = unionSize w ms := by
  unfold unionSize
  symm
  apply bind_fixed
  · rw [← List.map_id_fun (α := Option Nat)]
    symm
    apply mapM_fixed
    intro t
    split <;> simp only [Result.move_bind, Result.move_typeInfo, Result.move_layoutWord, Result.move_pure,
      id_eq, apply_ite (Result.move f id)]
  · intro xs
    rfl

namespace Placement.Good

variable (hp : p.Good w) (hn : p.n ≤ heap.size)

include hp hn

theorem sizeOf (x : Val) :
    J2L.sizeOf w (p.heap heap) (x.move p.addr) = (J2L.sizeOf w heap x).move p.addr id := by
  have eq (a : Nat) : J2L.typeOf w (p.heap heap) (.obj (p.addr a)) = J2L.typeOf w heap (.obj a) :=
    (hp.typeOf hn (.obj a)).trans (Result.move_typeOf _ _ _ _)
  cases x with
  | obj a =>
    simp only [J2L.sizeOf, Val.move, eq, hp.memoryObject hn]
    cases J2L.memoryObject heap a <;>
      simp only [Option.map_some, Option.map_none, Result.move_bind, Result.move_typeInfo,
        Result.move_typeOf, Result.move_layoutWord, Result.move_pure, Result.move_gap, id_eq,
        apply_ite (Result.move p.addr id)] <;> rfl
  | type_ t =>
    cases t <;> simp only [J2L.sizeOf, Val.move]
    all_goals
      repeat' first
        | simp only [Result.move_bind, Result.move_typeOf, Result.move_typeInfo, Result.move_layoutWord,
            Result.move_errorResult, Result.move_gap, Result.move_pure, move_unionSize,
            id_eq, apply_ite (Result.move p.addr id)]
        | congr 1; funext a
        | split
    all_goals rfl
  | builtin =>
    simp only [J2L.sizeOf, Val.move, J2L.typeOf]
    split <;> simp only [Result.move_bind, Result.move_ok, Result.move_gap, Result.move_pure,
      Result.move_typeInfo, Result.move_layoutWord, id_eq, apply_ite (Result.move p.addr id)]
  | _ =>
    simp only [J2L.sizeOf, Val.move, Val.moveList_eq_map, List.length_map, J2L.typeOf,
      Result.move_bind, Result.move_ok, Result.move_gap, Result.move_pure, Result.move_typeInfo,
      Result.move_layoutWord, id_eq, apply_ite (Result.move p.addr id)]

private theorem encode_fields (c : Cells) (xs : List ((Nat × Layout) × Option Val)) :
    (xs.map (Prod.map id (Option.map (Val.move p.addr)))).foldlM (init := c.move p.addr)
        (fun c ((fo, l), v) => match v with
          | some v => J2L.encode w (p.heap heap) fo l v c
          | none => pure c) =
      (xs.foldlM (init := c) (fun c ((fo, l), v) => match v with
          | some v => J2L.encode w heap fo l v c
          | none => pure c)).move p.addr (Cells.move p.addr) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨fo, l⟩, v⟩ := x
    cases v with
    | none => exact ih c
    | some v =>
      simp only [List.map_cons, List.foldlM_cons, Prod.map, id_eq, Option.map_some, hp.encode hn]
      exact Result.bind_move ih

theorem objectPlace (a : Nat) (o : HeapObject) (off size : Nat) :
    J2L.objectPlace w (p.heap heap) (p.addr a) (o.move p.addr) off size =
      (J2L.objectPlace w heap a o off size).move p.addr (Place.move p.addr) := by
  unfold J2L.objectPlace
  simp only [HeapObject.move, Array.size_map, Array.toList_map, List.zip_map_right]
  apply bind_fixed (Result.move_layoutOf _ _ _ _)
  intro l
  cases l with
  | struct_ t os ls =>
    dsimp only
    split
    · rfl
    split
    · rfl
    apply bind_fixed (Result.move_typeInfo _ _ _)
    intro info
    apply bind_fixed (Result.move_layoutWord _ _ _)
    intro n
    split
    · rfl
    apply bind_moved (g := Cells.move p.addr)
    · exact hp.encode_fields hn {} _
    intro c
    simp only [List.map_map, Function.comp_def, Prod.map, Option.isNone_map, id_eq, Cells.move,
      apply_ite (Result.move p.addr (Place.move p.addr))]
    rfl
  | _ => rfl

omit hn in
private theorem pending_finalizers (hw : w.Closed) (a : Nat) :
    w.cGlobals.any (fun (s, b) => b == p.addr a && w.symbols[s]? == some "jl_gc_have_pending_finalizers") =
      w.cGlobals.any (fun (s, b) => b == a && w.symbols[s]? == some "jl_gc_have_pending_finalizers") := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  apply exists_congr
  rintro ⟨s, b⟩
  apply and_congr_right
  intro hm
  dsimp only
  rw [← hw.cGlobal hp hm, hp.injective.eq_iff, hw.cGlobal hp hm]

omit hp hn in
private theorem empty_typeOf (f : Nat → Nat) (w : World) (x : Val) :
    J2L.typeOf w #[] (x.move f) = (J2L.typeOf w #[] x).move f id := by
  rw [Result.move_typeOf]
  cases x with
  | obj => simp [Val.move, J2L.typeOf]
  | _ => rfl

theorem place (hw : w.Closed) (ptr : Pointer) (size : Nat) (atomic : Bool) :
    J2L.place w (p.heap heap) (ptr.move p.addr) size atomic =
      (J2L.place w heap ptr size atomic).move p.addr (Place.move p.addr) := by
  cases ptr with
  | raw => simp only [Pointer.move, J2L.place]; split <;> rfl
  | addr alloc off =>
    cases alloc with
    | session => rfl
    | layout i =>
      simp only [Pointer.move, Allocation.move, J2L.place]
      cases hd : w.dataTypes[i]? with
      | none => rfl
      | some d =>
        obtain ⟨t, info⟩ := d
        dsimp only
        cases hv : info.layout with
        | none => rfl
        | some v =>
          have h := Val.move_eq_of_no_object p.addr v (hw.layout (List.mem_of_getElem? hd) hv)
          cases v <;> try rfl
          dsimp only
          apply bind_fixed (Result.move_layoutOf _ _ _ _)
          intro l
          apply bind_moved (g := Cells.move p.addr)
          · rename_i lt fs
            have he := encode_move p.addr (empty_typeOf p.addr w) 0 l (.struct_ lt fs) {}
            rw [h] at he
            exact he
          intro c
          split <;> rfl
    | object a =>
      simp only [Pointer.move, Allocation.move, J2L.place, hp.memoryObject hn, hp.getElem? hn]
      cases J2L.memoryObject heap a with
      | some om =>
        obtain ⟨o, md⟩ := om
        simp only [Option.map_some, hp.pending_finalizers hw]
        split
        · rfl
        have he : (md.move p.addr).extent = md.extent := rfl
        have ht : (o.move p.addr).ty = o.ty := rfl
        rw [he, ht, apply_ite (Result.move p.addr (Place.move p.addr))]
        rfl
      | none =>
        cases heap[a]? with
        | none => rfl
        | some o =>
          have hm : (o.move p.addr).memory.isNone = o.memory.isNone := Option.isNone_map
          simp only [Option.map_none, Option.map_some, hm]
          split
          · exact hp.objectPlace hn _ _ _ _
          · rfl

theorem updatePlace (hc : cfg.Plain) (op : String) (pl : Place) (f g : Cells → Nat → Result Cells)
    (hf : ∀ c off, g (c.move p.addr) off = (f c off).move p.addr (Cells.move p.addr)) :
    J2L.updatePlace w (p.heap heap) cfg op (pl.move p.addr) g =
      (J2L.updatePlace w heap cfg op pl f).move p.addr p.heap := by
  cases pl with
  | layout => rfl
  | memory a md off =>
    simp only [Place.move, J2L.updatePlace, MemoryData.base_move, hp.getElem? hn]
    apply bind_moved (hf md.cells off)
    intro c
    have h (o : Option HeapObject) :
        ((o.map (HeapObject.move p.addr)).any fun x => typeEgal [] x.ty (.dt w.wk.string [])) =
          (o.any fun x => typeEgal [] x.ty (.dt w.wk.string [])) := by cases o <;> rfl
    simp only [h, Cells.move, size_map]
    split
    · rfl
    · exact hp.setMemory hn a { md with cells := c }
  | object a c os ls us off =>
    simp only [Place.move, J2L.updatePlace, hf]
    apply Result.bind_move
    intro c'
    apply bind_moved (g := List.map (Option.map (Val.move p.addr)))
    · apply mapM_fixed
      rintro ⟨⟨fo, l⟩, u⟩
      have hd := decode_move p.addr w (cellsRegion cfg a c') hc.addressChoice fo l
      rw [cellsRegion_move p.addr hc.uninitializedByte]
      cases u with
      | none => exact hd
      | some size =>
        dsimp only
        have hb : (c'.move p.addr).bytes = c'.bytes := rfl
        rw [hb]
        split <;> first | rfl | exact hd
    · intro vs
      apply congrArg Result.ok
      apply hp.modify hn
      intro o
      simp only [HeapObject.move, List.map_toArray]

theorem pointerRef (hc : cfg.Plain) (hw : w.Closed) (v i align : Val) (atomic : Bool) :
    J2L.pointerRef w (p.heap heap) cfg (v.move p.addr) (i.move p.addr) (align.move p.addr) atomic =
      (J2L.pointerRef w heap cfg v i align atomic).move p.addr (Val.move p.addr) := by
  unfold J2L.pointerRef
  simp only [ptrArg_move, int64Arg_move]
  apply Result.bind_move
  rintro ⟨ety, ptr, pt⟩
  apply Result.bind_move
  intro idx
  apply Result.bind_move
  intro _
  dsimp only [id_eq]
  split
  · rw [hc.movePointer]
    apply Result.bind_move
    intro q
    rw [hp.place hn hw]
    apply Result.bind_move
    intro pl
    have hr := Region.reference_move p.addr (pl.region cfg).1
      (by rw [Place.region_cfg]; exact hc.addressChoice) (pl.region cfg).2
    rw [← show ((pl.move p.addr).region cfg).1 = (pl.region cfg).1.move p.addr by
      rw [Place.region_move p.addr hc]] at hr
    cases pl with
    | layout => rfl
    | _ =>
      apply bind_moved hr
      intro x
      cases x <;> rfl
  · apply bind_moved (pointerStride_move p.addr _ _ _)
    rintro ⟨size, stride, l⟩
    dsimp only [id_eq]
    rw [hc.movePointer]
    apply Result.bind_move
    intro q
    rw [hp.place hn hw]
    apply Result.bind_move
    intro pl
    rw [Place.region_move p.addr hc]
    apply bind_moved (decode_move p.addr w (pl.region cfg).1
      (by rw [Place.region_cfg]; exact hc.addressChoice) _ _)
    intro x
    cases x <;> rfl

theorem pointerSet (hc : cfg.Plain) (hw : w.Closed) (v x i align : Val) (op : String) (atomic : Bool) :
    J2L.pointerSet w (p.heap heap) cfg (v.move p.addr) (x.move p.addr) (i.move p.addr)
        (align.move p.addr) op atomic =
      (J2L.pointerSet w heap cfg v x i align op atomic).move p.addr
        (fun (y, h) => (y.move p.addr, p.heap h)) := by
  unfold J2L.pointerSet
  simp only [ptrArg_move, int64Arg_move]
  apply Result.bind_move
  rintro ⟨ety, ptr, pt⟩
  apply Result.bind_move
  intro idx
  apply Result.bind_move
  intro _
  dsimp only [id_eq]
  split
  case' isFalse =>
    apply bind_moved (pointerStride_move p.addr _ _ _)
    rintro ⟨size, stride, l⟩
    dsimp only [id_eq]
    rw [hp.typeOf hn]
    apply Result.bind_move
    intro t
    dsimp only [id_eq]
    split
    · exact typeError_move _ _ _ _ _ _ _
  all_goals
    apply bind_fixed (by rfl)
    rintro ⟨stride, size, l⟩
    dsimp only
    rw [hc.movePointer]
    apply Result.bind_move
    intro q
    rw [hp.place hn hw]
    apply Result.bind_move
    intro pl
    have move : (pl.move p.addr).forStore size l = (pl.forStore size l).move p.addr := by cases pl <;> rfl
    rw [move]
    refine bind_moved (hp.updatePlace hn hc op (pl.forStore size l) _ _ ?_) ?_
    · intro c off
      rw [Cells.release_move]
      apply Result.bind_move
      intro c'
      exact hp.encode hn off l x (c'.clearPadding off size l)
    · intro h
      rfl

theorem moveBytes (hc : cfg.Plain) (hw : w.Closed) (dst src : Pointer) (n : Nat) :
    J2L.moveBytes w (p.heap heap) cfg (dst.move p.addr) (src.move p.addr) n =
      (J2L.moveBytes w heap cfg dst src n).move p.addr p.heap := by
  unfold J2L.moveBytes
  split
  · rfl
  rw [hp.place hn hw]
  apply Result.bind_move
  intro source
  simp only [Place.region_move p.addr hc, Region.move, Option.isSome_map]
  split
  · rfl
  rw [hp.place hn hw]
  apply Result.bind_move
  intro target
  simp only [Place.region_move p.addr hc, Region.move]
  rw [apply_ite (Result.move p.addr p.heap), Result.move_gap]
  congr 1
  apply hp.updatePlace hn hc
  intro c doff
  simp only [List.isEmpty_map]
  rw [apply_ite (Result.move p.addr (Cells.move p.addr)), Result.move_gap]
  congr 1
  rw [Cells.release_move]
  apply Result.bind_move
  intro c'
  rw [Result.move_pure]
  apply congrArg Result.ok
  simp only [List.foldl_map]
  have slots {g g' : Cells → Nat → Cells} {init init' : Cells} {ks : List Nat}
      (hi : init' = init.move p.addr) (hg : ∀ c k, g' (c.move p.addr) k = (g c k).move p.addr) :
      ks.foldl g' init' = (ks.foldl g init).move p.addr := by
    rw [hi]
    exact List.foldl_hom (Cells.move p.addr) hg
  apply slots
  · rfl
  · intro c k
    simp only [Cells.move, Option.isSome_map, apply_ite (IdMap.map _), IdMap.map_set]

end Placement.Good

theorem updatePlace_size {op : String} {pl : Place} {f : Cells → Nat → Result Cells} {heap' : Heap}
    (he : updatePlace w heap cfg op pl f = .ok heap') : heap.size ≤ heap'.size := by
  cases pl <;> simp only [updatePlace] at he
  · obtain ⟨c, _, hc⟩ := bind_ok_of_eq he
    split at hc
    · contradiction
    · exact setMemory_size hc
  · obtain ⟨c, _, hc⟩ := bind_ok_of_eq he
    obtain ⟨vs, _, hv⟩ := bind_ok_of_eq hc
    cases hv
    simp
  · contradiction

theorem pointerSet_size {v x i align y : Val} {op : String} {atomic : Bool} {heap' : Heap}
    (he : pointerSet w heap cfg v x i align op atomic = .ok (y, heap')) : heap.size ≤ heap'.size := by
  unfold pointerSet at he
  obtain ⟨⟨ety, ptr, pt⟩, _, ha⟩ := bind_ok_of_eq he
  obtain ⟨idx, _, hi⟩ := bind_ok_of_eq ha
  obtain ⟨_, _, h⟩ := bind_ok_of_eq hi
  dsimp only at h
  split at h
  case' isFalse =>
    obtain ⟨⟨size, stride, l⟩, _, hs⟩ := bind_ok_of_eq h
    obtain ⟨t, _, ht⟩ := bind_ok_of_eq hs
    split at ht
    · unfold typeError at ht
      obtain ⟨_, _, hr⟩ := bind_ok_of_eq ht
      unfold raise Result.bind at hr
      split at hr <;> contradiction
    clear h
    have h := ht
  all_goals
    obtain ⟨⟨_, _, _⟩, _, hq⟩ := bind_ok_of_eq h
    obtain ⟨q, _, hp⟩ := bind_ok_of_eq hq
    obtain ⟨pl, _, hu⟩ := bind_ok_of_eq hp
    obtain ⟨h', hh, hr⟩ := bind_ok_of_eq hu
    cases hr
    exact updatePlace_size hh

theorem moveBytes_size {dst src : Pointer} {n : Nat} {heap' : Heap}
    (he : moveBytes w heap cfg dst src n = .ok heap') : heap.size ≤ heap'.size := by
  unfold moveBytes at he
  split at he
  · cases he
    exact Nat.le_refl _
  obtain ⟨source, _, hs⟩ := bind_ok_of_eq he
  dsimp only at hs
  split at hs
  · contradiction
  obtain ⟨target, _, ht⟩ := bind_ok_of_eq hs
  have after_check {P : Prop} [Decidable P] {m : String} {r : Result Heap}
      (h : (if P then Result.gap m else r) = .ok heap') : r = .ok heap' := by
    split at h <;> first | contradiction | exact h
  exact updatePlace_size (after_check ht)

end J2L
