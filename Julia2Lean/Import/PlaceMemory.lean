import Julia2Lean.Import.PlaceRegions

/-!
# Moving memory objects and references

The owner of a memory object moves with it. Element strides, indices and byte
positions within that owner are unchanged.
-/

namespace J2L

variable (f : Nat → Nat)

theorem MemoryData.layout_move (md : MemoryData) (a : Nat) :
    (md.move f).layout (f a) = (md.layout a).map (fun (b, n) => (f b, n)) := by
  simp only [layout, move]
  cases md.owner <;> cases md.storage <;> first | rfl | rename_i n _; cases n <;> rfl

theorem refPointer_move (md : MemoryData) (a i : Nat) :
    refPointer (md.move f) (f a) i = (refPointer md a i).move f := by
  unfold refPointer
  rw [MemoryData.layout_move]
  cases md.layout a <;> rfl

@[simp] theorem Result.move_layoutWord (info : DataTypeInfo) (k : Nat) :
    (layoutWord info k).move f id = layoutWord info k := by
  unfold layoutWord
  split <;> first | rfl | split <;> rfl

theorem int64Arg_move (w : World) (op : String) (v : Val) :
    int64Arg w op (v.move f) = (int64Arg w op v).move f id := by
  cases v <;> first | exact typeError_move f id w op (.dt w.wk.int64 []) _ "" | skip
  rename_i ty n b
  have h := typeError_move f (@id Int) w op (.dt w.wk.int64 []) (.bits ty n b) ""
  simp only [Val.move, int64Arg] at *
  split <;> first | exact h | split <;> first | rfl | exact h

theorem boolArg_move (w : World) (op : String) (v : Val) :
    boolArg w op (v.move f) = (boolArg w op v).move f id := by
  unfold boolArg
  rw [asBool_move]
  split
  · rfl
  · exact typeError_move f id w op _ v ""

namespace Placement.Good

variable {p : Placement} {w : World} {heap : Heap} (hp : p.Good w) (hn : p.n ≤ heap.size)

include hp

theorem refIndex (md : MemoryData) (a : Nat) (v : Val) :
    J2L.refIndex (md.move p.addr) (p.addr a) (v.move p.addr) =
      (J2L.refIndex md a v).move p.addr id := by
  unfold J2L.refIndex
  rw [MemoryData.layout_move]
  cases md.layout a with
  | none =>
    cases v <;> try rfl
    simp only [Option.map_none, Val.move]
    split <;> first | contradiction | rfl
  | some bs =>
    obtain ⟨b, n⟩ := bs
    cases v <;> try rfl
    rename_i alloc off
    cases alloc <;> try rfl
    simp only [Option.map_some, Val.move, Allocation.move, bne_iff_ne, ne_eq, hp.injective.eq_iff]
    split <;> first | rfl | split <;> rfl

include hn

theorem memoryObject (a : Nat) :
    J2L.memoryObject (p.heap heap) (p.addr a) =
      (J2L.memoryObject heap a).map (fun (o, m) => (o.move p.addr, m.move p.addr)) := by
  unfold J2L.memoryObject
  rw [hp.getElem? hn]
  cases heap[a]? with
  | none => rfl
  | some o =>
    cases o
    simp only [Option.map_some, HeapObject.move]
    rename_i ty fields mem unexported
    cases mem with
    | none => rfl
    | some m =>
      simp only [Option.map_some, Option.bind_some, MemoryData.move]
      cases ho : m.owner with
      | none => simp only [Option.map_none, Option.map_some, MemoryData.move, ho]
      | some b =>
        simp only [Option.map_some, hp.getElem? hn]
        cases heap[b]? with
        | none => rfl
        | some ob =>
          simp only [Option.map_some, Option.bind_some, HeapObject.move]
          cases ob.memory <;> simp only [Option.map_some, Option.map_none, MemoryData.move, ho]

omit hp hn in
private theorem modify_eq (h : Heap) (a : Nat) (g : HeapObject → HeapObject) :
    h.modify a g = match h[a]? with | some o => h.setIfInBounds a (g o) | none => h := by
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_modify]
  by_cases ha : a < h.size
  · rw [Array.getElem?_eq_getElem ha, Array.getElem?_setIfInBounds, ite_eq_left ha]
    split
    · subst i; rw [Array.getElem?_eq_getElem ha]; rfl
    · rfl
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt ha)]
    split
    · subst i; rw [Array.getElem?_eq_none (Nat.le_of_not_lt ha)]; rfl
    · rfl

theorem modify (a : Nat) {g g' : HeapObject → HeapObject}
    (hg : ∀ o, g' (o.move p.addr) = (g o).move p.addr) :
    (p.heap heap).modify (p.addr a) g' = p.heap (heap.modify a g) := by
  rw [modify_eq, modify_eq, hp.getElem? hn]
  cases heap[a]? <;> simp only [Option.map_some, Option.map_none, hg, hp.setIfInBounds hn]

theorem setMemory (a : Nat) (m : MemoryData) :
    J2L.setMemory (p.heap heap) (p.addr a) (m.move p.addr) =
      (J2L.setMemory heap a m).move p.addr p.heap := by
  cases hr : m.readOnly <;> simp only [J2L.setMemory, MemoryData.move, hr, Bool.false_eq_true,
    ↓reduceIte, Result.move_gap]
  cases ho : m.owner <;> simp only [Option.map_none, Option.map_some, Result.move_ok] <;>
    apply congrArg Result.ok <;> apply hp.modify hn <;> intro o
  · simp only [HeapObject.move, MemoryData.move, ho, hr, Option.map_some, Option.map_none]
  · simp only [HeapObject.move]; cases o.memory <;> rfl

end Placement.Good

theorem setMemory_size {heap heap' : Heap} {a : Nat} {m : MemoryData}
    (he : setMemory heap a m = .ok heap') : heap.size ≤ heap'.size := by
  unfold setMemory at he
  split at he
  · contradiction
  split at he <;> cases he <;> simp

@[simp] theorem Result.move_memoryParts (w : World) (t : JType) :
    (memoryParts w t).move f id = memoryParts w t := by
  unfold memoryParts
  split <;> first | rfl | split <;> rfl

@[simp] theorem Result.move_dataTypeFlags (info : DataTypeInfo) :
    (dataTypeFlags info).move f id = dataTypeFlags info := by
  unfold dataTypeFlags
  split <;> rfl

theorem Result.move_memoryStorage (w : World) (t : JType) :
    (memoryStorage w t).move f id = memoryStorage w t := by
  unfold memoryStorage
  rw [move_bind, move_memoryParts]
  congr 1
  apply funext
  rintro ⟨_, elem⟩
  dsimp only
  simp only [move_bind, move_typeInfo, move_layoutWord, move_dataTypeFlags]
  congr 1
  funext info
  congr 1
  funext size
  congr 1
  funext lflags
  congr 1
  funext flags
  split
  · rfl
  split
  · rfl
  split
  · split
    · rename_i ms
      rw [move_bind]
      congr 1
      let k := fun m => if size == 0 then pure (Layout.struct_ m [] []) else layoutOf w 64 m
      have hk (m : JType) : k (id m) = (k m).move f id := by
        unfold k
        split <;> first | rfl | exact (move_layoutOf f w _ _).symm
      simpa only [List.map_id_fun, id_eq] using (mapM_move (k := k) (k' := k) hk ms).symm
    · rfl
  · split
    · rfl
    rw [move_bind, move_layoutOf]
    rfl

private theorem raise_bind {α β : Type} (w : World) (n : Nat) (vs : List Val) (k : α → Result β) :
    (raise w n vs >>= k) = raise w n vs := by
  unfold raise
  cases exceptionVal w n vs <;> rfl

private theorem typeError_bind {α β : Type} (w : World) (op : String) (t : JType) (v : Val)
    (k : α → Result β) : (typeError w op t v >>= k) = typeError w op t v := by
  unfold typeError
  cases symbolId w op <;> try rfl
  exact raise_bind w _ _ k

private theorem typeError_bind_move {α β : Type} (g : β → β) (w : World) (op : String) (t : JType)
    (v : Val) (k k' : α → Result β) :
    (typeError w op t (v.move f) >>= k') = (typeError w op t v >>= k).move f g := by
  rw [typeError_bind, typeError_bind, typeError_move f g]

private theorem move_ite {α : Type} {f : Nat → Nat} {g : α → α} {P : Prop} [Decidable P]
    {x y x' y' : Result α} (hx : x' = x.move f g) (hy : y' = y.move f g) :
    (if P then x' else y') = (if P then x else y).move f g := by
  rw [apply_ite (Result.move f g), hx, hy]

theorem emptyAccess_move {α β : Type} (g : α → β) (w : World) (op : String) (a : Nat) (checked : Bool) :
    emptyAccess w op (f a) checked = (emptyAccess w op a checked).move f g := by
  unfold emptyAccess
  split
  · exact boundsError_move f g w (.obj a) (intVal w 1)
  · rfl

private theorem move_undef (w : World) :
    raise w w.wk.undefRefError [] = (raise w w.wk.undefRefError []).move f (Val.move f) :=
  raise_move f (Val.move f) w _ []

theorem loadElement_move (w : World) (r : Region) (ha : r.cfg.addressChoice = none)
    (base : Nat) (l : Layout) :
    loadElement w (r.move f) base l = (loadElement w r base l).move f (Val.move f) := by
  unfold loadElement
  dsimp only
  cases refOffsets l <;> dsimp only
  case' cons =>
    rw [Region.reference_move f r ha]
    apply Result.bind_move
    intro v
    simp only [Option.isNone_map]
    split
    · exact move_undef f w
  all_goals
    rw [decode_move f w r ha]
    apply Result.bind_move
    rintro (_ | v)
    · exact move_undef f w
    · rfl

theorem readElement_move (w : World) {cfg : Config} (ha : cfg.addressChoice = none)
    (hu : cfg.uninitializedByte = none) (elem : JType) (a : Nat) (md : MemoryData) (i : Nat) :
    readElement w cfg elem (f a) (md.move f) i = (readElement w cfg elem a md i).move f (Val.move f) := by
  have h : (memoryRegion cfg a md).cfg.addressChoice = none := ha
  simp only [readElement, memoryRegion_move f hu, show (md.move f).storage = md.storage from rfl,
    show (md.move f).length = md.length from rfl]
  cases md.storage with
  | boxed =>
    rw [Region.reference_move f _ h]
    apply Result.bind_move
    rintro (_ | v)
    · exact move_undef f w
    · rfl
  | inline n l =>
    cases n
    · rfl
    · exact loadElement_move f w _ h _ _
  | union n ts ls =>
    simp only [Region.loadByte_move f _ h]
    apply Result.bind_move
    intro sel
    simp only [id_eq]
    split
    · split
      · rfl
      · exact loadElement_move f w _ h _ _
    · rfl

theorem elementAssigned_move {cfg : Config} (ha : cfg.addressChoice = none) (hu : cfg.uninitializedByte = none)
    (a : Nat) (md : MemoryData) (i : Nat) :
    elementAssigned cfg (f a) (md.move f) i = (elementAssigned cfg a md i).move f id := by
  have h : (memoryRegion cfg a md).cfg.addressChoice = none := ha
  simp only [elementAssigned, memoryRegion_move f hu, show (md.move f).storage = md.storage from rfl]
  cases md.storage <;> dsimp only
  case union => rfl
  case' inline n l => cases refOffsets l <;> try rfl
  all_goals
    simp only [Region.reference_move f _ h]
    apply Result.bind_move
    rintro (_ | v) <;> rfl

private theorem pure_bind {α β : Type} (x : α) (k : α → Result β) : (pure x >>= k) = k x := rfl

private theorem gap_bind {α β : Type} (s : String) (k : α → Result β) :
    (Result.gap s >>= k) = .gap s := rfl

private theorem bind_checked_move {α : Type} {g : α → α} {w : World} {op : String}
    {k k' : Bool → Result α} (rest : List Val) (hk : ∀ b, k' b = (k b).move f g) :
    (match rest.map (Val.move f) with
      | [] => pure true >>= k'
      | [bc] => boolArg w op bc >>= k'
      | _ => .gap "memoryrefnew arity") =
    (match rest with
      | [] => pure true >>= k
      | [bc] => boolArg w op bc >>= k
      | _ => Result.gap "memoryrefnew arity").move f g := by
  rcases rest with _ | ⟨bc, _ | rest⟩
  · exact hk true
  · simp only [List.map_cons, List.map_nil, boolArg_move]
    exact Result.bind_move hk
  · rfl

namespace Placement.Good

variable {p : Placement} {w : World} {heap : Heap} (hp : p.Good w) (hn : p.n ≤ heap.size)

include hp hn

theorem refTarget (op : String) (ref : Val) :
    J2L.refTarget w (p.heap heap) op (ref.move p.addr) =
      (J2L.refTarget w heap op ref).move p.addr (fun (t, a, m, i) => (t, p.addr a, m.move p.addr, i)) := by
  have err := typeError_move p.addr
    (fun ((t, a, m, i) : JType × Nat × MemoryData × Nat) => (t, p.addr a, m.move p.addr, i))
    w op (typeNameWrapper w w.wk.genericMemoryRef) ref ""
  cases ref <;> try exact err
  rename_i t vs
  cases t <;> try exact err
  cases vs <;> try exact err
  rename_i ptr vs
  cases vs <;> try exact err
  rename_i mem vs
  cases mem <;> try exact err
  cases vs <;> try exact err
  rename_i a
  simp only [J2L.refTarget, Val.move, Val.moveList_eq_map, List.map_cons, List.map_nil] at err ⊢
  split
  · exact err
  rw [hp.memoryObject hn]
  cases J2L.memoryObject heap a with
  | none => rfl
  | some pair =>
    obtain ⟨o, md⟩ := pair
    simp only [Option.map_some, hp.refIndex]
    apply Result.bind_move
    intro i
    rfl

theorem memoryRefNew (cfg : Config) (args : List Val) :
    J2L.memoryRefNew w (p.heap heap) cfg (args.map (Val.move p.addr)) =
      (J2L.memoryRefNew w heap cfg args).move p.addr (Val.move p.addr) := by
  rcases args with _ | ⟨m, _ | ⟨i, rest⟩⟩
  · rfl
  · cases m <;> try exact typeError_move p.addr (Val.move p.addr) w "memoryrefnew" _ _ ""
    rename_i a
    simp only [J2L.memoryRefNew, List.map_cons, List.map_nil, Val.move, hp.memoryObject hn]
    cases J2L.memoryObject heap a with
    | none => exact typeError_move p.addr (Val.move p.addr) w "memoryrefnew" _ (.obj a) ""
    | some pair =>
      obtain ⟨o, md⟩ := pair
      simp only [Option.map_some, show (o.move p.addr).ty = o.ty from rfl, refPointer_move, ptrVal_move]
      cases o.ty <;> rfl
  simp only [J2L.memoryRefNew, List.map_cons, int64Arg_move]
  apply Result.bind_move
  intro idx
  apply bind_checked_move p.addr (w := w) (op := "memoryrefnew") rest
  intro checked
  have err := typeError_move p.addr (Val.move p.addr) w "memoryrefnew"
    (typeNameWrapper w w.wk.genericMemoryRef) m ""
  have out := boundsError_move p.addr (Val.move p.addr) w m i
  cases m <;> try exact err
  case obj a =>
    simp only [Val.move, hp.memoryObject hn] at err out ⊢
    cases J2L.memoryObject heap a with
    | none => exact err
    | some pair =>
      obtain ⟨o, md⟩ := pair
      simp only [Option.map_some, show (o.move p.addr).ty = o.ty from rfl, refPointer_move, ptrVal_move,
        show (md.move p.addr).length = md.length from rfl, id_eq]
      split
      · split <;> first | exact out | rfl
      · cases o.ty <;> rfl
  rename_i t vs
  cases t <;> try exact err
  cases vs <;> try exact err
  rename_i ptr vs
  cases vs <;> try exact err
  rename_i mem vs
  cases mem <;> try exact err
  cases vs <;> try exact err
  rename_i a
  simp only [Val.move, Val.moveList_eq_map, List.map_cons, List.map_nil, id_eq, hp.memoryObject hn] at err out ⊢
  split
  · exact err
  cases J2L.memoryObject heap a with
  | none => rfl
  | some pair =>
    obtain ⟨o, md⟩ := pair
    simp only [Option.map_some, hp.refIndex, refPointer_move, ptrVal_move,
      show (md.move p.addr).length = md.length from rfl]
    apply Result.bind_move
    intro j
    simp only [id_eq]
    split
    · split <;> first | exact out | rfl
    · rfl

theorem memoryRefOffset (ref : Val) :
    J2L.memoryRefOffset w (p.heap heap) (ref.move p.addr) =
      (J2L.memoryRefOffset w heap ref).move p.addr (Val.move p.addr) := by
  unfold J2L.memoryRefOffset
  rw [hp.refTarget hn]
  apply Result.bind_move
  rintro ⟨_, _, _, _⟩
  rfl

theorem memoryNew (cfg : Config) (t n : Val) :
    J2L.memoryNew w (p.heap heap) cfg (t.move p.addr) (n.move p.addr) =
      (J2L.memoryNew w heap cfg t n).move p.addr (fun (v, h) => (v.move p.addr, p.heap h)) := by
  simp only [J2L.memoryNew, outOfMemory, containsAddress_move, typeError_bind, pure_bind]
  apply move_ite
  · rfl
  cases t <;> try exact typeError_move p.addr _ w _ _ _ ""
  rename_i ty
  cases ty <;> try exact typeError_move p.addr _ w _ _ _ ""
  rename_i k ps
  simp only [show (Val.type_ (.dt k ps)).move p.addr = .type_ (.dt k ps) from rfl]
  apply move_ite
  case hy => exact typeError_move p.addr _ w _ _ (.type_ (.dt k ps)) ""
  cases n <;> try exact typeError_move p.addr _ w _ _ _ ""
  rename_i t d b
  simp only [Val.move]
  split <;> try exact typeError_move p.addr _ w _ _ (.bits t d b) ""
  apply move_ite
  case hy => exact typeError_move p.addr _ w _ _ (.bits t d b) ""
  simp only [Result.move_bind, Result.move_typeInfo]
  congr 1
  funext info
  split
  · rfl
  rw [Result.move_bind, Result.move_memoryStorage]
  congr 1
  funext pair
  obtain ⟨storage, zeroinit⟩ := pair
  dsimp only
  apply move_ite
  case' hy =>
    apply move_ite
    · exact raise_move p.addr _ w _ [stringVal _]
    apply move_ite
    · split
      · rfl
      split
      · exact raise_move p.addr _ w _ []
      · rfl
  all_goals
    rw [Result.move_ok, hp.push hn, ← addr_size hn]
    simp [HeapObject.move, Val.move, ptrVal, Pointer.val, Pointer.object, Allocation.move]
    rfl

theorem memoryAccess (cfg : Config) (op : String) (loading writing : Bool) (ref order bc : Val) :
    J2L.memoryAccess w (p.heap heap) cfg op loading writing (ref.move p.addr) (order.move p.addr) (bc.move p.addr) =
      (J2L.memoryAccess w heap cfg op loading writing ref order bc).move p.addr
        (fun (t, a, m, i, b, k) => (t, p.addr a, m.move p.addr, i, b, k)) := by
  unfold J2L.memoryAccess
  rw [hp.refTarget hn]
  apply Result.bind_move
  rintro ⟨rt, a, md, i⟩
  cases order <;> try exact typeError_bind_move p.addr _ w op _ _ _ _
  rename_i s
  simp only [Val.move, Result.move_bind, Result.move_pure, id_eq, boolArg_move, Result.move_memoryParts]
  have h := atomicOrder_move p.addr w cfg op loading writing (.sym s)
  simp only [Val.move] at h
  simp only [apply_ite (Result.move p.addr _), Result.move_bind, ← h, Result.move_atomicError,
    Result.move_pure, Result.move_gap]

theorem memoryDualAccess (cfg : Config) (op : String) (ref success failure bc : Val) :
    J2L.memoryDualAccess w (p.heap heap) cfg op (ref.move p.addr) (success.move p.addr)
      (failure.move p.addr) (bc.move p.addr) =
      (J2L.memoryDualAccess w heap cfg op ref success failure bc).move p.addr
        (fun (t, a, m, i, b, k) => (t, p.addr a, m.move p.addr, i, b, k)) := by
  unfold J2L.memoryDualAccess
  rw [hp.refTarget hn]
  apply Result.bind_move
  rintro ⟨rt, a, md, i⟩
  cases success <;> try exact typeError_bind_move p.addr _ w op _ _ _ _
  rename_i s
  simp only [Val.move, Result.move_bind, Result.move_pure, id_eq]
  congr 1
  funext s'
  cases failure <;> try exact typeError_bind_move p.addr _ w op _ _ _ _
  rename_i t
  simp only [Val.move, Result.move_bind, Result.move_pure, id_eq, boolArg_move, Result.move_memoryParts]
  have hs := atomicOrder_move p.addr w cfg op true true (.sym s)
  have ht := atomicOrder_move p.addr w cfg op true false (.sym t)
  simp only [Val.move] at hs ht
  simp only [apply_ite (Result.move p.addr _), Result.move_bind, ← hs, ← ht, Result.move_atomicError,
    Result.move_pure, Result.move_gap]

theorem writeElement (op : String) (elem : JType) (a : Nat) (md : MemoryData) (i : Nat) (x : Val) :
    J2L.writeElement w (p.heap heap) op elem (p.addr a) (md.move p.addr) i (x.move p.addr) =
      (J2L.writeElement w heap op elem a md i x).move p.addr p.heap := by
  have save (storage : ElementStorage) (c : Cells) :
      J2L.setMemory (p.heap heap) (p.addr a) { md.move p.addr with
        storage, cells := c.move p.addr, zeroinit := storage.zeroAfterStore md.zeroinit } =
        (J2L.setMemory heap a { md with storage, cells := c, zeroinit := storage.zeroAfterStore md.zeroinit }).move p.addr p.heap :=
    hp.setMemory hn a { md with storage, cells := c, zeroinit := storage.zeroAfterStore md.zeroinit }
  simp only [J2L.writeElement, containsAddress_move, hp.isa hn]
  split
  · rfl
  apply Result.bind_move
  intro yes
  simp only [id_eq]
  split
  · exact typeError_move p.addr p.heap w op elem x ""
  simp only [show (md.move p.addr).storage = md.storage from rfl,
    show (md.move p.addr).cells = md.cells.move p.addr from rfl,
    show (md.move p.addr).zeroinit = md.zeroinit from rfl,
    show (md.move p.addr).length = md.length from rfl, hp.typeOf hn, pure_bind, gap_bind]
  cases md.storage with
  | boxed =>
    have h := Cells.setRef_move p.addr md.cells (8 * i) (some x)
    simp only [Option.map_some] at h
    simp only [h]
    exact save _ _
  | inline n l =>
    cases n
    · exact save _ _
    simp only [Cells.clearPadding_move, hp.encode hn]
    exact Result.bind_move (save _)
  | union n ts ls =>
    apply Result.bind_move
    intro t
    simp only [id_eq]
    split
    · split
      · split
        · rw [writeLE_move]; exact save _ _
        rw [Cells.clearPadding_move, hp.encode hn]
        apply Result.bind_move
        intro c
        rw [writeLE_move]
        exact save _ _
      · rfl
    · rfl

variable {cfg : Config} (hc : cfg.Plain)
include hc

theorem memoryRefGet (ref order bc : Val) :
    J2L.memoryRefGet w (p.heap heap) cfg (ref.move p.addr) (order.move p.addr) (bc.move p.addr) =
      (J2L.memoryRefGet w heap cfg ref order bc).move p.addr (Val.move p.addr) := by
  unfold J2L.memoryRefGet
  rw [hp.memoryAccess hn]
  apply Result.bind_move
  rintro ⟨elem, a, md, i, checked, _⟩
  simp only [show (md.move p.addr).length = md.length from rfl]
  split
  · exact emptyAccess_move p.addr _ w _ _ _
  · exact readElement_move p.addr w hc.addressChoice hc.uninitializedByte elem a md i

theorem memoryRefIsAssigned (ref order bc : Val) :
    J2L.memoryRefIsAssigned w (p.heap heap) cfg (ref.move p.addr) (order.move p.addr) (bc.move p.addr) =
      (J2L.memoryRefIsAssigned w heap cfg ref order bc).move p.addr (Val.move p.addr) := by
  unfold J2L.memoryRefIsAssigned
  rw [hp.memoryAccess hn]
  apply Result.bind_move
  rintro ⟨elem, a, md, i, checked, _⟩
  simp only [show (md.move p.addr).length = md.length from rfl]
  split
  · rfl
  rw [elementAssigned_move p.addr hc.addressChoice hc.uninitializedByte]
  apply Result.bind_move
  intro b
  rfl

omit hc in
theorem memoryRefSet (cfg : Config) (ref x order bc : Val) :
    J2L.memoryRefSet w (p.heap heap) cfg (ref.move p.addr) (x.move p.addr) (order.move p.addr) (bc.move p.addr) =
      (J2L.memoryRefSet w heap cfg ref x order bc).move p.addr (fun (v, h) => (v.move p.addr, p.heap h)) := by
  simp only [J2L.memoryRefSet, hp.memoryAccess hn]
  apply Result.bind_move
  rintro ⟨elem, a, md, i, checked, _⟩
  simp only [show (md.move p.addr).length = md.length from rfl]
  split
  · exact emptyAccess_move p.addr _ w _ _ _
  rw [hp.writeElement hn]
  apply Result.bind_move
  intro h
  rfl

theorem memoryElements (a start count : Nat) :
    J2L.memoryElements w (p.heap heap) cfg (p.addr a) start count =
      (J2L.memoryElements w heap cfg a start count).move p.addr (List.map (Val.move p.addr)) := by
  unfold J2L.memoryElements
  rw [hp.memoryObject hn]
  cases J2L.memoryObject heap a with
  | none => rfl
  | some pair =>
    obtain ⟨o, md⟩ := pair
    simp only [Option.map_some, show (o.move p.addr).ty = o.ty from rfl,
      show (md.move p.addr).length = md.length from rfl, Result.move_bind, Result.move_memoryParts]
    congr 1
    apply funext
    rintro ⟨kind, elem⟩
    split
    · rfl
    split
    · rfl
    simpa only [List.map_id] using Result.mapM_move (g := id)
      (k := fun j => readElement w cfg elem a md (start + j))
      (k' := fun j => readElement w cfg elem (p.addr a) (md.move p.addr) (start + j))
      (fun j => readElement_move p.addr w hc.addressChoice hc.uninitializedByte elem a md (start + j))
      (List.range count)

end Placement.Good

private theorem ok_cont {α β : Type} {r : Result α} {k : α → Result β} {x : β}
    (he : (r >>= k) = .ok x) : ∃ a, k a = .ok x := by
  cases r with
  | ok a => exact ⟨a, he⟩
  | _ => contradiction

private theorem raise_ne_ok {α : Type} {w : World} {n : Nat} {vs : List Val} {x : α}
    (he : raise w n vs = .ok x) : False := by
  unfold raise at he
  cases h : exceptionVal w n vs <;> rw [h] at he <;> contradiction

private theorem typeError_ne_ok {α : Type} {w : World} {op : String} {t : JType} {v : Val} {x : α}
    (he : typeError w op t v = .ok x) : False := by
  unfold typeError at he
  obtain ⟨_, he⟩ := ok_cont he
  exact raise_ne_ok he

theorem writeElement_size {w : World} {heap heap' : Heap} {op : String} {elem : JType}
    {a : Nat} {md : MemoryData} {i : Nat} {x : Val}
    (he : writeElement w heap op elem a md i x = .ok heap') : heap.size ≤ heap'.size := by
  simp only [writeElement, pure_bind, gap_bind] at he
  split at he
  · contradiction
  obtain ⟨_, he⟩ := ok_cont he
  split at he
  · exact False.elim (typeError_ne_ok he)
  split at he
  · exact setMemory_size he
  · exact setMemory_size he
  · obtain ⟨_, he⟩ := ok_cont he
    exact setMemory_size he
  · obtain ⟨_, he⟩ := ok_cont he
    split at he
    · split at he
      · split at he
        · exact setMemory_size he
        obtain ⟨_, he⟩ := ok_cont he
        exact setMemory_size he
      · contradiction
    · contradiction

theorem memoryNew_size {w : World} {heap heap' : Heap} {cfg : Config} {t n v : Val}
    (he : memoryNew w heap cfg t n = .ok (v, heap')) : heap.size ≤ heap'.size := by
  simp only [memoryNew, outOfMemory, typeError_bind, pure_bind] at he
  split at he
  · contradiction
  split at he <;> try exact False.elim (typeError_ne_ok he)
  split at he <;> try exact False.elim (typeError_ne_ok he)
  split at he <;> try exact False.elim (typeError_ne_ok he)
  split at he <;> try exact False.elim (typeError_ne_ok he)
  obtain ⟨info, he⟩ := ok_cont he
  split at he
  · contradiction
  obtain ⟨⟨storage, _⟩, he⟩ := ok_cont he
  dsimp only at he
  split at he
  · cases he; simp
  generalize (_ * storage.elsize + _) = nbytes at he
  generalize (if storage.elsize == 0 then _ else nbytes) = len at he
  split at he
  · exact False.elim (raise_ne_ok he)
  split at he
  · split at he
    · contradiction
    split at he
    · exact False.elim (raise_ne_ok he)
    · contradiction
  · cases he; simp

theorem memoryRefSet_size {w : World} {heap heap' : Heap} {cfg : Config} {ref x order bc v : Val}
    (he : memoryRefSet w heap cfg ref x order bc = .ok (v, heap')) : heap.size ≤ heap'.size := by
  unfold memoryRefSet at he
  obtain ⟨⟨elem, a, md, i, _, _⟩, he⟩ := ok_cont he
  dsimp only at he
  split at he
  · unfold emptyAccess boundsError at he
    split at he
    · exact False.elim (raise_ne_ok he)
    · contradiction
  cases hw : writeElement w heap "memoryrefset!" elem a md i x <;> rw [hw] at he <;> try contradiction
  cases he
  exact writeElement_size hw

end J2L
