import Julia2Lean.Import.PlaceWorld
import Julia2Lean.Import.PlaceRegions

/-! Field and global access under a change of heap addresses. -/

namespace J2L

variable {p : Placement} {w : World} {heap : Heap} {cfg : Config}
variable (f : Nat → Nat)

private theorem bind_fixed {α β : Type} {f : Nat → Nat} {g : β → β} {r : Result α}
    {k k' : α → Result β} (hr : r.move f id = r) (hk : ∀ a, k' a = (k a).move f g) :
    (r >>= k') = (r >>= k).move f g := by
  rw [Result.move_bind, hr, show k' = fun a => (k a).move f g from funext hk]

theorem undefVar_move {α β : Type} (g : α → β) (w : World) (name : Nat) (scope : Val) :
    undefVar w name (scope.move f) = (undefVar w name scope).move f g := by
  unfold undefVar
  split
  · split
    · exact raise_move f g w w.wk.undefVarError [.sym name, uintVal w w.age, scope]
    split
    · exact raise_move f g w w.wk.undefVarError [.sym name, scope]
    · rfl
  · rfl

theorem lookup_moveBindings (bindings : List (Nat × Nat)) (g : Nat) :
    (moveBindings f bindings).lookup g = (bindings.lookup g).map f := by
  induction bindings with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨i, a⟩ := b
    simp only [moveBindings, List.map_cons, List.lookup_cons] at *
    split <;> first | rfl | exact ih

private theorem fields_move (o : HeapObject) (i : Nat) :
    ((o.move f).fields[i]?).bind id = ((o.fields[i]?).bind id).map (Val.move f) := by
  simp only [HeapObject.move, Array.getElem?_map]
  cases o.fields[i]? <;> rfl

theorem HeapObject.field_move (o : HeapObject) (i : Nat) :
    (o.move f).field i = (o.field i).move f (Option.map (Val.move f)) := by
  unfold HeapObject.field
  rw [fields_move, show (o.move f).unexported = o.unexported from rfl]
  split <;> rfl

theorem Result.move_importedFrom (w : World) (fuel g : Nat) :
    (importedFrom w fuel g).move f id = importedFrom w fuel g := by
  induction fuel generalizing g with
  | zero => rfl
  | succ fuel ih =>
    rw [importedFrom]
    repeat' first | rfl | exact ih _ | split

theorem Placement.Good.writtenGlobal? (hp : p.Good w) (hn : p.n ≤ heap.size)
    (bindings : List (Nat × Nat)) (g : Nat) :
    J2L.writtenGlobal? w (p.heap heap) (moveBindings p.addr bindings) g =
      (J2L.writtenGlobal? w heap bindings g).map (Val.move p.addr) := by
  unfold J2L.writtenGlobal?
  rw [lookup_moveBindings]
  cases bindings.lookup g <;> cases bindingValueIdx w <;> try rfl
  rename_i a i
  simp only [Option.map_some, hp.getElem? hn]
  cases heap[a]? with
  | none => rfl
  | some o =>
    simp only [Option.map_some, fields_move, show (o.move p.addr).unexported = o.unexported from rfl]
    split <;> rfl

theorem Placement.Good.getGlobalByName (hp : p.Good w) (hn : p.n ≤ heap.size) (hw : w.Closed)
    (bindings : List (Nat × Nat)) (mod name : Nat) :
    J2L.getGlobalByName w (p.heap heap) (moveBindings p.addr bindings) mod name =
      (J2L.getGlobalByName w heap bindings mod name).move p.addr (Val.move p.addr) := by
  unfold J2L.getGlobalByName
  dsimp only
  cases hg : w.globals.findEntry? (fun d => d.mod == mod && d.name == name) with
  | none => rfl
  | some pair =>
    obtain ⟨g, d⟩ := pair
    obtain ⟨_, _, value, _, _, _, _⟩ := d
    cases value with
    | some v => exact congrArg Result.ok (hw.findGlobalValue hp hg rfl).symm
    | none =>
      apply bind_fixed (Result.move_importedFrom ..)
      intro owner
      rw [hp.writtenGlobal? hn]
      cases J2L.writtenGlobal? w heap bindings owner with
      | some => rfl
      | none =>
        simp only [Option.map_none]
        split
        · rfl
        · exact undefVar_move p.addr (Val.move p.addr) w name (.module_ mod)

theorem Placement.Good.getBindingType (hp : p.Good w) (hw : w.Closed) (m key : Val) :
    J2L.getBindingType w (m.move p.addr) (key.move p.addr) =
      (J2L.getBindingType w m key).move p.addr (Val.move p.addr) := by
  cases m <;> first | exact typeError_move p.addr _ w "get_binding_type" (.dt w.wk.module_ []) _ "" | skip
  cases key <;> first | exact typeError_move p.addr _ w "get_binding_type" (.dt w.wk.symbol []) _ "" | skip
  simp only [J2L.getBindingType, Val.move]
  split <;> try rfl
  apply bind_fixed (Result.move_importedFrom ..)
  intro i
  cases hg : w.globals[i]? with
  | none => rfl
  | some d =>
    simp only [Option.bind_some]
    cases hb : d.binding with
    | none => rfl
    | some b =>
      dsimp only
      cases ha : activePartition w.age b.partitions with
      | none => rfl
      | some part =>
        simp only
        split <;> try rfl
        cases hv : part.restriction <;> try rfl
        exact congrArg Result.ok (hw.bindingRestriction hp hg hb ha hv).symm

theorem Placement.Good.moduleBound (hp : p.Good w) (hn : p.n ≤ heap.size)
    (bindings : List (Nat × Nat)) (cfg : Config) (m n : Nat) (imports : Bool) (order : AtomicOrder) :
    J2L.moduleBound w (p.heap heap) (moveBindings p.addr bindings) cfg m n imports order =
      (J2L.moduleBound w heap bindings cfg m n imports order).move p.addr id := by
  unfold J2L.moduleBound
  split
  · exact (Result.move_atomicError ..).symm
  split <;> try rfl
  simp only [apply_ite (Result.move p.addr id), Result.move_bind, Result.move_importedFrom,
    Result.move_pure, id_eq, hp.writtenGlobal? hn, Option.isSome_map]

theorem Placement.Good.isDefinedGlobal (hp : p.Good w) (hn : p.n ≤ heap.size)
    (bindings : List (Nat × Nat)) (cfg : Config) (m key : Val) (allowImport order : Option Val) :
    J2L.isDefinedGlobal w (p.heap heap) (moveBindings p.addr bindings) cfg (m.move p.addr)
      (key.move p.addr) (allowImport.map (Val.move p.addr)) (order.map (Val.move p.addr)) =
      (J2L.isDefinedGlobal w heap bindings cfg m key allowImport order).move p.addr id := by
  cases m <;> first | exact typeError_move p.addr id w "isdefined" (.dt w.wk.module_ []) _ "" | skip
  cases key <;> first | exact typeError_move p.addr id w "isdefined" (.dt w.wk.symbol []) _ "" | skip
  simp only [J2L.isDefinedGlobal, Val.move]
  cases allowImport <;> simp only [Option.map_none, Option.map_some, asBool_move]
  all_goals first
    | apply bind_fixed (Result.move_pure ..)
    | split <;> first
      | rw [typeError_move p.addr id]; apply Result.bind_move
      | apply bind_fixed (Result.move_pure ..)
  all_goals
    intro imports
    cases order with
    | none =>
      simp only [Option.map_none]
      apply bind_fixed (Result.move_pure ..)
      intro; exact hp.moduleBound hn ..
    | some o =>
      simp only [Option.map_some, atomicOrder_move]
      apply Result.bind_move
      intro; exact hp.moduleBound hn ..

theorem withBoundscheck_move (w : World) (b : Bool) (r : Result Val) :
    withBoundscheck w b (r.move f (Val.move f)) = (withBoundscheck w b r).move f (Val.move f) := by
  cases b <;> cases r <;> try rfl
  rename_i e
  cases e <;> try rfl
  rename_i t fields
  cases t <;> try rfl
  simp only [withBoundscheck, Result.move_thrown, Val.move]
  split <;> rfl

theorem Result.move_fieldNames (w : World) (t : JType) :
    (fieldNames w t).move f id = fieldNames w t := by
  unfold fieldNames
  repeat' first | rfl | exact Result.move_namedTupleNames .. | split

theorem namedField_move (w : World) (o : HeapObject) (name : String) :
    namedField w (o.move f) name = (namedField w o name).move f (Option.map (Val.move f)) := by
  unfold namedField
  apply bind_fixed (Result.move_fieldNames ..)
  intro ns
  split
  · exact HeapObject.field_move ..
  · rfl

theorem fieldIndex_move (w : World) (operation : String) (v : Val) (t : JType)
    (count : Nat) (key : Val) :
    fieldIndex w operation (v.move f) t count (key.move f) =
      (fieldIndex w operation v t count key).move f id := by
  let expected := JType.union [.dt w.wk.int64 [], .dt w.wk.symbol []]
  cases key <;> first | exact typeError_move f id w operation expected _ "" | skip
  · simp only [Val.move, fieldIndex]
    split
    · split
      · exact typeError_move f id w operation expected (.bits _ _ _) ""
      · split
        · exact raise_move f id w w.wk.boundsError [v, .bits _ _ _]
        · rfl
    · contradiction
    · exact typeError_move f id w operation expected (.bits _ _ _) ""
  · simp only [Val.move, fieldIndex]
    apply bind_fixed (Result.move_fieldNames ..)
    intro ns
    split
    · rfl
    · exact raise_move f id w w.wk.fieldError [.type_ t, .sym _]

private theorem pure_bind {α β : Type} (x : α) (k : α → Result β) : (pure x >>= k) = k x := rfl

theorem Result.move_checkFieldOrder (w : World) (cfg : Config) (op : String)
    (writing : Bool) (t : JType) (i : Nat) (order : AtomicOrder) :
    (checkFieldOrder w cfg op writing t i order).move f id =
      checkFieldOrder w cfg op writing t i order := by
  cases t <;> try rfl
  rename_i n ps
  simp only [checkFieldOrder, pure_bind]
  cases w.typenames[n]? with
  | none => rfl
  | some d =>
    simp only [Result.move_pure, Result.move_atomicError, apply_ite (Result.move f id), id_eq]

private theorem empty_load_move (hc : cfg.Plain) (a b base count : Nat) :
    (cellsRegion cfg b {}).load base count =
      ((cellsRegion cfg a {}).load base count).move f id := by
  have h : cellsRegion cfg b {} = (cellsRegion cfg a {}).move f := by
    rw [← cellsRegion_move f hc.uninitializedByte]
    simp only [cellsRegion, Cells.move, IdMap.map, Config.unwrittenByte, hc.uninitializedByte]
  rw [h, Region.load_move f _ hc.addressChoice]

private theorem move_allM {α : Type} {k : α → Result Bool} (h : ∀ x, (k x).move f id = k x)
    (xs : List α) : (xs.allM k).move f id = xs.allM k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.allM_cons, Result.move_bind, h, apply_ite (Result.move f id),
      Result.move_pure, id_eq, ih]

theorem Result.move_isBitsType (fuel : Nat) (w : World) (t : JType) (visiting : List JType) :
    (isBitsType fuel w t visiting).move f id = isBitsType fuel w t visiting := by
  induction fuel generalizing t visiting with
  | zero => rfl
  | succ fuel ih =>
    rw [isBitsType.eq_def]
    dsimp only
    symm
    apply bind_fixed (Result.move_isConcrete ..)
    intro concrete
    repeat' first
      | rfl
      | split
      | apply bind_fixed (Result.move_fieldTypes ..)
        intro xs
        exact (move_allM f (fun x => ih x _) xs).symm

theorem uninitializedField_move (hc : cfg.Plain) (fuel : Nat) (w : World) (a b k : Nat) (t : JType) :
    uninitializedField fuel w cfg b k t =
      (uninitializedField fuel w cfg a k t).move f (Option.map (Val.move f)) := by
  induction fuel generalizing t with
  | zero => rfl
  | succ fuel ih =>
    rw [uninitializedField.eq_def, uninitializedField.eq_def]
    dsimp only
    split
    · apply bind_fixed (move_allM f (fun x => Result.move_isBitsType f fuel w x []) _)
      intro; split <;> rfl
    split
    · rw [empty_load_move f hc a b]
      apply Result.bind_move
      intro; rfl
    apply bind_fixed (Result.move_isBitsType ..)
    intro
    split <;> try rfl
    apply bind_fixed (Result.move_fieldTypes ..)
    intro fs
    let get (addr : Nat) (ft : JType) : Result Val := do
      let some v ← uninitializedField fuel w cfg addr k ft | .gap "undefined reference inside an isbits field"
      pure v
    have hget (ft : JType) : get b ft = (get a ft).move f (Val.move f) := by
      unfold get
      rw [ih]
      apply Result.bind_move
      intro opt; cases opt <;> rfl
    have hm : fs.mapM (get b) = (fs.mapM (get a)).move f (List.map (Val.move f)) := by
      simpa only [List.map_id] using Result.mapM_move (g := id) (k' := get b) hget fs
    change (fs.mapM (get b) >>= _) = _
    rw [hm]
    apply Result.bind_move
    intro vs
    simp only [Result.move_pure, Option.map_some, Val.move, Val.moveList_eq_map]

theorem storedField_move (hc : cfg.Plain) (w : World) (a : Nat) (o : HeapObject) (i : Nat) :
    storedField w cfg (f a) (o.move f) i =
      (storedField w cfg a o i).move f (Option.map (Val.move f)) := by
  unfold storedField
  rw [HeapObject.field_move]
  apply Result.bind_move
  intro opt
  cases opt with
  | some => rfl
  | none =>
    simp only [Option.map_none]
    apply bind_fixed (Result.move_fieldTypes ..)
    intro fs
    split
    · exact uninitializedField_move f hc ..
    · rfl

theorem Placement.Good.fieldValue (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain)
    (v : Val) (t : JType) (i : Nat) :
    J2L.fieldValue w (p.heap heap) cfg (v.move p.addr) t i =
      (J2L.fieldValue w heap cfg v t i).move p.addr (Val.move p.addr) := by
  cases v with
  | struct_ _ fs =>
    simp only [Val.move, Val.moveList_eq_map, J2L.fieldValue, List.getElem?_map]
    cases fs[i]? with
    | some => rfl
    | none => exact raise_move p.addr _ w w.wk.undefRefError []
  | obj a =>
    simp only [Val.move, J2L.fieldValue, hp.getElem? hn]
    cases heap[a]? with
    | none => rfl
    | some o =>
      simp only [Option.map_some, storedField_move p.addr hc]
      apply Result.bind_move
      intro opt
      cases opt with
      | some => rfl
      | none => exact raise_move p.addr _ w w.wk.undefRefError []
  | type_ _ | typeName _ =>
    simp only [Val.move, J2L.fieldValue]
    repeat' first | rfl | exact (Result.move_checkedParameter ..).symm | split
  | tvar tv =>
    cases tv
    simp only [Val.move, J2L.fieldValue]
    split <;> rfl
  | _ => rfl

private theorem moved_module {f : Nat → Nat} {v : Val} {m : Nat} :
    v.move f = .module_ m ↔ v = .module_ m := by
  cases v <;> simp [Val.move]

theorem Placement.Good.getField (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain)
    (hw : w.Closed) (bindings : List (Nat × Nat)) (v key : Val) (order : AtomicOrder) :
    J2L.getField w (p.heap heap) (moveBindings p.addr bindings) cfg (v.move p.addr) (key.move p.addr) order =
      (J2L.getField w heap bindings cfg v key order).move p.addr (Val.move p.addr) := by
  unfold J2L.getField
  split
  · rename_i m he
    obtain rfl := moved_module.mp he
    cases key <;> first
      | exact hp.getGlobalByName hn hw bindings m _
      | exact typeError_move p.addr _ w "getfield" (.dt w.wk.symbol []) _ ""
  · rename_i h
    symm
    split
    · exact False.elim (h _ rfl)
    symm
    rw [hp.typeOf hn]
    apply Result.bind_move
    intro t
    apply bind_fixed (Result.move_fieldTypes ..)
    intro fields
    rw [fieldIndex_move]
    apply Result.bind_move
    intro i
    apply bind_fixed (Result.move_checkFieldOrder ..)
    intro
    exact hp.fieldValue hn hc ..

theorem Placement.Good.isDefined (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain)
    (bindings : List (Nat × Nat)) (v key : Val) (order : AtomicOrder) :
    J2L.isDefined w (p.heap heap) (moveBindings p.addr bindings) cfg (v.move p.addr) (key.move p.addr) order =
      (J2L.isDefined w heap bindings cfg v key order).move p.addr id := by
  unfold J2L.isDefined
  split
  · rename_i m he
    obtain rfl := moved_module.mp he
    cases key <;> first
      | exact hp.moduleBound hn bindings cfg m _ true order
      | exact typeError_move p.addr _ w "isdefined" (.dt w.wk.symbol []) _ ""
  · rename_i h
    symm
    split
    · exact False.elim (h _ rfl)
    symm
    rw [hp.typeOf hn]
    apply Result.bind_move
    intro t
    apply bind_fixed (Result.move_fieldTypes ..)
    intro fields
    extract_lets k' k
    have hk (idx : Option Nat) : k' idx = (k idx).move p.addr id := by
      cases idx with
      | none =>
        simp only [k', k, apply_ite (Result.move p.addr id), Result.move_pure,
          Result.move_atomicError, id_eq]
      | some i =>
        dsimp only [k', k, id_eq]
        apply bind_fixed (Result.move_checkFieldOrder ..)
        intro
        rw [hp.fieldValue hn hc]
        cases J2L.fieldValue w heap cfg v t i with
        | gap => simp only [Result.move_gap]; split <;> rfl
        | thrown e =>
          cases e <;> try rfl
          rename_i ty fs
          cases ty <;> try rfl
          simp only [Val.move, Result.move_thrown]
          split <;> rfl
        | _ => rfl
    have err (a : Val) :
        (typeError w "isdefined" (.dt w.wk.symbol []) (a.move p.addr) >>= k') =
          (typeError w "isdefined" (.dt w.wk.symbol []) a >>= k).move p.addr id := by
      rw [typeError_move p.addr id]
      exact Result.bind_move hk
    cases key <;> first | exact err _ | skip
    · simp only [Val.move]
      split
      · split
        · exact err (.bits _ _ _)
        · exact hk _
      · contradiction
      · exact err (.bits _ _ _)
    · simp only [Val.move]
      apply bind_fixed (Result.move_fieldNames ..)
      intro; exact hk _

theorem Placement.Good.computeSparams (hp : p.Good w) (hn : p.n ≤ heap.size) (args : List Val) :
    J2L.computeSparams w (p.heap heap) (args.map (Val.move p.addr)) =
      (J2L.computeSparams w heap args).move p.addr (Val.move p.addr) := by
  cases args with
  | nil => rfl
  | cons m rest =>
    rw [List.map_cons, J2L.computeSparams, J2L.computeSparams]
    extract_lets sig' obj' sig obj
    have hs (t : JType) : sig' t = (sig t).move p.addr (Val.move p.addr) := by
      unfold sig' sig
      rw [hp.matchSignature hn]
      apply Result.bind_move
      intro opt
      cases opt <;> simp only [Option.map_some, Option.map_none, Result.move_pure, Val.move,
        Val.moveList_eq_map, List.map_nil]
    have ho (o : HeapObject) : obj' (o.move p.addr) = (obj o).move p.addr (Val.move p.addr) := by
      unfold obj' obj
      rw [namedField_move]
      apply Result.bind_move
      intro opt
      cases opt with
      | none => rfl
      | some a => cases a <;> first | rfl | exact hs _
    have err (t : JType) (a : Val) :
        (typeError w "_compute_sparams" t (a.move p.addr) >>= obj') =
          (typeError w "_compute_sparams" t a >>= obj).move p.addr (Val.move p.addr) := by
      rw [typeError_move p.addr (HeapObject.move p.addr)]
      exact Result.bind_move ho
    split
    case' isFalse => split <;> try rfl
    all_goals
      apply bind_fixed (Result.move_pure ..)
      intro methodId
      cases m <;> first | exact err (.dt methodId []) _ | skip
      rename_i a
      simp only [Val.move, hp.getElem? hn]
      cases heap[a]? with
      | none => rfl
      | some o =>
        simp only [Option.map_some, show (o.move p.addr).ty = o.ty from rfl]
        split
        · split
          · exact ho o
          · exact err _ (.obj a)
        · exact err _ (.obj a)

theorem Placement.Good.writeField (hp : p.Good w) (hn : p.n ≤ heap.size) (cfg : Config)
    (v key x : Val) (order : AtomicOrder) :
    J2L.writeField w (p.heap heap) cfg .set (v.move p.addr) (key.move p.addr) (x.move p.addr) order =
      (J2L.writeField w heap cfg .set v key x order).move p.addr (BuiltinAction.place p) := by
  unfold J2L.writeField
  dsimp only
  split
  · rename_i m he
    obtain rfl := moved_module.mp he
    exact (Result.move_errorResult ..).symm
  · rename_i h
    symm
    split
    · exact False.elim (h _ rfl)
    symm
    rw [hp.typeOf hn]
    apply Result.bind_move
    intro t
    cases t <;> try rfl
    rename_i n ps
    simp only [pure_bind, id_eq]
    cases w.typenames[n]? with
    | none => rfl
    | some d =>
      dsimp only
      split <;> try rfl
      split
      · exact (Result.move_errorResult ..).symm
      cases v <;> try rfl
      rename_i a _
      simp only [Val.move, hp.getElem? hn]
      cases heap[a]? with
      | none => rfl
      | some o =>
        simp only [Option.map_some, show (o.move p.addr).fields.size = o.fields.size from Array.size_map]
        rw [show Val.obj (p.addr a) = (Val.obj a).move p.addr from rfl, fieldIndex_move]
        apply Result.bind_move
        intro i
        simp only [id_eq]
        split
        · repeat' first | rfl | exact (Result.move_errorResult ..).symm | split
        apply bind_fixed (Result.move_checkFieldOrder ..)
        intro
        apply bind_fixed (Result.move_fieldTypes ..)
        intro fs
        cases fs[i]? with
        | none => rfl
        | some ft =>
          dsimp only
          rw [hp.isa hn]
          apply Result.bind_move
          intro
          simp only [id_eq]
          split
          · exact typeError_move p.addr _ w _ _ _ _
          simp only [Result.move_pure, BuiltinAction.place, Array.set!, hp.setIfInBounds hn,
            HeapObject.move, Array.map_setIfInBounds, Option.map_some]

private theorem ok_bind {α β : Type} {r : Result α} {k : α → Result β} {v : β}
    (he : (r >>= k) = .ok v) : ∃ x, k x = .ok v := by
  cases r with
  | ok x => exact ⟨x, he⟩
  | _ => contradiction

private theorem error_ne_ok {α : Type} {w : World} {msg : String} {v : α}
    (he : errorResult w msg = .ok v) : False := by
  unfold errorResult raise at he
  generalize exceptionVal w w.wk.errorException [stringVal msg] = r at he
  cases r <;> contradiction

private theorem typeError_ne_ok {α : Type} {w : World} {op ctx : String} {t : JType} {x : Val} {v : α}
    (he : typeError w op t x ctx = .ok v) : False := by
  unfold typeError at he
  obtain ⟨s, he⟩ := ok_bind he
  unfold raise at he
  generalize exceptionVal w w.wk.typeError [.sym s, stringVal ctx, .type_ t, x] = r at he
  cases r <;> contradiction

theorem writeField_size {v key x : Val} {order : AtomicOrder} {a : BuiltinAction}
    (he : writeField w heap cfg .set v key x order = .ok a) : heap.size ≤ a.heap.size := by
  simp only [writeField, pure_bind] at he
  repeat' first
    | contradiction
    | exact False.elim (error_ne_ok he)
    | exact False.elim (typeError_ne_ok he)
    | obtain ⟨_, he⟩ := ok_bind he
    | split at he
  all_goals
    cases he
    simp [BuiltinAction.heap, Array.set!]

end J2L
