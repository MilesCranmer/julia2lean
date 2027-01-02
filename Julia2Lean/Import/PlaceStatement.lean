import Julia2Lean.Import.PlaceAlgebra
import Julia2Lean.Import.PlaceFields
import Julia2Lean.Import.PlaceForeign

/-! Relocation of operands, allocations and lowered statements. A statement can
allocate through `new` or a foreign call, but it never shrinks the heap. -/

namespace J2L

variable {p : Placement} {w : World} {heap : Heap} {cfg : Config} {s : State}

theorem State.failure_place {α β : Type} (s : State) (p : Placement) (rest : List Frame)
    (g : α → β) (r : Result α) :
    (s.place p rest).failure (r.move p.addr g) = (s.failure r).place p rest := by
  cases r <;> rfl

theorem completeAction_place (s : State) (p : Placement) (rest : List Frame) (a : BuiltinAction) :
    completeAction (s.place p rest) (a.place p) = (completeAction s a).place p rest := by
  cases a <;> rfl

theorem State.complete_place (s : State) (p : Placement) (rest : List Frame) (r : Result BuiltinAction) :
    (s.place p rest).complete (r.move p.addr (BuiltinAction.place p)) = (s.complete r).place p rest := by
  cases r with
  | ok a => exact completeAction_place s p rest a
  | _ => rfl

private theorem move_undefSymbol {α : Type} (f : Nat → Nat) (g : α → α) (w : World) (n : Nat) (str : String) :
    ((symbolId w str >>= fun sym => undefVar w n (.sym sym)) : Result α).move f g =
      (symbolId w str >>= fun sym => undefVar w n (.sym sym)) := by
  rw [Result.move_bind, Result.move_symbolId]
  exact congrArg (fun k => symbolId w str >>= k) (funext fun sym => (undefVar_move f g w n (.sym sym)).symm)

theorem Placement.Good.evalArg (hp : p.Good w) (hw : w.Closed) (fr : Frame) (a : Arg) :
    J2L.evalArg w (fr.move p.addr) (a.move p.addr) = (J2L.evalArg w fr a).move p.addr (Val.move p.addr) := by
  cases a with
  | global_ g => exact (hw.getGlobal hp g).symm
  | ssa i =>
    simp only [Arg.move, J2L.evalArg, Frame.move, IdMap.getElem?_map]
    cases fr.ssa[i-1]? <;> simp [apply_ite (Result.move _ _)]
  | slot i =>
    simp only [Arg.move, J2L.evalArg, Frame.move, CodeInfo.move, IdMap.getElem?_map]
    split
    · rfl
    cases fr.slots[i-1]? with
    | some => rfl
    | none => cases fr.body.slotNames[i-1]? <;> simp only [Option.map_none, move_undefSymbol, Result.move_gap]
  | _ => rfl

private theorem bind_pure {α β : Type} (a : α) (k : α → Result β) : (pure a >>= k) = k a := rfl

private theorem bind_gap {α β : Type} (msg : String) (k : α → Result β) :
    (Result.gap msg >>= k) = .gap msg := rfl

private theorem errorResult_ne_ok {α : Type} (w : World) (msg : String) (x : α) :
    errorResult w msg ≠ .ok x := by
  unfold errorResult raise
  cases exceptionVal w w.wk.errorException [stringVal msg] <;> intro h <;> contradiction

private theorem bind_typeError {α β : Type} (w : World) (op : String) (t : JType) (v : Val)
    (k : α → Result β) : (typeError w op t v >>= k) = typeError w op t v := by
  unfold typeError
  cases symbolId w op with
  | ok sym =>
    change (raise w _ [.sym sym, stringVal "", .type_ t, v] >>= k) =
      raise w _ [.sym sym, stringVal "", .type_ t, v]
    unfold raise
    cases exceptionVal w w.wk.typeError [.sym sym, stringVal "", .type_ t, v] <;> rfl
  | _ => rfl

private theorem typeError_ne_ok {α : Type} (w : World) (op : String) (t : JType) (v : Val) (x : α) :
    typeError w op t v ≠ .ok x := by
  intro he
  have h := bind_typeError w op t v (fun _ : α => (Result.gap "" : Result α))
  rw [he] at h
  contradiction

private theorem checkFields_move (hp : p.Good w) (hn : p.n ≤ heap.size) (args : List Val) (fs : List JType) :
    ((args.map (Val.move p.addr)).zip fs).mapM (fun (v,ft) => do
      if ← isa w (p.heap heap) v ft then pure () else typeError w "new" ft v) =
    ((args.zip fs).mapM (fun (v,ft) => do
      if ← isa w heap v ft then pure () else typeError w "new" ft v)).move p.addr id := by
  rw [List.zip_map_left]
  rw [← List.map_id_fun (α := Unit)]
  apply Result.mapM_move
  rintro ⟨v,ft⟩
  simp only [Prod.map, id_eq, hp.isa hn]
  apply Result.bind_move
  intro b
  simp only [id_eq]
  split
  · rfl
  · exact typeError_move _ _ _ _ _ _ _

private theorem unsetFields_move (f : Nat → Nat) (hc : cfg.Plain) (w : World) (a b : Nat)
    (unset : List (JType × Nat)) :
    unset.mapM (fun (ft,k) => uninitializedField (relationFuel w) w cfg b k ft) =
      (unset.mapM (fun (ft,k) => uninitializedField (relationFuel w) w cfg a k ft)).move f
        (List.map (Option.map (Val.move f))) := by
  simpa only [List.map_id] using
    (Result.mapM_move (g := id)
      (k := fun (ft,k) => uninitializedField (relationFuel w) w cfg a k ft)
      (k' := fun (ft,k) => uninitializedField (relationFuel w) w cfg b k ft)
      (fun x => uninitializedField_move f hc (relationFuel w) w a b x.2 x.1) unset)

private theorem move_alloc (hp : p.Good w) (hn : p.n ≤ heap.size) (t : JType)
    (args : List Val) (unset : List (JType × Nat)) :
    ((p.heap heap).push { ty := t, fields :=
      ((args.map (Val.move p.addr)).map some ++ unset.map (fun _ => none)).toArray }) =
      p.heap (heap.push { ty := t, fields := (args.map some ++ unset.map (fun _ => none)).toArray }) := by
  rw [hp.push hn]
  simp [HeapObject.move, Function.comp_def]

theorem Placement.Good.newStruct (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain)
    (ty : Val) (args : List Val) :
    J2L.newStruct w (p.heap heap) cfg (ty.move p.addr) (args.map (Val.move p.addr)) =
      (J2L.newStruct w heap cfg ty args).move p.addr (fun (v,h) => (v.move p.addr, p.heap h)) := by
  have fail (v : Val) := typeError_move p.addr (fun x : Val × Heap => (x.1.move p.addr, p.heap x.2))
    w "new" (.dt w.wk.dataType []) v ""
  cases ty with
  | type_ t =>
    cases t with
    | dt n ps =>
      simp only [Val.move, J2L.newStruct, List.length_map, bind_pure]
      cases hd : w.typenames[n]? with
      | none => rfl
      | some d =>
        dsimp only
        rw [Result.move_bind, Result.move_isConcrete]
        congr 1
        funext b
        split
        · exact fail (.type_ (.dt n ps))
        rw [Result.move_bind, Result.move_fieldTypes]
        congr 1
        funext fs
        split
        · exact (Result.move_errorResult _ _ _ _).symm
        rw [checkFields_move hp hn]
        apply Result.bind_move
        intro _
        split
        · rw [containAddresses_move]
          split
          · rfl
          · simp only [Result.move_pure, Val.move, Placement.addr_size hn, move_alloc hp hn]
        · rw [unsetFields_move p.addr hc w heap.size]
          apply Result.bind_move
          intro trailing
          rw [definedPrefix_move]
          cases definedPrefix trailing <;> simp [Val.move]
        · rfl
    | _ => simp only [J2L.newStruct, Val.move, bind_pure, bind_typeError]; rw [← fail] <;> rfl
  | _ => simp only [J2L.newStruct, Val.move, bind_typeError]; rw [← fail] <;> rfl

theorem newStruct_size {ty : Val} {args : List Val} {v : Val} {heap' : Heap}
    (he : newStruct w heap cfg ty args = .ok (v,heap')) : heap.size ≤ heap'.size := by
  simp only [newStruct, bind_pure, bind_typeError, bind_gap] at he
  repeat' first
    | contradiction
    | exact False.elim (typeError_ne_ok _ _ _ _ _ he)
    | exact False.elim (errorResult_ne_ok _ _ _ he)
    | obtain ⟨_, _, he⟩ := bind_ok_of_eq he
    | dsimp only at he
    | split at he
    | change Result.ok _ = Result.ok _ at he; cases he; simp

private theorem foreignReturnType_move (f : Nat → Nat) (w : World) (fr : Frame) (ret : JType)
    (h : (!(freeType ret).isEmpty && containObjects fr.staticParams.toList) ≠ true) :
    foreignReturnType w (fr.move f) ret = foreignReturnType w fr ret := by
  unfold foreignReturnType
  split
  · rfl
  · rename_i he
    simp [he] at h
    simp only [Frame.move, Array.toList_map, Val.map_move_eq_of_no_object f _ h]

theorem Placement.Good.evalRhs (hp : p.Good s.world) (hn : p.n ≤ s.heap.size)
    (hc : s.config.Plain) (hw : s.world.Closed) (fr : Frame) (rest : List Frame) (rhs : Rhs) :
    J2L.evalRhs (s.place p rest) (fr.move p.addr) (rhs.move p.addr) =
      (J2L.evalRhs s fr rhs).move p.addr (BuiltinAction.place p) := by
  have args := Result.mapM_move (hp.evalArg hw fr)
  cases rhs with
  | arg a =>
    simp only [Rhs.move, J2L.evalRhs, State.place, hp.evalArg hw]
    apply Result.bind_move
    intro; rfl
  | call f as =>
    simp only [Rhs.move, J2L.evalRhs, State.place, hp.evalArg hw, args]
    apply Result.bind_move
    intro
    apply Result.bind_move
    intro; rfl
  | new_ t as =>
    simp only [Rhs.move, J2L.evalRhs, State.place, hp.evalArg hw, args]
    apply Result.bind_move
    intro ty
    apply Result.bind_move
    intro vs
    rw [hp.newStruct hn hc]
    apply Result.bind_move
    rintro ⟨v,h⟩; rfl
  | splatnew t a =>
    simp only [Rhs.move, J2L.evalRhs, State.place, hp.evalArg hw]
    apply Result.bind_move
    intro ty
    apply Result.bind_move
    intro v
    have fail (x : Val) := typeError_move p.addr (BuiltinAction.place p) s.world "new" (.dt s.world.wk.tuple []) x ""
    cases v with
    | struct_ t fs =>
      cases t with
      | dt n ps =>
        simp only [Val.move, Val.moveList_eq_map]
        split
        · simp only [bind_pure, hp.newStruct hn hc]
          apply Result.bind_move
          rintro ⟨x,h⟩; rfl
        · simp only [bind_typeError, ← fail, Val.move, Val.moveList_eq_map]
      | _ => simp only [Val.move, bind_typeError]; rw [← fail] <;> rfl
    | _ => simp only [Val.move, bind_typeError]; rw [← fail] <;> rfl
  | staticParam i | isdefinedStaticParam i =>
    simp only [Rhs.move, J2L.evalRhs, State.place, Frame.move, Array.getElem?_map]
    cases fr.staticParams[i-1]? with
    | none => exact (Result.move_errorResult _ _ _ _).symm
    | some v =>
      cases v <;> simp only [Option.map_some, Val.move, move_undefSymbol] <;> first | rfl | split <;> rfl
  | theException =>
    simp only [Rhs.move, J2L.evalRhs, State.place]
    cases s.exceptions <;> rfl
  | isdefinedSlot i =>
    simp only [Rhs.move, J2L.evalRhs, State.place, Frame.move, IdMap.getElem?_map, Option.isSome_map]
    rfl
  | isdefinedGlobal g =>
    simp only [Rhs.move, J2L.evalRhs, State.place, hp.writtenGlobal? hn, Option.isSome_map]
    split
    · split <;> rfl
    · rfl
  | foreigncall name lib ret as =>
    simp only [Rhs.move, J2L.evalRhs, State.place, args]
    apply Result.bind_move
    intro vs
    have hm : (fr.move p.addr).staticParams.toList = fr.staticParams.toList.map (Val.move p.addr) :=
      Array.toList_map
    simp only [hm, containObjects_move, hc.localOnly, Bool.true_and]
    split
    · rfl
    · rename_i h
      rw [foreignReturnType_move _ _ _ _ h, hp.cFunctionWithIdSet hn hc hw]
      apply Result.bind_move
      rintro ⟨v,h,b⟩
      have move : foreignResult s.config.memcmpSizes s.choiceCount.calls name (v.move p.addr) =
          (foreignResult s.config.memcmpSizes s.choiceCount.calls name v).move p.addr := by
        unfold foreignResult
        split
        · cases v <;> try rfl
          rename_i t width bits
          simp only [Val.move]
          split <;> rfl
        · rfl
      simp only [pure, Result.move, BuiltinAction.place, move]
  | copyast a =>
    simp only [Rhs.move, J2L.evalRhs, State.place, hp.evalArg hw, hc.localOnly, LocalOp.unsupported,
      Bool.and_true, ↓reduceIte]
    apply Result.bind_move
    intro; rfl
  | _ => rfl

private theorem undefVar_ne_ok {α : Type} (w : World) (n : Nat) (scope : Val) (x : α) :
    undefVar w n scope ≠ .ok x := by
  have h (fields : List Val) : raise w w.wk.undefVarError fields ≠ .ok x := by
    unfold raise
    cases exceptionVal w w.wk.undefVarError fields <;> intro he <;> contradiction
  unfold undefVar
  repeat' first | exact h _ | split | intro he; contradiction

private theorem value_size {ty : Val} {args : List Val} {a : BuiltinAction}
    (he : (do let (v,h) ← newStruct w heap cfg ty args; pure (BuiltinAction.value v h)) = .ok a) :
    heap.size ≤ a.heap.size := by
  obtain ⟨⟨v,h⟩, hnew, he⟩ := bind_ok_of_eq he
  cases he
  exact newStruct_size hnew

theorem evalRhs_size (hc : s.config.Plain) {fr : Frame} {rhs : Rhs} {a : BuiltinAction}
    (he : evalRhs s fr rhs = .ok a) : s.heap.size ≤ a.heap.size := by
  cases rhs with
  | new_ t as | splatnew t as =>
    simp only [evalRhs, bind_typeError, bind_pure] at he
    repeat' first
      | exact value_size he
      | exact False.elim (typeError_ne_ok _ _ _ _ _ he)
      | obtain ⟨_, _, he⟩ := bind_ok_of_eq he
      | dsimp only at he
      | split at he
  | foreigncall name lib ret as =>
    simp only [evalRhs] at he
    obtain ⟨args, _, he⟩ := bind_ok_of_eq he
    split at he
    · contradiction
    obtain ⟨⟨v,h,b⟩, hf, he⟩ := bind_ok_of_eq he
    cases he
    exact cFunctionWithIdSet_size hc hf
  | _ =>
    simp only [evalRhs, LocalOp.unsupported, hc.localOnly, Bool.and_true, ↓reduceIte] at he
    repeat' first
      | contradiction
      | exact False.elim (errorResult_ne_ok _ _ _ he)
      | exact False.elim (undefVar_ne_ok _ _ _ _ he)
      | obtain ⟨_, _, he⟩ := bind_ok_of_eq he
      | dsimp only at he
      | split at he
      | cases he; exact Nat.le_refl _

private theorem leaveCount_move (f : Nat → Nat) (tokens : List Arg) (count : Nat → Arg → Nat)
    (h : ∀ n a, count n (a.move f) = count n a) :
    (tokens.map (Arg.move f)).foldl count 0 = tokens.foldl count 0 := by
  simp only [List.foldl_map, h]

theorem Placement.Good.stepStatement (hp : p.Good s.world) (hn : p.n ≤ s.heap.size)
    (hc : s.config.Plain) (hw : s.world.Closed) (fr : Frame) (fs rest : List Frame) (stmt : Stmt) :
    J2L.stepStatement (s.place p rest) (fr.move p.addr) (fs.map (Frame.move p.addr) ++ rest) (stmt.move p.addr) =
      (J2L.stepStatement s fr fs stmt).place p rest := by
  have evaluate (slot : Option Nat) (rhs : Rhs) :
      let f := { fr with resultSlot := slot }
      let a := { s with frames := f :: fs }
      let next := { a with choiceCount := rhs.nextChoice a.choiceCount }
      { a.place p rest with choiceCount := (rhs.move p.addr).nextChoice a.choiceCount }.complete
          (J2L.evalRhs (a.place p rest) (f.move p.addr) (rhs.move p.addr)) =
        (next.complete (J2L.evalRhs a f rhs)).place p rest := by
    intro f a next
    have count : (rhs.move p.addr).nextChoice a.choiceCount = rhs.nextChoice a.choiceCount := by cases rhs <;> rfl
    rw [hp.evalRhs (s := a) hn hc hw, count]
    exact State.complete_place next p rest _
  cases stmt with
  | eval rhs => exact evaluate none rhs
  | assign i rhs => exact evaluate (some i) rhs
  | newvar i => simp [Stmt.move, J2L.stepStatement, State.place, Frame.move]
  | ret a =>
    simp only [Stmt.move, J2L.stepStatement, State.place, hp.evalArg hw]
    cases J2L.evalArg s.world fr a <;> rfl
  | gotoIfNot a dest =>
    simp only [Stmt.move, J2L.stepStatement, State.place, hp.evalArg hw]
    cases J2L.evalArg s.world fr a with
    | ok v =>
      simp only [Result.move_ok, asBool_move]
      cases asBool s.world v with
      | some => rfl
      | none =>
        simp only [typeError_move p.addr (@id Unit)]
        exact State.failure_place s p rest id _
    | _ => rfl
  | popException a =>
    simp only [Stmt.move, J2L.stepStatement, State.place, hp.evalArg hw]
    cases J2L.evalArg s.world fr a with
    | ok v =>
      simp only [Result.move_ok, asNat_move, List.length_map]
      cases asNat v <;> simp [List.map_drop, Control.move, Outcome.move, Frame.move]
    | _ => rfl
  | enter dest scope =>
    cases scope with
    | none => cases h : fr.resultSlot <;> simp [Stmt.move, J2L.stepStatement, State.place, Frame.move, Frame.store, Handler.move, h]
    | some a =>
      simp only [Stmt.move, J2L.stepStatement, State.place, Option.map_some, hp.evalArg hw]
      cases J2L.evalArg s.world fr a with
      | ok => cases h : fr.resultSlot <;> simp [Frame.move, Frame.store, Handler.move, h]
      | _ => rfl
  | leave tokens =>
    simp only [Stmt.move, J2L.stepStatement, State.place, Frame.move, ← List.map_take,
      List.getLast?_map, List.map_drop, List.map_cons, List.cons_append]
    rw [leaveCount_move p.addr tokens]
    · generalize List.foldl _ _ tokens = n
      cases (fr.handlers.take n).getLast? <;> rfl
    · intro n a; cases a <;> rfl
  | _ => rfl

private theorem complete_eval_preserves (s : State) (hc : s.config.Plain) (fr : Frame) (rhs : Rhs) :
    let t := { s with choiceCount := rhs.nextChoice s.choiceCount }.complete (evalRhs s fr rhs)
    t.world = s.world ∧ t.config = s.config ∧ s.heap.size ≤ t.heap.size := by
  cases he : evalRhs s fr rhs with
  | ok a =>
    have hg := evalRhs_size hc he
    cases a <;> exact ⟨rfl, rfl, hg⟩
  | _ => exact ⟨rfl, rfl, Nat.le_refl _⟩

theorem stepStatement_preserves (s : State) (hc : s.config.Plain) (fr : Frame) (fs : List Frame) (stmt : Stmt) :
    (stepStatement s fr fs stmt).world = s.world ∧ (stepStatement s fr fs stmt).config = s.config ∧
      s.heap.size ≤ (stepStatement s fr fs stmt).heap.size := by
  have evaluate (slot : Option Nat) (rhs : Rhs) :=
    let f := { fr with resultSlot := slot }
    complete_eval_preserves { s with frames := f :: fs } hc f rhs
  cases stmt with
  | eval rhs => exact evaluate none rhs
  | assign i rhs => exact evaluate (some i) rhs
  | gotoIfNot a dest | popException a | ret a | enter dest a =>
    simp only [stepStatement]
    repeat' first | exact ⟨rfl, rfl, Nat.le_refl _⟩ | split | unfold State.failure
  | _ => exact ⟨rfl, rfl, Nat.le_refl _⟩

end J2L
