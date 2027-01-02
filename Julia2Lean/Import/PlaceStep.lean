import Julia2Lean.Import.PlaceControl

/-! # A machine step under a placement -/

namespace J2L.Import

private theorem worldCall_place (s : State) (p : Placement) (rest : List Frame) (world f : Val) (args : List Val) :
    stepWorldCall (s.place p rest) (world.move p.addr) (f.move p.addr) (args.map (Val.move p.addr)) =
      (stepWorldCall s world f args).place p rest := by
  have err (v : Val) :
      (s.place p rest).failure (typeError (α := Unit) s.world "invoke_in_world" (.dt s.world.wk.uint64 []) (v.move p.addr)) =
        (s.failure (typeError (α := Unit) s.world "invoke_in_world" (.dt s.world.wk.uint64 []) v)).place p rest := by
    rw [typeError_move p.addr (@id Unit), State.failure_place]
  have other (v : Val) :
      (s.place p rest).failure (if containsAddress (v.move p.addr) then .gap addressChoiceGap else
        typeError (α := Unit) s.world "invoke_in_world" (.dt s.world.wk.uint64 []) (v.move p.addr)) =
      (s.failure (if containsAddress v then .gap addressChoiceGap else
        typeError (α := Unit) s.world "invoke_in_world" (.dt s.world.wk.uint64 []) v)).place p rest := by
    rw [containsAddress_move]; split <;> first | rfl | exact err v
  cases world <;> try exact other _
  rename_i t n b
  have he := err (.bits t n b)
  simp only [stepWorldCall, Val.move, show (s.place p rest).world = s.world from rfl] at he ⊢
  split <;> repeat' first | rfl | exact he | split
  all_goals simp_all only [↓reduceIte, containsAddress, Bool.false_eq_true]
  all_goals first | exact he | rfl

private theorem applicable_move {p : Placement} {w : World} {heap : Heap} (hp : p.Good w) (hn : p.n ≤ heap.size)
    (f : Val) (args : List Val) :
    (do
      let actual ← (f.move p.addr :: args.map (Val.move p.addr)).mapM (dispatchType w (p.heap heap))
      pure (← mostSpecific w (← candidateMethods w (p.heap heap) (f.move p.addr)) actual).isSome : Result Bool) =
    (do
      let actual ← (f :: args).mapM (dispatchType w heap)
      pure (← mostSpecific w (← candidateMethods w heap f) actual).isSome : Result Bool).move p.addr id := by
  rw [← List.map_cons, hp.dispatchTypes hn]
  apply Result.bind_move
  intro ts
  rw [hp.candidateMethods hn]
  apply Result.bind_move
  intro ids
  simp only [id_eq]
  conv => lhs; rw [← Result.move_mostSpecific p.addr w ids ts]
  apply Result.bind_move
  intro r
  simp

private theorem ordinary_place {s : State} {p : Placement} (hp : p.Good s.world) (hn : p.n ≤ s.heap.size)
    (hw : s.world.Closed) (rest : List Frame) (f : Val) (args : List Val) :
    let call := fun (a : State) g xs =>
      match dispatch a.world a.heap g xs with
      | .ok (i, ps) =>
        if a.world.returnTypeMethod == some i then
          match inferredReturnType a.world a.heap xs with
          | .ok v => { a with control := .returning v }
          | r => a.failure r
        else match chosenText a.world a.config i xs with
          | some v => { a with control := .returning v }
          | none => match makeFrame a.world a.heap i g xs ps with
            | .ok fr => { a with frames := fr :: a.frames, control := .running }
            | r => a.failure r
      | r => a.failure r
    call (s.place p rest) (f.move p.addr) (args.map (Val.move p.addr)) = (call s f args).place p rest := by
  dsimp only [State.place]
  rw [hp.dispatch hn]
  cases dispatch s.world s.heap f args with
  | ok r =>
    obtain ⟨i, ps⟩ := r
    simp only [Result.move_ok]
    split
    · rw [hp.inferredReturnType hn]
      cases inferredReturnType s.world s.heap args <;> rfl
    · rw [chosenText_move]
      cases chosenText s.world s.config i args with
      | some => rfl
      | none =>
        simp only [Option.map_none, hp.makeFrame hn hw]
        cases makeFrame s.world s.heap i f args ps <;> rfl
  | _ => rfl

private theorem not_zero {op : Builtin} {args : List Val} {f : Val → Val}
    (hc : Control.call (.builtin op) (args.map f) = .call (.builtin .current_scope) [])
    (h : args = [] → op = .current_scope → False) : False := by
  obtain ⟨ho, ha⟩ := Control.call.inj hc
  exact h (List.map_eq_nil_iff.mp ha) (Val.builtin.inj ho)

private theorem not_one {op op' : Builtin} {args xs : List Val} {x : Val} {f : Val → Val}
    (hc : Control.call (.builtin op) (args.map f) = .call (.builtin op') (x :: xs))
    (h : ∀ a as, args = a :: as → op = op' → False) : False := by
  obtain ⟨ho, ha⟩ := Control.call.inj hc
  cases args with
  | nil => contradiction
  | cons a as => exact h a as rfl (Val.builtin.inj ho)

private theorem not_two {op op' : Builtin} {args xs : List Val} {x y : Val} {f : Val → Val}
    (hc : Control.call (.builtin op) (args.map f) = .call (.builtin op') (x :: y :: xs))
    (h : ∀ a b as, args = a :: b :: as → op = op' → False) : False := by
  obtain ⟨ho, ha⟩ := Control.call.inj hc
  cases args with
  | nil => contradiction
  | cons a as => cases as with
    | nil => simp at ha
    | cons b bs => exact h a b bs rfl (Val.builtin.inj ho)

set_option maxHeartbeats 2000000 in
private theorem call_place {p : Placement} {w cfg heap fs es scope m n b} (f : Val) (args : List Val) (rest : List Frame)
    (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : Config.Plain cfg) (hw : w.Closed) :
    let s : State := ⟨w, cfg, heap, fs, es, scope, .call f args, m, n, b⟩
    (step s).IsGap ∨ step (s.place p rest) = (step s).place p rest := by
  dsimp only
  unfold step
  dsimp only [State.place, Control.move]
  split
  all_goals try (rename_i heq; cases heq)
  all_goals try contradiction
  all_goals try exact .inr rfl
  case h_7.refl world f args =>
    exact .inr (worldCall_place ⟨w,cfg,heap,fs,es,scope,.call (.builtin .invoke_in_world) (world :: f :: args),m,n,b⟩ p rest world f args)
  case h_8.refl world f args =>
    exact .inr (worldCall_place ⟨w,cfg,heap,fs,es,scope,.call (.builtin ._call_in_world) (world :: f :: args),m,n,b⟩ p rest world f args)
  case h_9.refl world f args =>
    exact .inr (worldCall_place ⟨w,cfg,heap,fs,es,scope,.call (.builtin ._call_in_world_total) (world :: f :: args),m,n,b⟩ p rest world f args)
  all_goals try
    left
    simp only [stepModify, stepGlobal, LocalOp.unsupported, hc.localOnly, Bool.true_and, ↓reduceIte]
    exact ⟨_, rfl, by decide⟩
  case h_10.refl f args =>
    right
    simp only [Val.move, List.map_cons, applicable_move hp hn]
    generalize (do let actual ← (f :: args).mapM (dispatchType w heap)
                   pure (← mostSpecific w (← candidateMethods w heap f) actual).isSome : Result Bool) = r
    cases r <;> rfl
  case h_11.refl i f args =>
    simp only [Val.move, List.map_cons, hp.splitApply hn hc]
    cases splitApply w heap cfg args with
    | ok r =>
      obtain ⟨xs, more⟩ := r
      cases more with
      | none => exact .inr rfl
      | some r =>
        obtain ⟨x, ys⟩ := r
        cases fs with
        | nil => exact .inl ⟨_, rfl, by decide⟩
        | cons caller fs =>
          right
          simp only [Result.move_ok, Option.map_some, List.map_cons, List.cons_append, hp.tupleVal hn]
          cases tupleVal w heap xs with
          | ok pre => simp only [Result.move_ok, iterateFrame_move]; rfl
          | _ => rfl
    | _ => exact .inr rfl
  case h_12.refl =>
    right
    simp only [Val.move, newTypeVar_move]
    cases newTypeVar w n args <;> rfl
  case h_13.refl f T args =>
    right
    simp only [List.map_cons, show Val.move p.addr (.builtin .invoke) = .builtin .invoke from rfl, hp.invokeDispatch hn]
    cases invokeDispatch w heap f T args with
    | ok r =>
      obtain ⟨i, ps⟩ := r
      simp only [Result.move_ok, hp.makeFrame hn hw]
      cases makeFrame w heap i f args ps <;> rfl
    | _ => rfl
  case h_22.refl =>
    right
    simp only [Val.move]
    split
    all_goals try contradiction
    all_goals try (rename_i heq; cases heq)
    case h_23.refl => exact (‹∀ op : Builtin, Val.builtin _ = Val.builtin op → False› _ rfl).elim
    case h_22.refl =>
      simp only [hc.fuse]
      rw [hp.builtin hn (hc.forCall _ _) hw]
      generalize builtin w heap _ _ _ _ _ = result
      cases result with
      | ok a => cases a <;> rfl
      | _ => rfl
    all_goals try contradiction
    all_goals
      exfalso
      rename_i heq
      first | exact not_zero heq (by assumption) | exact not_one heq (by assumption) | exact not_two heq (by assumption)
  case h_23.refl =>
    right
    have hh := ordinary_place (s := ⟨w,cfg,heap,fs,es,scope,.call f args,m,n,b⟩) hp hn hw rest f args
    cases f <;> first | exact hh | exact (‹∀ op : Builtin, Val.builtin _ = Val.builtin op → False› _ rfl).elim

/-- A waiting caller matters only after the callee has returned or unwound. -/
theorem step_place {p : Placement} {s : State} (hp : p.Good s.world) (hn : p.n ≤ s.heap.size)
    (hs : s.Plain) (hw : s.world.Closed) (rest : List Frame) (hr : rest = [] ∨ s.Active) :
    (step s).IsGap ∨ step (s.place p rest) = (step s).place p rest := by
  obtain ⟨w,cfg,heap,fs,es,scope,c,m,n,b⟩ := s
  change p.Good w at hp
  change p.n ≤ heap.size at hn
  change cfg.Plain at hs
  cases c with
  | finished => exact .inr rfl
  | returning v =>
    right
    cases fs with
    | nil =>
      simp [State.Active] at hr
      subst rest
      simp only [step, State.place, Control.move, List.map_nil, List.append_nil, observedReturn, containsAddress_move]
      split <;> rfl
    | cons f fs => simp [step, State.place, Control.move, Frame.move_store]
  | unwinding e =>
    right
    cases fs with
    | nil => simp [State.Active] at hr; subst rest; rfl
    | cons f fs =>
      simp only [step, State.place, Control.move, List.map_cons, List.cons_append, Frame.move]
      cases f.handlers <;> simp only [List.map, Handler.move] <;> first | rfl | split <;> rfl
  | running =>
    cases fs with
    | nil => exact .inl ⟨_, rfl, by decide⟩
    | cons f fs =>
      right
      simp only [step, State.place, Control.move, List.map_cons, List.cons_append]
      have hpc : (f.move p.addr).pc = f.pc := rfl
      rw [hpc]
      split
      · rfl
      have hc : (f.move p.addr).body.code = f.body.code.map (Stmt.move p.addr) := rfl
      rw [hc, IdMap.getElem?_map]
      cases f.body.code[f.pc - 1]? with
      | none =>
        apply Eq.trans _ (State.failure_place _ p rest (@id Unit) _)
        rw [Result.move_errorResult]
        rfl
      | some stmt => exact hp.stepStatement hn hs hw _ _ _ _
  | call f args => exact call_place f args rest hp hn hs hw

end J2L.Import
