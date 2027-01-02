import Julia2Lean.Import.PlaceDefs

/-! A run with `localOnly` can stop at a gap. Until then, the flag changes no
part of the machine state except the configuration itself. -/

namespace J2L.Import

set_option maxHeartbeats 1500000

section
-- Compare recursive helpers at symbolic arguments by unfolding their recursors.
set_option smartUnfolding false

private def localized (s : State) : State :=
  { s with config := { s.config with localOnly := true } }

private def sameStep (cfg : Config) (s t : State) : Prop :=
  t.IsGap ∨ s.config = cfg ∧ t = localized s

private theorem failure_local (s : State) (r : Result α) :
    sameStep s.config (s.failure r) ((localized s).failure r) := by
  cases r <;> exact .inr ⟨rfl, rfl⟩

private theorem action_local (s : State) (a : BuiltinAction) :
    sameStep s.config (completeAction s a) (completeAction (localized s) a) := by
  cases a <;> exact .inr ⟨rfl, rfl⟩

private theorem complete_local (s : State) (r : Result BuiltinAction) :
    sameStep s.config (s.complete r) ((localized s).complete r) := by
  cases r with
  | ok a => exact action_local s a
  | _ => exact .inr ⟨rfl, rfl⟩

private theorem foreign_local (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config)
    (name : String) (ret : JType) (args : List Val) (h : (LocalOp.foreign name).unsupported = false) :
    cFunctionWithIdSet w heap bindings { cfg with localOnly := true } name ret args =
    cFunctionWithIdSet w heap bindings cfg name ret args := by
  unfold cFunctionWithIdSet
  simp only [h, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split <;> first | contradiction | rfl

private theorem builtin_local (w : World) (heap : Heap) (cfg : Config) (op : Builtin) (args : List Val)
    (fuse : Option Bool) (bindings : List (Nat × Nat)) (h : (LocalOp.builtin op).unsupported = false) :
    builtin w heap { cfg with localOnly := true } op args fuse bindings =
    builtin w heap cfg op args fuse bindings := by
  unfold builtin
  rw [h]
  rfl

private theorem nonlocal_ne (pre name : String) (hn : pre.toList.head? = some 'n') :
    pre ++ name ≠ outOfMemoryGap := by
  intro h
  have e := congrArg String.toList h
  obtain ⟨rest, he⟩ := List.head?_eq_some_iff.mp hn
  rw [String.toList_append, he] at e
  cases e

private theorem eval_local (s : State) (fr : Frame) (rhs : Rhs) :
    sameStep s.config ({ s with choiceCount := rhs.nextChoice s.choiceCount }.complete (evalRhs s fr rhs))
      ({ localized s with choiceCount := rhs.nextChoice s.choiceCount }.complete (evalRhs (localized s) fr rhs)) := by
  cases rhs with
  | copyast a =>
    simp only [evalRhs, localized]
    cases evalArg s.world fr a with
    | ok v => exact .inl ⟨_, rfl, by decide⟩
    | _ => exact .inr ⟨rfl, rfl⟩
  | foreigncall name _ ret as =>
    simp only [evalRhs, localized]
    cases as.mapM (evalArg s.world fr) with
    | ok args =>
      simp only [Bool.and_assoc]
      cases (!(freeType ret).isEmpty && containObjects fr.staticParams.toList) with
      | true => exact .inl ⟨_, rfl, by decide⟩
      | false =>
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        cases h : (LocalOp.foreign name).unsupported with
        | true =>
          simp only [cFunctionWithIdSet, h, Bool.true_and, ↓reduceIte]
          exact .inl ⟨_, rfl, nonlocal_ne "nonlocal foreign call: " name (by decide)⟩
        | false =>
          simp only [foreign_local _ _ _ s.config _ _ _ h]
          exact complete_local { s with choiceCount := if name == "memcmp" then { s.choiceCount with calls := s.choiceCount.calls + 1 } else s.choiceCount } _
    | _ => exact .inr ⟨rfl, rfl⟩
  | _ => exact complete_local s _

private theorem statement_local (s : State) (fr : Frame) (rest : List Frame) (stmt : Stmt) :
    sameStep s.config (stepStatement s fr rest stmt) (stepStatement (localized s) fr rest stmt) := by
  cases stmt with
  | eval rhs => exact eval_local { s with frames := { fr with resultSlot := none } :: rest } _ rhs
  | assign i rhs => exact eval_local { s with frames := { fr with resultSlot := some i } :: rest } _ rhs
  | _ =>
    simp only [stepStatement, localized]
    repeat' first | exact Or.inr ⟨rfl, rfl⟩ | exact failure_local s _ | split

private theorem world_local (s : State) (world f : Val) (args : List Val) :
    sameStep s.config (stepWorldCall s world f args) (stepWorldCall (localized s) world f args) := by
  unfold stepWorldCall localized
  repeat' first | exact Or.inr ⟨rfl, rfl⟩ | exact failure_local s _ | split

private theorem call_local (s : State) (cfg : Config) (op : Builtin) (args : List Val) (fuse : Option Bool) :
    sameStep s.config
      (match builtin s.world s.heap cfg op args fuse s.bindings with
      | .ok a => completeAction s a
      | r => s.failure r)
      (match builtin s.world s.heap { cfg with localOnly := true } op args fuse s.bindings with
      | .ok a => completeAction (localized s) a
      | r => (localized s).failure r) := by
  cases h : (LocalOp.builtin op).unsupported with
  | true =>
    left
    unfold localized builtin
    rw [h]
    exact ⟨_, rfl, nonlocal_ne "nonlocal builtin: " op.name (by decide)⟩
  | false =>
    dsimp only [localized]
    rw [builtin_local _ _ cfg _ _ _ _ h]
    cases builtin s.world s.heap cfg op args fuse s.bindings with
    | ok a => exact action_local s a
    | _ => exact .inr ⟨rfl, rfl⟩

private theorem apply_local (w : World) (heap : Heap) (cfg : Config) (args : List Val) :
    splitApply w heap { cfg with localOnly := true } args = splitApply w heap cfg args := by rfl

end

theorem step_local (s : State) :
    let t := { s with config := { s.config with localOnly := true } }
    (step t).IsGap ∨ (step s).config = s.config ∧
      step t = { step s with config := { (step s).config with localOnly := true } } := by
  change sameStep s.config (step s) (step (localized s))
  unfold step
  dsimp only [localized]
  split
  case h_1 | h_4 | h_5 | h_6 => exact .inr ⟨rfl, rfl⟩
  case h_7 | h_8 | h_9 => exact world_local s _ _ _
  case h_14 | h_15 | h_16 | h_17 | h_18 | h_19 | h_20 | h_21 => exact .inl ⟨_, rfl, by decide⟩
  case h_11 =>
    rw [apply_local _ _ s.config]
    repeat' split
    all_goals first | exact Or.inr ⟨rfl, rfl⟩ | exact failure_local s _
  case h_22 =>
    simp only [Config.forCall]
    generalize Builtin.choosesNaN _ = c
    cases c
    · exact call_local { s with choiceCount := s.choiceCount.next _ } s.config _ _ _
    · exact call_local { s with choiceCount := s.choiceCount.next _ } (s.config.numbered _) _ _ _
  case h_23 =>
    have text (id args) :
        chosenText s.world { s.config with localOnly := true } id args = chosenText s.world s.config id args := rfl
    split
    · simp only [text]
      generalize (s.world.returnTypeMethod == _) = c
      cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals first | exact Or.inr ⟨rfl, rfl⟩ | exact failure_local s _
    · exact failure_local s _
  case h_24 =>
    split
    · exact .inr ⟨rfl, rfl⟩
    · rename_i fr rest _
      cases (fr.pc == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · cases fr.body.code[fr.pc - 1]? with
        | some stmt => exact statement_local s fr rest stmt
        | none => exact failure_local s _
      · exact .inr ⟨rfl, rfl⟩
  all_goals
    repeat' split
    all_goals first | exact Or.inr ⟨rfl, rfl⟩ | exact failure_local s _

private theorem run_step (n : Nat) (s : State) : run (n + 1) s = run n (step s) := by
  cases h : s.control with
  | finished o => simp only [run, h, step, run_finished n s o h]
  | _ => simp only [run, h]

theorem run_local (n : Nat) (s : State) :
    let t := { s with config := { s.config with localOnly := true } }
    (run n t).IsGap ∨ run n s = { run n t with config := s.config } := by
  induction n generalizing s with
  | zero => exact .inr rfl
  | succ n ih =>
    dsimp only
    rw [run_step, run_step]
    rcases step_local s with ⟨m, hm, ne⟩ | ⟨hc, hs⟩
    · left
      rw [run_finished n _ _ hm]
      exact ⟨m, hm, ne⟩
    · rw [hs]
      have h := ih (step s)
      dsimp only at h
      exact h.imp_right fun e => e.trans (by rw [hc])

end J2L.Import
