import Julia2Lean.Import.Run

/-!
# Extra SSA values never matter

A Julia frame keeps the SSA values of earlier loop passes, although lowered code never
reads them again. `step_mono` proves once, for every step of the machine, that a state
with extra SSA values does the same as the state without them, unless the latter stops
with the model gap "undefined SSA operand". So a loop can be described by its state at
the first visit to its head.

The frames below a call are the same in both states, and stay so until the call ends (`run_mono`).
-/

namespace J2L.Import

inductive SsaLe : IdMap Val → IdMap Val → Prop
  | empty (t : IdMap Val) : SsaLe .empty t
  | skip {z z' o o' : IdMap Val} (h' : Option Val) : SsaLe z z' → SsaLe o o' → SsaLe (.node none z o) (.node h' z' o')
  | keep {z z' o o' : IdMap Val} (v : Val) : SsaLe z z' → SsaLe o o' → SsaLe (.node (some v) z o) (.node (some v) z' o')

namespace SsaLe

theorem refl : (t : IdMap Val) → SsaLe t t
  | .empty => .empty _
  | .node none z o => .skip _ (refl z) (refl o)
  | .node (some v) z o => .keep v (refl z) (refl o)

theorem get {a b : IdMap Val} (h : SsaLe a b) : ∀ {k : Nat} {v : Val}, a.get? k = some v → b.get? k = some v := by
  induction h with
  | empty => intro k v h; simp [IdMap.get?] at h
  | skip h' _ _ ih₁ ih₂ =>
    intro k v h
    simp only [IdMap.get?] at h ⊢
    split at h
    · contradiction
    · exact ih₁ h
    · exact ih₂ h
  | keep w _ _ ih₁ ih₂ =>
    intro k v h
    simp only [IdMap.get?] at h ⊢
    split at h
    · exact h
    · exact ih₁ h
    · exact ih₂ h

theorem node (v : Option Val) {z z' o o' : IdMap Val} (h₁ : SsaLe z z') (h₂ : SsaLe o o') :
    SsaLe (.node v z o) (.node v z' o') := by
  cases v with
  | none => exact .skip _ h₁ h₂
  | some v => exact .keep v h₁ h₂

theorem setBits (n : Nat) : ∀ {a b : IdMap Val} (_ : SsaLe a b) (k : Nat) (v : Option Val),
    SsaLe (IdMap.setBits n a k v) (IdMap.setBits n b k v) := by
  induction n with
  | zero => intro a b h k v; exact h
  | succ n ih =>
    intro a b h k v
    cases h with
    | empty =>
      cases b with
      | empty => simp only [IdMap.setBits]; split <;> exact refl _
      | node h z o =>
        simp only [IdMap.setBits]
        split
        · exact node _ (.empty _) (.empty _)
        · exact .skip _ (ih (.empty _) _ _) (.empty _)
        · exact .skip _ (.empty _) (ih (.empty _) _ _)
    | skip h' h₁ h₂ =>
      simp only [IdMap.setBits]
      split
      · exact node _ h₁ h₂
      · exact .skip _ (ih h₁ _ _) h₂
      · exact .skip _ h₁ (ih h₂ _ _)
    | keep w h₁ h₂ =>
      simp only [IdMap.setBits]
      split
      · exact node _ h₁ h₂
      · exact .keep _ (ih h₁ _ _) h₂
      · exact .keep _ h₁ (ih h₂ _ _)

theorem insert {a b : IdMap Val} (h : SsaLe a b) (k : Nat) (v : Val) : SsaLe (a.insert k v) (b.insert k v) :=
  setBits _ h k (some v)

end SsaLe

/-- The same frames, with extra SSA values on the right in those above `rest`. -/
inductive FramesLe (rest : List Frame) : List Frame → List Frame → Prop
  | rest : FramesLe rest rest rest
  | cons {f : Frame} {fs gs : List Frame} {m : IdMap Val} : SsaLe f.ssa m → FramesLe rest fs gs →
      FramesLe rest (f :: fs) ({ f with ssa := m } :: gs)

theorem FramesLe.refl : (fs : List Frame) → FramesLe [] fs fs
  | [] => .rest
  | _ :: fs => .cons (.refl _) (refl fs)

theorem FramesLe.same {rest : List Frame} (f : Frame) {fs gs : List Frame} (h : FramesLe rest fs gs) :
    FramesLe rest (f :: fs) (f :: gs) :=
  .cons (.refl _) h

theorem FramesLe.length {rest fs gs : List Frame} (h : FramesLe rest fs gs) : rest.length ≤ fs.length := by
  induction h with
  | rest => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_succ_of_le ih

theorem FramesLe.eq_rest {rest gs : List Frame} (h : FramesLe rest rest gs) : gs = rest := by
  generalize hf : rest = fs at h
  cases h with
  | rest => exact hf.symm ▸ rfl
  | cons _ h => subst hf; exact absurd h.length (Nat.not_succ_le_self _)

theorem SsaLe.trans {a b c : IdMap Val} (h : SsaLe a b) (h' : SsaLe b c) : SsaLe a c := by
  induction h generalizing c with
  | empty => exact .empty _
  | skip _ _ _ ih₁ ih₂ => cases h' with
    | skip _ h₁ h₂ => exact .skip _ (ih₁ h₁) (ih₂ h₂)
    | keep _ h₁ h₂ => exact .skip _ (ih₁ h₁) (ih₂ h₂)
  | keep _ _ _ ih₁ ih₂ => cases h' with
    | keep _ h₁ h₂ => exact .keep _ (ih₁ h₁) (ih₂ h₂)

theorem FramesLe.trans {a b c : List Frame} (h : FramesLe [] a b) (h' : FramesLe [] b c) : FramesLe [] a c := by
  induction h generalizing c with
  | rest => cases h'; exact .rest
  | cons h₁ _ ih => cases h' with
    | cons h₂ hr => exact .cons (h₁.trans h₂) (ih hr)

theorem FramesLe.sites {rest fs gs : List Frame} (h : FramesLe rest fs gs) :
    gs.map (fun fr => (fr.method, fr.pc)) = fs.map fun fr => (fr.method, fr.pc) := by
  induction h with
  | rest => rfl
  | cons _ _ ih => simp [ih]

/-- The same state, with extra SSA values on the right in the frames above `rest`. -/
def StateAbove (rest : List Frame) (s t : State) : Prop := ∃ gs, FramesLe rest s.frames gs ∧ t = { s with frames := gs }

/-- The same state, with extra SSA values on the right. -/
abbrev StateLe : State → State → Prop := StateAbove []

theorem StateLe.refl (s : State) : StateLe s s := ⟨_, .refl _, rfl⟩

def undef : String := "undefined SSA operand in lowered IR"
/-- The machine stopped because it read an SSA value that is not there. -/
def Undef (s : State) : Prop := s.control = .finished (.gap undef)

theorem evalArg_mono (w : World) (fr : Frame) {m : IdMap Val} (h : SsaLe fr.ssa m) (a : Arg) :
    evalArg w fr a = .gap undef ∨ evalArg w { fr with ssa := m } a = evalArg w fr a := by
  cases a with
  | ssa i =>
    simp only [evalArg]
    cases hv : fr.ssa[i - 1]? with
    | none => exact .inl rfl
    | some v => rw [show m[i - 1]? = some v from h.get hv]; exact .inr rfl
  | _ => exact .inr rfl

theorem evalArgs_mono (w : World) (fr : Frame) {m : IdMap Val} (h : SsaLe fr.ssa m) (as : List Arg) :
    as.mapM (evalArg w fr) = .gap undef ∨ as.mapM (evalArg w { fr with ssa := m }) = as.mapM (evalArg w fr) := by
  suffices ∀ acc, List.mapM.loop (evalArg w fr) as acc = .gap undef ∨
      List.mapM.loop (evalArg w { fr with ssa := m }) as acc = List.mapM.loop (evalArg w fr) as acc from this []
  induction as with
  | nil => intro acc; exact .inr rfl
  | cons a as ih =>
    intro acc
    simp only [List.mapM.loop]
    rcases evalArg_mono w fr h a with ha | ha
    · rw [ha]; exact .inl rfl
    · rw [ha]
      cases evalArg w fr a with
      | ok v => exact ih (v :: acc)
      | _ => exact .inr rfl

theorem evalRhs_mono (s : State) (fr : Frame) {m : IdMap Val} (h : SsaLe fr.ssa m) (rhs : Rhs) :
    evalRhs s fr rhs = .gap undef ∨ evalRhs s { fr with ssa := m } rhs = evalRhs s fr rhs := by
  cases rhs with
  | arg a =>
    rcases evalArg_mono s.world fr h a with ha | ha <;> simp only [evalRhs, ha]
    · exact .inl rfl
    · exact .inr trivial
  | copyast a =>
    rcases evalArg_mono s.world fr h a with ha | ha <;> simp only [evalRhs, ha]
    · exact .inl rfl
    · exact .inr trivial
  | call f as =>
    rcases evalArg_mono s.world fr h f with ha | ha <;> simp only [evalRhs, ha]
    · exact .inl rfl
    · cases evalArg s.world fr f with
      | ok v =>
        rcases evalArgs_mono s.world fr h as with hb | hb <;> simp only [hb]
        · exact .inl rfl
        · exact .inr trivial
      | _ => exact .inr rfl
  | new_ f as =>
    rcases evalArg_mono s.world fr h f with ha | ha <;> simp only [evalRhs, ha]
    · exact .inl rfl
    · cases evalArg s.world fr f with
      | ok v =>
        rcases evalArgs_mono s.world fr h as with hb | hb <;> simp only [hb]
        · exact .inl rfl
        · exact .inr trivial
      | _ => exact .inr rfl
  | splatnew f a =>
    rcases evalArg_mono s.world fr h f with ha | ha <;> simp only [evalRhs, ha]
    · exact .inl rfl
    · cases evalArg s.world fr f with
      | ok v =>
        rcases evalArg_mono s.world fr h a with hb | hb <;> simp only [hb]
        · exact .inl rfl
        · exact .inr trivial
      | _ => exact .inr rfl
  | foreigncall name lib ret as =>
    rcases evalArgs_mono s.world fr h as with hb | hb <;> simp only [evalRhs, hb]
    · exact .inl rfl
    · exact .inr rfl
  | _ => exact .inr rfl

theorem complete_mono {below : List Frame} {s : State} {gs : List Frame} (h : FramesLe below s.frames gs) (r : Result BuiltinAction) :
    StateAbove below (match r with | .ok a => completeAction s a | r => s.failure r)
      (match r with | .ok a => completeAction { s with frames := gs } a | r => State.failure { s with frames := gs } r) := by
  cases r with
  | ok a => cases a <;> exact ⟨gs, h, rfl⟩
  | _ => exact ⟨gs, h, rfl⟩

theorem complete_eq (s : State) (r : Result BuiltinAction) :
    s.complete r = (match r with | .ok a => completeAction s a | r => s.failure r) := by cases r <;> rfl

theorem stepStatement_mono (s : State) (fr : Frame) {m : IdMap Val} (h : SsaLe fr.ssa m) {below rest gs : List Frame}
    (hr : FramesLe below rest gs) (stmt : Stmt) :
    Undef (stepStatement { s with frames := fr :: rest } fr rest stmt) ∨
      StateAbove below (stepStatement { s with frames := fr :: rest } fr rest stmt)
        (stepStatement { s with frames := { fr with ssa := m } :: gs } { fr with ssa := m } gs stmt) := by
  have value (slot : Option Nat) (rhs : Rhs) :
      let f := { fr with resultSlot := slot }
      let a := { s with frames := f :: rest }
      let f' := { fr with ssa := m, resultSlot := slot }
      let b := { s with frames := f' :: gs }
      Undef (a.complete (evalRhs a f rhs)) ∨ StateAbove below (a.complete (evalRhs a f rhs)) (b.complete (evalRhs b f' rhs)) := by
    intro f a f' b
    have hb : evalRhs b f' rhs = evalRhs a f' rhs := by cases rhs <;> rfl
    rcases evalRhs_mono a f h rhs with hu | he
    · left; rw [hu]; rfl
    · right; rw [hb, show evalRhs a f' rhs = evalRhs a f rhs from he, complete_eq, complete_eq]
      exact complete_mono (s := a) (gs := f' :: gs) (.cons h hr) _
  have both : FramesLe below (fr :: rest) ({ fr with ssa := m } :: gs) := .cons h hr
  cases stmt with
  | eval rhs => exact value none rhs
  | assign i rhs => exact value (some i) rhs
  | goto dest => exact .inr ⟨_, .cons h hr, rfl⟩
  | nop => exact .inr ⟨_, .cons h hr, rfl⟩
  | newvar i => exact .inr ⟨_, .cons h hr, rfl⟩
  | unreachable => exact .inr ⟨_, both, rfl⟩
  | leave tokens => exact .inr ⟨_, .cons h hr, rfl⟩
  | gotoIfNot cond dest =>
    simp only [stepStatement]
    rcases evalArg_mono s.world fr h cond with hu | he
    · left; rw [hu]; rfl
    · right; rw [he]
      cases evalArg s.world fr cond with
      | ok v =>
        cases hb : asBool s.world v with
        | some b => simp only [hb]; exact ⟨_, .cons h hr, rfl⟩
        | none => simp only [hb]; cases typeError (α := Unit) s.world "if" (.dt s.world.wk.bool []) v <;> exact ⟨_, both, rfl⟩
      | _ => exact ⟨_, both, rfl⟩
  | ret a =>
    simp only [stepStatement]
    rcases evalArg_mono s.world fr h a with hu | he
    · left; rw [hu]; rfl
    · right; rw [he]
      cases evalArg s.world fr a with
      | ok v => exact ⟨_, hr, rfl⟩
      | _ => exact ⟨_, both, rfl⟩
  | popException a =>
    simp only [stepStatement]
    rcases evalArg_mono s.world fr h a with hu | he
    · left; rw [hu]; rfl
    · right; rw [he]
      cases evalArg s.world fr a with
      | ok v => cases hb : asNat v <;> simp only [hb] <;> first | exact ⟨_, .cons h hr, rfl⟩ | exact ⟨_, both, rfl⟩
      | _ => exact ⟨_, both, rfl⟩
  | enter dest scope =>
    have stored (v : Val) (hs : List Handler) :
        FramesLe below ({ fr.store v with handlers := hs } :: rest) ({ ({ fr with ssa := m } : Frame).store v with handlers := hs } :: gs) :=
      .cons (h.insert _ _) hr
    cases scope with
    | none => exact .inr ⟨_, stored _ _, rfl⟩
    | some a =>
      simp only [stepStatement]
      rcases evalArg_mono s.world fr h a with hu | he
      · left; rw [hu]; rfl
      · right; rw [he]
        cases evalArg s.world fr a with
        | ok v => exact ⟨_, stored _ _, rfl⟩
        | _ => exact ⟨_, both, rfl⟩

theorem failed {α : Type} {w cfg heap exceptions scope control muladds nextTVar bindings} {below fs gs : List Frame}
    (h : FramesLe below fs gs) (r : Result α) :
    StateAbove below (State.failure ⟨w, cfg, heap, fs, exceptions, scope, control, muladds, nextTVar, bindings⟩ r)
      (State.failure ⟨w, cfg, heap, gs, exceptions, scope, control, muladds, nextTVar, bindings⟩ r) := by
  cases r <;> exact ⟨gs, h, rfl⟩

private theorem stepWorldCall_mono {below : List Frame} {s : State} {fs : List Frame}
    (hf : FramesLe below s.frames fs) (world f : Val) (args : List Val) :
    StateAbove below (stepWorldCall s world f args) (stepWorldCall { s with frames := fs } world f args) := by
  have fail : ∀ r : Result Unit, StateAbove below (s.failure r) (State.failure { s with frames := fs } r) :=
    fun r => by cases r <;> exact ⟨fs, hf, rfl⟩
  unfold stepWorldCall
  split
  · split
    · exact fail _
    · split
      · exact fail _
      · exact ⟨fs, hf, rfl⟩
  · exact fail _

private theorem stepModify_mono (f : Frame) {m : IdMap Val} (h : SsaLe f.ssa m)
    {below rest gs : List Frame} (hr : FramesLe below rest gs)
    (w : World) (cfg : Config) (heap : Heap) (exceptions : List Val) (scope : Val) (control : Control)
    (muladds : Nat) (nextTVar : Nat) (bindings : List (Nat × Nat))
    (op : Builtin) (args : List Val) :
    StateAbove below
      (stepModify ⟨w, cfg, heap, f :: rest, exceptions, scope, control, muladds, nextTVar, bindings⟩ op args)
      (stepModify ⟨w, cfg, heap, { f with ssa := m } :: gs, exceptions, scope, control, muladds, nextTVar, bindings⟩ op args) := by
  unfold stepModify
  dsimp only
  split
  · exact ⟨_, .same _ (.cons h hr), rfl⟩
  · exact failed (.cons h hr) _

private theorem stepGlobal_mono {below : List Frame} {s : State} {fs : List Frame}
    (hf : FramesLe below s.frames fs) (op : Builtin) (args : List Val) :
    StateAbove below (stepGlobal s op args) (stepGlobal { s with frames := fs } op args) := by
  unfold stepGlobal
  dsimp only
  split
  · rename_i a b _
    exact complete_mono (s := { s with bindings := b }) hf (.ok a)
  · exact failed hf _

theorem step_top {below fs gs : List Frame} (f : Frame) {m : IdMap Val} (h : SsaLe f.ssa m) (hr : FramesLe below fs gs)
    (w : World) (cfg : Config) (heap : Heap) (exceptions : List Val) (scope : Val) (control : Control) (muladds : Nat)
    (nextTVar : Nat) (bindings : List (Nat × Nat)) :
    Undef (step ⟨w, cfg, heap, f :: fs, exceptions, scope, control, muladds, nextTVar, bindings⟩) ∨
      StateAbove below (step ⟨w, cfg, heap, f :: fs, exceptions, scope, control, muladds, nextTVar, bindings⟩)
        (step ⟨w, cfg, heap, { f with ssa := m } :: gs, exceptions, scope, control, muladds, nextTVar, bindings⟩) := by
  have hf := FramesLe.cons h hr
  cases control with
  | finished o => exact .inr ⟨_, hf, rfl⟩
  | returning v => exact .inr ⟨_, .cons (h.insert _ _) hr, rfl⟩
  | unwinding e =>
    right
    simp only [step]
    cases f.handlers with
    | nil => exact ⟨_, hr, rfl⟩
    | cons k ks => simp only []; split <;> exact ⟨_, .cons h hr, rfl⟩
  | running =>
    simp only [step]
    split
    · exact .inr ⟨_, .cons h hr, rfl⟩
    · cases f.body.code[f.pc - 1]? with
      | none => right; cases errorResult (α := Unit) w "`body` expression must terminate in `return`. Use `block` instead." <;> exact ⟨_, .cons h hr, rfl⟩
      | some stmt => exact stepStatement_mono ⟨w, cfg, heap, [], exceptions, scope, .running, muladds, nextTVar, bindings⟩ f h hr stmt
  | call f args =>
    right
    have hsites := hf.sites
    unfold step
    simp only []
    split
    all_goals try (rename_i heq; cases heq)
    all_goals try (exact ⟨_, hf, rfl⟩)
    all_goals try (exact stepWorldCall_mono hf _ _ _)
    all_goals try (exact stepModify_mono f h hr w cfg heap exceptions scope _ muladds nextTVar bindings _ _)
    all_goals try (exact stepGlobal_mono hf _ _)
    all_goals try contradiction
    case h_11.refl iterate f args =>
      cases splitApply w heap cfg args with
      | ok r =>
        obtain ⟨xs, rest⟩ := r
        cases rest with
        | none => exact ⟨_, hf, rfl⟩
        | some r =>
          cases hp : tupleVal w heap xs with
          | ok pre => simp only [hp]; exact ⟨_, .same _ (.cons h hr), rfl⟩
          | _ => simp only [hp]; exact failed (.cons h hr) _
      | _ => exact failed hf _
    case h_22.refl =>
      simp only [State.site, hsites]
      generalize (_ == Builtin.muladd_float) = c
      cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (generalize builtin w heap cfg _ _ _ _ = r
         cases r with
         | ok a => cases a <;> exact ⟨_, hf, rfl⟩
         | _ => exact ⟨_, hf, rfl⟩)
    all_goals
      repeat' split
      all_goals first
        | exact ⟨_, hf, rfl⟩
        | exact ⟨_, .same _ hf, rfl⟩
        | exact failed hf _
        | (exfalso; simp_all; done)

/-- Once the frames above `rest` are gone, both states are equal, and stay so. -/
theorem step_mono {rest : List Frame} {s t : State} (h : StateAbove rest s t) :
    Undef (step s) ∨ t = s ∨ StateAbove rest (step s) (step t) := by
  obtain ⟨gs, hf, rfl⟩ := h
  obtain ⟨w, cfg, heap, frames, exceptions, scope, control, muladds, nextTVar, bindings⟩ := s
  cases hf with
  | rest => exact .inr (.inl rfl)
  | cons h hr => exact (step_top _ h hr w cfg heap exceptions scope control muladds nextTVar bindings).imp_right .inr

/-! ## Whole runs -/

theorem run_undef {s : State} (h : Undef s) (n : Nat) : Undef (run n s) := by
  rw [run_finished n s _ h]; exact h

theorem run_above {rest : List Frame} {s t : State} (h : StateAbove rest s t) (n : Nat) :
    Undef (run n s) ∨ run n t = run n s ∨ StateAbove rest (run n s) (run n t) := by
  induction n generalizing s t with
  | zero => exact .inr (.inr h)
  | succ n ih =>
    have hc : t.control = s.control := by obtain ⟨gs, _, rfl⟩ := h; rfl
    cases hs : s.control with
    | finished o => right; right; rw [run_finished _ s o hs, run_finished _ t o (hc.trans hs)]; exact h
    | _ =>
      rcases step_mono h with hu | rfl | hl
      · left; simp only [run, hs]; exact run_undef hu n
      · exact .inr (.inl rfl)
      · simp only [run, hs, hc]; exact ih hl

theorem run_mono {s t : State} (h : StateLe s t) (n : Nat) : Undef (run n s) ∨ StateLe (run n s) (run n t) := by
  rcases run_above h n with h | h | h
  · exact .inl h
  · right; rw [h]; exact .refl _
  · exact .inr h

/-- A run that gets back to the frames `rest` does so with extra SSA values too, and to the same state. -/
theorem run_back {s t : State} {n : Nat} (h : StateAbove (run n s).frames s t) (hc : ∀ o, (run n s).control ≠ .finished o) :
    run n t = run n s := by
  rcases run_above h n with hu | h | ⟨gs, hf, ht⟩
  · exact absurd hu (hc _)
  · exact h
  · rw [ht, hf.eq_rest]

theorem stateAbove {w cfg heap} (f : Frame) (m : IdMap Val) {rest exceptions scope control muladds nextTVar bindings}
    (h : SsaLe f.ssa m) :
    StateAbove rest ⟨w, cfg, heap, f :: rest, exceptions, scope, control, muladds, nextTVar, bindings⟩
      ⟨w, cfg, heap, { f with ssa := m } :: rest, exceptions, scope, control, muladds, nextTVar, bindings⟩ :=
  ⟨_, .cons h .rest, rfl⟩

theorem stateLe {w cfg heap} (f : Frame) (m : IdMap Val) {rest exceptions scope control muladds nextTVar bindings}
    (h : SsaLe f.ssa m) :
    StateLe ⟨w, cfg, heap, f :: rest, exceptions, scope, control, muladds, nextTVar, bindings⟩
      ⟨w, cfg, heap, { f with ssa := m } :: rest, exceptions, scope, control, muladds, nextTVar, bindings⟩ :=
  ⟨_, .cons h (.refl _), rfl⟩

end J2L.Import
