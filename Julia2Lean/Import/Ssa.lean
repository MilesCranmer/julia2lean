import Julia2Lean.Import.DeadSlots

/-!
# Extra SSA values and dead slots never matter

A Julia frame keeps the SSA values of earlier loop passes, although lowered code never
reads them again. `step_mono` proves once, for every step of the machine, that a state
with extra SSA values and other values in dead slots does the same as the state without
them, unless the latter stops with the model gap "undefined SSA operand". So a loop can
be described by its state at the first visit to its head.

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

/-- Where a frame is: before its statement, in a call that the statement made, or at an end that reads no slot. -/
inductive Stage where
  | running | waiting | over

def stageOf : Control → Stage
  | .running => .running
  | .call .. | .returning _ => .waiting
  | .unwinding _ | .finished _ => .over

/-- The frame's code never reads the slot with the key `k` again before it assigns it. -/
def Spare (stage : Stage) (f : Frame) (k : Nat) : Prop := match stage with
  | .running => Dead f.body k f.pc
  | .waiting => f.resultSlot.map (· - 1) = some k ∨ Dead f.body k (f.pc + 1)
  | .over => True

/-- The slots `n` differ from those of `f` only in spare ones. -/
def SlotsLe (stage : Stage) (f : Frame) (n : IdMap Val) : Prop :=
  ∀ k, n.get? k = f.slots.get? k ∨ (f.handlers = [] ∧ Spare stage f k)

theorem SlotsLe.refl (stage : Stage) (f : Frame) : SlotsLe stage f f.slots := fun _ => .inl rfl

theorem SlotsLe.over {stage : Stage} {f : Frame} {n : IdMap Val} (h : SlotsLe stage f n) : SlotsLe .over f n :=
  fun k => (h k).imp_right fun h => ⟨h.1, trivial⟩

/-- The same frames, with extra SSA values and other spare slots on the right in those above `rest`. -/
inductive FramesLe (rest : List Frame) : Stage → List Frame → List Frame → Prop
  | rest {stage : Stage} : FramesLe rest stage rest rest
  | cons {stage : Stage} {f : Frame} {fs gs : List Frame} {m n : IdMap Val} : SsaLe f.ssa m → SlotsLe stage f n →
      FramesLe rest .waiting fs gs → FramesLe rest stage (f :: fs) ({ f with ssa := m, slots := n } :: gs)

theorem FramesLe.refl {stage : Stage} : (fs : List Frame) → FramesLe [] stage fs fs
  | [] => .rest
  | _ :: fs => .cons (.refl _) (.refl _ _) (refl fs)

theorem FramesLe.same {rest : List Frame} {stage : Stage} (f : Frame) {fs gs : List Frame} (h : FramesLe rest .waiting fs gs) :
    FramesLe rest stage (f :: fs) (f :: gs) :=
  .cons (.refl _) (.refl _ _) h

theorem FramesLe.over {rest : List Frame} {stage : Stage} {fs gs : List Frame} (h : FramesLe rest stage fs gs) :
    FramesLe rest .over fs gs := by
  cases h with
  | rest => exact .rest
  | cons h hn hr => exact .cons h hn.over hr

theorem FramesLe.length {rest fs gs : List Frame} {stage : Stage} (h : FramesLe rest stage fs gs) : rest.length ≤ fs.length := by
  induction h with
  | rest => exact Nat.le_refl _
  | cons _ _ _ ih => exact Nat.le_succ_of_le ih

theorem FramesLe.eq_rest {rest gs : List Frame} {stage : Stage} (h : FramesLe rest stage rest gs) : gs = rest := by
  generalize hf : rest = fs at h
  cases h with
  | rest => exact hf.symm ▸ rfl
  | cons _ _ h => subst hf; exact absurd h.length (Nat.not_succ_le_self _)

theorem SsaLe.trans {a b c : IdMap Val} (h : SsaLe a b) (h' : SsaLe b c) : SsaLe a c := by
  induction h generalizing c with
  | empty => exact .empty _
  | skip _ _ _ ih₁ ih₂ => cases h' with
    | skip _ h₁ h₂ => exact .skip _ (ih₁ h₁) (ih₂ h₂)
    | keep _ h₁ h₂ => exact .skip _ (ih₁ h₁) (ih₂ h₂)
  | keep _ _ _ ih₁ ih₂ => cases h' with
    | keep _ h₁ h₂ => exact .keep _ (ih₁ h₁) (ih₂ h₂)

theorem FramesLe.trans {a b c : List Frame} {stage : Stage} (h : FramesLe [] stage a b) (h' : FramesLe [] stage b c) :
    FramesLe [] stage a c := by
  induction h generalizing c with
  | rest => cases h'; exact .rest
  | cons h₁ hn _ ih => cases h' with
    | cons h₂ hk hr => exact .cons (h₁.trans h₂) (fun k => (hk k).elim (fun h => h ▸ hn k) .inr) (ih hr)

theorem FramesLe.sites {rest fs gs : List Frame} {stage : Stage} (h : FramesLe rest stage fs gs) :
    gs.map (fun fr => (fr.method, fr.pc)) = fs.map fun fr => (fr.method, fr.pc) := by
  induction h with
  | rest => rfl
  | cons _ _ _ ih => simp [ih]

/-- The same state, with extra SSA values and other spare slots on the right in the frames above `rest`. -/
def StateAbove (rest : List Frame) (s t : State) : Prop :=
  ∃ gs, FramesLe rest (stageOf s.control) s.frames gs ∧ t = { s with frames := gs }

/-- The same state, with extra SSA values and other spare slots on the right. -/
abbrev StateLe : State → State → Prop := StateAbove []

theorem StateLe.refl (s : State) : StateLe s s := ⟨_, .refl _, rfl⟩

def undef : String := "undefined SSA operand in lowered IR"
/-- The machine stopped because it read an SSA value that is not there. -/
def Undef (s : State) : Prop := s.control = .finished (.gap undef)

/-- The slots `n` have the values of `fr` in all slots among the operands `as`. -/
def Agree (fr : Frame) (n : IdMap Val) (as : List Arg) : Prop := ∀ i, .slot i ∈ as → n.get? (i - 1) = fr.slots.get? (i - 1)

theorem evalArg_mono (w : World) (fr : Frame) {m n : IdMap Val} (h : SsaLe fr.ssa m) (a : Arg) (hn : Agree fr n [a]) :
    evalArg w fr a = .gap undef ∨ evalArg w { fr with ssa := m, slots := n } a = evalArg w fr a := by
  cases a with
  | ssa i =>
    simp only [evalArg]
    cases hv : fr.ssa[i - 1]? with
    | none => exact .inl rfl
    | some v => rw [show m[i - 1]? = some v from h.get hv]; exact .inr rfl
  | slot i =>
    right
    simp only [evalArg]
    rw [show n[i - 1]? = fr.slots[i - 1]? from hn i (List.mem_singleton.mpr rfl)]
  | _ => exact .inr rfl

theorem evalArgs_mono (w : World) (fr : Frame) {m n : IdMap Val} (h : SsaLe fr.ssa m) (as : List Arg) (hn : Agree fr n as) :
    as.mapM (evalArg w fr) = .gap undef ∨
      as.mapM (evalArg w { fr with ssa := m, slots := n }) = as.mapM (evalArg w fr) := by
  suffices ∀ acc, List.mapM.loop (evalArg w fr) as acc = .gap undef ∨
      List.mapM.loop (evalArg w { fr with ssa := m, slots := n }) as acc = List.mapM.loop (evalArg w fr) as acc from this []
  induction as with
  | nil => intro acc; exact .inr rfl
  | cons a as ih =>
    intro acc
    simp only [List.mapM.loop]
    rcases evalArg_mono w fr h a (fun i hi => hn i (by simp_all)) with ha | ha
    · rw [ha]; exact .inl rfl
    · rw [ha]
      cases evalArg w fr a with
      | ok v => exact ih (fun i hi => hn i (List.mem_cons_of_mem _ hi)) (v :: acc)
      | _ => exact .inr rfl

theorem evalRhs_mono (s : State) (fr : Frame) {m n : IdMap Val} (h : SsaLe fr.ssa m) (rhs : Rhs)
    (hn : Agree fr n (Rhs.operands rhs)) :
    evalRhs s fr rhs = .gap undef ∨ evalRhs s { fr with ssa := m, slots := n } rhs = evalRhs s fr rhs := by
  have one {a : Arg} (ha : a ∈ (Rhs.operands rhs)) : Agree fr n [a] := fun i hi => hn i (by rwa [List.mem_singleton.mp hi])
  have many {a : Arg} {as : List Arg} (ha : (Rhs.operands rhs) = a :: as) : Agree fr n as :=
    fun i hi => hn i (ha ▸ List.mem_cons_of_mem _ hi)
  cases rhs with
  | isdefinedSlot i =>
    right
    simp only [evalRhs]
    rw [show n[i - 1]? = fr.slots[i - 1]? from hn i (List.mem_singleton.mpr rfl)]
  | arg a =>
    rcases evalArg_mono s.world fr h a (one (by simp [Rhs.operands])) with ha | ha <;> simp only [evalRhs, ha]
    · exact .inl rfl
    · exact .inr trivial
  | copyast a =>
    rcases evalArg_mono s.world fr h a (one (by simp [Rhs.operands])) with ha | ha <;> simp only [evalRhs, ha]
    · exact .inl rfl
    · exact .inr trivial
  | call f as =>
    rcases evalArg_mono s.world fr h f (one (by simp [Rhs.operands])) with ha | ha <;> simp only [evalRhs, ha]
    · exact .inl rfl
    · cases evalArg s.world fr f with
      | ok v =>
        rcases evalArgs_mono s.world fr h as (many rfl) with hb | hb <;> simp only [hb]
        · exact .inl rfl
        · exact .inr trivial
      | _ => exact .inr rfl
  | new_ f as =>
    rcases evalArg_mono s.world fr h f (one (by simp [Rhs.operands])) with ha | ha <;> simp only [evalRhs, ha]
    · exact .inl rfl
    · cases evalArg s.world fr f with
      | ok v =>
        rcases evalArgs_mono s.world fr h as (many rfl) with hb | hb <;> simp only [hb]
        · exact .inl rfl
        · exact .inr trivial
      | _ => exact .inr rfl
  | splatnew f a =>
    rcases evalArg_mono s.world fr h f (one (by simp [Rhs.operands])) with ha | ha <;> simp only [evalRhs, ha]
    · exact .inl rfl
    · cases evalArg s.world fr f with
      | ok v =>
        rcases evalArg_mono s.world fr h a (one (by simp [Rhs.operands])) with hb | hb <;> simp only [hb]
        · exact .inl rfl
        · exact .inr trivial
      | _ => exact .inr rfl
  | foreigncall name lib ret as =>
    rcases evalArgs_mono s.world fr h as hn with hb | hb <;> simp only [evalRhs, hb]
    · exact .inl rfl
    · exact .inr rfl
  | _ => exact .inr rfl

theorem complete_mono {below : List Frame} {s : State} {gs : List Frame} (h : FramesLe below .waiting s.frames gs)
    (r : Result BuiltinAction) :
    StateAbove below (match r with | .ok a => completeAction s a | r => s.failure r)
      (match r with | .ok a => completeAction { s with frames := gs } a | r => State.failure { s with frames := gs } r) := by
  cases r with
  | ok a => cases a <;> exact ⟨gs, h, rfl⟩
  | _ => exact ⟨gs, h.over, rfl⟩

theorem complete_eq (s : State) (r : Result BuiltinAction) :
    s.complete r = (match r with | .ok a => completeAction s a | r => s.failure r) := by cases r <;> rfl

/-- From a statement that assigns no slot to one that can follow it. -/
private theorem SlotsLe.go {fr : Frame} {n : IdMap Val} {stmt : Stmt} (hn : SlotsLe .running fr n)
    (hs : fr.body.code[fr.pc - 1]? = some stmt) {d : Nat} (hd : d ∈ Stmt.next fr.pc stmt) (hw : Stmt.slot? stmt = none) :
    SlotsLe .running { fr with pc := d } n :=
  fun k => (hn k).imp_right fun h => ⟨h.1, (h.2.next hs hd).resolve_left (by simp [hw])⟩

/-- A value that returns to a waiting frame goes to the same slot of both. -/
private theorem SlotsLe.store {fr : Frame} {n : IdMap Val} (m : IdMap Val) (hn : SlotsLe .waiting fr n) (v : Val) :
    SlotsLe .running (fr.store v) (({ fr with ssa := m, slots := n } : Frame).store v).slots := by
  intro k
  cases hr : fr.resultSlot with
  | none =>
    simp only [Frame.store, hr]
    exact (hn k).imp_right fun h => ⟨h.1, h.2.resolve_left (by simp [hr])⟩
  | some i =>
    simp only [Frame.store, hr]
    rcases hn k with h | ⟨h₀, h | h⟩
    · exact .inl (IdMap.get?_set_congr _ (.inr h))
    · refine .inl (IdMap.get?_set_congr _ (.inl ?_))
      simpa [hr, eq_comm] using h
    · exact .inr ⟨h₀, h⟩

private theorem SlotsLe.store_same {fr : Frame} {n : IdMap Val} (m : IdMap Val) (hn : ∀ k, n.get? k = fr.slots.get? k) (v : Val)
    (hs : List Handler) :
    SlotsLe .running { fr.store v with handlers := hs } (({ fr with ssa := m, slots := n } : Frame).store v).slots := by
  intro k
  left
  cases hr : fr.resultSlot <;> simp only [Frame.store, hr]
  · exact hn k
  · exact IdMap.get?_set_congr _ (.inr (hn k))

theorem stepStatement_mono (s : State) (fr : Frame) {m n : IdMap Val} (h : SsaLe fr.ssa m) (hn : SlotsLe .running fr n)
    {below rest gs : List Frame} (hr : FramesLe below .waiting rest gs) (stmt : Stmt) (hs : fr.body.code[fr.pc - 1]? = some stmt)
    (hc : s.control = .running) :
    Undef (stepStatement { s with frames := fr :: rest } fr rest stmt) ∨
      StateAbove below (stepStatement { s with frames := fr :: rest } fr rest stmt)
        (stepStatement { s with frames := { fr with ssa := m, slots := n } :: gs } { fr with ssa := m, slots := n } gs stmt) := by
  obtain ⟨w, cfg, heap, frames, exceptions, scope, control, choices, nextTVar, bindings⟩ := s
  subst hc
  let s : State := ⟨w, cfg, heap, frames, exceptions, scope, .running, choices, nextTVar, bindings⟩
  have reads : Agree fr n (Stmt.operands stmt) := fun i hi => (hn (i - 1)).resolve_right fun hd => hd.2.unread hs i hi rfl
  have read {a : Arg} (ha : a ∈ Stmt.operands stmt) : Agree fr n [a] := fun i hi => reads i (by rwa [List.mem_singleton.mp hi])
  have value (slot : Option Nat) (rhs : Rhs) (ho : Stmt.operands stmt = Rhs.operands rhs)
      (hw : Stmt.slot? stmt = slot.map (· - 1)) (hp : fr.pc + 1 ∈ Stmt.next fr.pc stmt) :
      let f := { fr with resultSlot := slot }
      let a := { s with frames := f :: rest }
      let f' := { fr with ssa := m, slots := n, resultSlot := slot }
      let b := { s with frames := f' :: gs }
      let next := { a with choiceCount := rhs.nextChoice a.choiceCount }
      Undef (next.complete (evalRhs a f rhs)) ∨ StateAbove below (next.complete (evalRhs a f rhs))
        ({ b with choiceCount := rhs.nextChoice b.choiceCount }.complete (evalRhs b f' rhs)) := by
    intro f a f' b next
    have hb : evalRhs b f' rhs = evalRhs a f' rhs := by cases rhs <;> rfl
    have hf : SlotsLe .waiting f n := fun k => (hn k).imp_right fun hd => ⟨hd.1, (hd.2.next hs hp).imp_left (hw ▸ ·)⟩
    rcases evalRhs_mono a f h rhs (ho ▸ reads) with hu | he
    · left; rw [hu]; rfl
    · right; rw [hb, show evalRhs a f' rhs = evalRhs a f rhs from he, complete_eq, complete_eq]
      exact complete_mono (s := next) (gs := f' :: gs) (.cons h hf hr) _
  have both : FramesLe below .over (fr :: rest) ({ fr with ssa := m, slots := n } :: gs) := .cons h hn.over hr
  cases stmt with
  | eval rhs => exact value none rhs rfl rfl (by simp [Stmt.next])
  | assign i rhs => exact value (some i) rhs rfl rfl (by simp [Stmt.next])
  | goto dest => exact .inr ⟨_, .cons h (hn.go hs (by simp [Stmt.next]) rfl) hr, rfl⟩
  | nop => exact .inr ⟨_, .cons h (hn.go hs (by simp [Stmt.next]) rfl) hr, rfl⟩
  | newvar i =>
    refine .inr ⟨{ fr with ssa := m, slots := n.set (i - 1) none, pc := fr.pc + 1 } :: gs,
      .cons (f := { fr with slots := fr.slots.set (i - 1) none, pc := fr.pc + 1 }) h (fun k => ?_) hr, rfl⟩
    rcases hn k with he | ⟨h₀, hd⟩
    · exact .inl (IdMap.get?_set_congr _ (.inr he))
    · rcases hd.next hs (r := fr.pc + 1) (by simp [Stmt.next]) with hk | hd
      · exact .inl (IdMap.get?_set_congr _ (.inl (by simpa [Stmt.slot?, eq_comm] using hk)))
      · exact .inr ⟨h₀, hd⟩
  | unreachable => exact .inr ⟨_, both, rfl⟩
  | leave tokens =>
    refine .inr ⟨_, .cons (f := { fr with handlers := fr.handlers.drop _, pc := fr.pc + 1 }) (n := n) h (fun k => ?_) hr, rfl⟩
    exact (hn.go hs (d := fr.pc + 1) (by simp [Stmt.next]) rfl k).imp_right fun hd => ⟨by simp [show fr.handlers = [] from hd.1], hd.2⟩
  | gotoIfNot cond dest =>
    simp only [stepStatement]
    rcases evalArg_mono s.world fr h cond (read (by simp [Stmt.operands])) with hu | he
    · left; rw [hu]; rfl
    · right; rw [he]
      cases evalArg w fr cond with
      | ok v =>
        cases hb : asBool w v with
        | some b =>
          simp only [hb]
          refine ⟨_, .cons h (hn.go hs (d := if b then fr.pc + 1 else dest) ?_ rfl) hr, rfl⟩
          cases b <;> simp [Stmt.next]
        | none => simp only [hb]; cases typeError (α := Unit) w "if" (.dt w.wk.bool []) v <;> exact ⟨_, both, rfl⟩
      | _ => exact ⟨_, both, rfl⟩
  | ret a =>
    simp only [stepStatement]
    rcases evalArg_mono s.world fr h a (read (by simp [Stmt.operands])) with hu | he
    · left; rw [hu]; rfl
    · right; rw [he]
      cases evalArg s.world fr a with
      | ok v => exact ⟨_, hr, rfl⟩
      | _ => exact ⟨_, both, rfl⟩
  | popException a =>
    simp only [stepStatement]
    rcases evalArg_mono s.world fr h a (read (by simp [Stmt.operands])) with hu | he
    · left; rw [hu]; rfl
    · right; rw [he]
      cases evalArg s.world fr a with
      | ok v =>
        cases hb : asNat v <;> simp only [hb] <;>
          first | exact ⟨_, .cons h (hn.go hs (by simp [Stmt.next]) rfl) hr, rfl⟩ | exact ⟨_, both, rfl⟩
      | _ => exact ⟨_, both, rfl⟩
  | enter dest scope =>
    have same (k : Nat) : n.get? k = fr.slots.get? k := (hn k).resolve_right fun hd => hd.2.enter hs _ _ rfl
    have stored (v : Val) (hs : List Handler) :
        FramesLe below .running ({ fr.store v with handlers := hs } :: rest)
          ({ ({ fr with ssa := m, slots := n } : Frame).store v with handlers := hs } :: gs) :=
      .cons (h.insert _ _) (.store_same m same v hs) hr
    cases scope with
    | none => exact .inr ⟨_, stored _ _, rfl⟩
    | some a =>
      simp only [stepStatement]
      rcases evalArg_mono s.world fr h a (read (by simp [Stmt.operands])) with hu | he
      · left; rw [hu]; rfl
      · right; rw [he]
        cases evalArg s.world fr a with
        | ok v => exact ⟨_, stored _ _, rfl⟩
        | _ => exact ⟨_, both, rfl⟩

theorem failed {α : Type} {w cfg heap exceptions scope control muladds nextTVar bindings} {below fs gs : List Frame} {stage : Stage}
    (h : FramesLe below stage fs gs) (r : Result α) :
    StateAbove below (State.failure ⟨w, cfg, heap, fs, exceptions, scope, control, muladds, nextTVar, bindings⟩ r)
      (State.failure ⟨w, cfg, heap, gs, exceptions, scope, control, muladds, nextTVar, bindings⟩ r) := by
  cases r <;> exact ⟨gs, h.over, rfl⟩

private theorem stepWorldCall_mono {below : List Frame} {s : State} {fs : List Frame}
    (hf : FramesLe below .waiting s.frames fs) (world f : Val) (args : List Val) :
    StateAbove below (stepWorldCall s world f args) (stepWorldCall { s with frames := fs } world f args) := by
  have fail : ∀ r : Result Unit, StateAbove below (s.failure r) (State.failure { s with frames := fs } r) :=
    fun r => by cases r <;> exact ⟨fs, hf.over, rfl⟩
  unfold stepWorldCall
  split
  · split
    · exact fail _
    · split
      · exact fail _
      · exact ⟨fs, hf, rfl⟩
  · exact fail _

private theorem stepModify_mono (f : Frame) {m n : IdMap Val} (h : SsaLe f.ssa m) (hn : SlotsLe .waiting f n)
    {below rest gs : List Frame} (hr : FramesLe below .waiting rest gs)
    (w : World) (cfg : Config) (heap : Heap) (exceptions : List Val) (scope : Val) (control : Control)
    (muladds : ChoiceCount) (nextTVar : Nat) (bindings : List (Nat × Nat))
    (op : Builtin) (args : List Val) :
    StateAbove below
      (stepModify ⟨w, cfg, heap, f :: rest, exceptions, scope, control, muladds, nextTVar, bindings⟩ op args)
      (stepModify ⟨w, cfg, heap, { f with ssa := m, slots := n } :: gs, exceptions, scope, control, muladds, nextTVar, bindings⟩ op args) := by
  unfold stepModify
  dsimp only
  by_cases hlocal : ((LocalOp.builtin op).unsupported && cfg.localOnly) = true
  · simp only [hlocal, ↓reduceIte]; exact ⟨_, .cons h hn.over hr, rfl⟩
  simp only [hlocal]
  split
  · exact ⟨_, .same _ (.cons h hn hr), rfl⟩
  · exact failed (.cons h hn hr) _

private theorem stepGlobal_mono {below : List Frame} {s : State} {fs : List Frame}
    (hf : FramesLe below .waiting s.frames fs) (op : Builtin) (args : List Val) :
    StateAbove below (stepGlobal s op args) (stepGlobal { s with frames := fs } op args) := by
  unfold stepGlobal
  dsimp only
  by_cases hlocal : ((LocalOp.builtin op).unsupported && s.config.localOnly) = true
  · simp only [hlocal, ↓reduceIte]; exact ⟨_, hf.over, rfl⟩
  simp only [hlocal]
  split
  · rename_i a b _
    exact complete_mono (s := { s with bindings := b }) hf (.ok a)
  · exact failed hf _

theorem step_top {below fs gs : List Frame} (f : Frame) {m n : IdMap Val} (h : SsaLe f.ssa m) (hr : FramesLe below .waiting fs gs)
    (w : World) (cfg : Config) (heap : Heap) (exceptions : List Val) (scope : Val) (control : Control)
    (hn : SlotsLe (stageOf control) f n) (muladds : ChoiceCount) (nextTVar : Nat) (bindings : List (Nat × Nat)) :
    Undef (step ⟨w, cfg, heap, f :: fs, exceptions, scope, control, muladds, nextTVar, bindings⟩) ∨
      StateAbove below (step ⟨w, cfg, heap, f :: fs, exceptions, scope, control, muladds, nextTVar, bindings⟩)
        (step ⟨w, cfg, heap, { f with ssa := m, slots := n } :: gs, exceptions, scope, control, muladds, nextTVar, bindings⟩) := by
  have hf := FramesLe.cons h hn hr
  cases control with
  | finished o => exact .inr ⟨_, hf, rfl⟩
  | returning v => exact .inr ⟨_, .cons (h.insert _ _) (hn.store m v) hr, rfl⟩
  | unwinding e =>
    right
    simp only [step]
    cases hk : f.handlers with
    | nil => exact ⟨_, hr.over, rfl⟩
    | cons k ks =>
      have same (j : Nat) : n.get? j = f.slots.get? j := (hn j).resolve_right fun hd => by simp [hk] at hd
      simp only []
      split <;> exact ⟨_, .cons h (fun j => .inl (same j)) hr, rfl⟩
  | running =>
    simp only [step]
    split
    · exact .inr ⟨_, hf.over, rfl⟩
    · cases hs : f.body.code[f.pc - 1]? with
      | none => right; cases errorResult (α := Unit) w "`body` expression must terminate in `return`. Use `block` instead." <;> exact ⟨_, hf.over, rfl⟩
      | some stmt => exact stepStatement_mono ⟨w, cfg, heap, [], exceptions, scope, .running, muladds, nextTVar, bindings⟩ f h hn hr stmt hs rfl
  | call f args =>
    right
    have hsites := hf.sites
    unfold step
    simp only []
    split
    all_goals try (rename_i heq; cases heq)
    all_goals try (exact ⟨_, hf, rfl⟩)
    all_goals try (exact stepWorldCall_mono hf _ _ _)
    all_goals try (exact stepModify_mono f h hn hr w cfg heap exceptions scope _ muladds nextTVar bindings _ _)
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
          | ok pre => simp only [hp]; exact ⟨_, .same _ hf, rfl⟩
          | _ => simp only [hp]; exact failed hf _
      | _ => exact failed hf _
    case h_22.refl =>
      simp only [State.site, hsites]
      generalize builtin w heap _ _ _ _ _ = r
      cases r with
      | ok a => cases a <;> exact ⟨_, hf, rfl⟩
      | _ => exact ⟨_, hf.over, rfl⟩
    all_goals
      repeat' split
      all_goals first
        | exact ⟨_, hf, rfl⟩
        | exact ⟨_, hf.over, rfl⟩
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
  | cons h hn hr => exact (step_top _ h hr w cfg heap exceptions scope control hn muladds nextTVar bindings).imp_right .inr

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
  ⟨_, .cons h (.refl _ _) .rest, rfl⟩

theorem stateLe {w cfg heap} (f : Frame) (m : IdMap Val) {rest exceptions scope control muladds nextTVar bindings}
    (h : SsaLe f.ssa m) :
    StateLe ⟨w, cfg, heap, f :: rest, exceptions, scope, control, muladds, nextTVar, bindings⟩
      ⟨w, cfg, heap, { f with ssa := m } :: rest, exceptions, scope, control, muladds, nextTVar, bindings⟩ :=
  ⟨_, .cons h (.refl _ _) (.refl _), rfl⟩

/-- At a statement, the values `n` of the slots can be replaced by those without the dead ones. -/
theorem stateLe_slots {w cfg heap} (f : Frame) (n : IdMap Val) {rest exceptions scope muladds nextTVar bindings}
    (slots statements table : Nat) (hc : checked f.body slots statements table = true) (hh : f.handlers = [])
    (hf : f.slots = n.without fun k => (deadAt slots statements table f.pc).testBit k) :
    StateLe ⟨w, cfg, heap, f :: rest, exceptions, scope, .running, muladds, nextTVar, bindings⟩
      ⟨w, cfg, heap, { f with slots := n } :: rest, exceptions, scope, .running, muladds, nextTVar, bindings⟩ := by
  refine ⟨_, .cons (.refl _) (fun k => ?_) (.refl _), rfl⟩
  rw [hf, IdMap.get?_without]
  cases hk : (deadAt slots statements table f.pc).testBit k with
  | false => exact .inl rfl
  | true => exact .inr ⟨hh, dead_of_checked hc hk⟩

end J2L.Import
