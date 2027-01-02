import Julia2Lean.Import.PlaceStatement
import Julia2Lean.Import.PlaceBuiltin
import Julia2Lean.Import.PlaceDispatch

/-! A machine step uses the same world and configuration. Heap writes replace
objects; new objects are appended. -/

namespace J2L.Import

private def Keeps (s t : State) : Prop :=
  t.world = s.world ∧ t.config = s.config ∧ s.heap.size ≤ t.heap.size

private theorem keeps_failure {α : Type} (s : State) (r : Result α) : Keeps s (s.failure r) := by
  cases r <;> exact ⟨rfl, rfl, Nat.le_refl _⟩

private theorem keeps_builtin (s : State) {cfg : Config} (hc : cfg.Plain) (op : Builtin) (args : List Val)
    (fuse : Option Bool) (m : ChoiceCount) :
    Keeps s (match builtin s.world s.heap cfg op args fuse s.bindings with
      | .ok a => completeAction { s with choiceCount := m } a
      | r => State.failure { s with choiceCount := m } r) := by
  cases e : builtin s.world s.heap cfg op args fuse s.bindings with
  | ok a =>
    have hg := builtin_size hc e
    cases a <;> exact ⟨rfl, rfl, hg⟩
  | _ => exact ⟨rfl, rfl, Nat.le_refl _⟩

set_option maxHeartbeats 1200000 in
private theorem keeps_step (s : State) (hc : s.config.Plain) : Keeps s (step s) := by
  obtain ⟨w,cfg,heap,fs,es,scope,c,m,n,b⟩ := s
  change cfg.Plain at hc
  cases c with
  | finished => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | returning => cases fs <;> exact ⟨rfl, rfl, Nat.le_refl _⟩
  | unwinding =>
    simp only [step]
    repeat' first | exact ⟨rfl, rfl, Nat.le_refl _⟩ | split
  | running =>
    simp only [step]
    cases fs with
    | nil => exact ⟨rfl, rfl, Nat.le_refl _⟩
    | cons f fs =>
      simp only []
      split
      · exact ⟨rfl, rfl, Nat.le_refl _⟩
      cases f.body.code[f.pc - 1]? with
      | none => exact keeps_failure _ _
      | some stmt => exact stepStatement_preserves _ hc _ _ _
  | call f args =>
    unfold step
    dsimp only
    split
    all_goals try (rename_i heq; cases heq)
    all_goals try contradiction
    all_goals try exact ⟨rfl, rfl, Nat.le_refl _⟩
    all_goals try
      simp only [stepModify, stepGlobal, LocalOp.unsupported, hc.localOnly, Bool.true_and, ↓reduceIte]
      exact ⟨rfl, rfl, Nat.le_refl _⟩
    case h_22.refl =>
      exact keeps_builtin _ (hc.forCall _ _) _ _ _ _
    all_goals
      repeat' first | exact ⟨rfl, rfl, Nat.le_refl _⟩ | exact keeps_failure _ _ | split | unfold stepWorldCall

/-- Taking a step can allocate objects, but never removes an address. -/
theorem step_place_preserves {s : State} (hs : s.Plain) :
    (step s).world = s.world ∧ (step s).Plain ∧ s.heap.size ≤ (step s).heap.size := by
  obtain ⟨hw, hc, hn⟩ := keeps_step s hs
  exact ⟨hw, by unfold State.Plain; rw [hc]; exact hs, hn⟩

end J2L.Import
