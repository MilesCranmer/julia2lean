import Julia2Lean.Import.PlaceLocalBuiltin
import Julia2Lean.Import.PlaceLocalIdSet

/-! The interpreter that assumes enough memory differs from the ordinary one
only if an allocation actually exceeds its limit. -/

namespace J2L.Import
namespace MemoryMode

private def enabled (s : State) : State := { s with config := assumingMemory s.config }

private def follows (cfg : Config) (s t : State) : Prop :=
  t.control = .finished (.gap outOfMemoryGap) ∨ s.config = cfg ∧ t = enabled s

private theorem failure (s : State) (r : Result α) :
    follows s.config (s.failure r) ((enabled s).failure r) := by
  cases r <;> exact .inr ⟨rfl, rfl⟩

private theorem action (s : State) (a : BuiltinAction) :
    follows s.config (completeAction s a) (completeAction (enabled s) a) := by
  cases a <;> exact .inr ⟨rfl, rfl⟩

private theorem complete (s : State) {r t : Result BuiltinAction} (h : Tracks r t) :
    follows s.config (s.complete r) ((enabled s).complete t) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  cases r with
  | ok a => exact action s a
  | _ => exact .inr ⟨rfl, rfl⟩

set_option maxHeartbeats 1500000

section
set_option smartUnfolding false

private theorem eval (s : State) (fr : Frame) (rhs : Rhs) :
    Tracks (evalRhs s fr rhs) (evalRhs (enabled s) fr rhs) := by
  cases rhs with
  | copyast a =>
    simp only [evalRhs, enabled, assumingMemory]
    apply Tracks.bind (Tracks.refl _)
    intro v
    apply Tracks.ite (.inr rfl)
    apply Tracks.ite (.inr rfl)
    exact (copyAst s.world s.heap s.config _ v).bind fun _ => .inr rfl
  | foreigncall name _ ret args =>
    simp only [evalRhs, enabled, assumingMemory]
    apply Tracks.bind (Tracks.refl _)
    intro vs
    apply Tracks.ite (.inr rfl)
    exact (foreignWithIdSet s.world s.heap s.config s.bindings name _ vs).bind fun _ => .inr rfl
  | _ => exact .inr rfl

private theorem modify (s : State) (op : Builtin) (args : List Val) :
    follows s.config (stepModify s op args) (stepModify (enabled s) op args) := by
  unfold stepModify
  extract_lets plan _ plan'
  rw [show plan' = plan from rfl]
  cases plan <;> exact .inr ⟨rfl, rfl⟩

private theorem globals (s : State) (op : Builtin) (args : List Val) :
    follows s.config (stepGlobal s op args) (stepGlobal (enabled s) op args) := by
  unfold stepGlobal
  extract_lets res res'
  rw [show res' = res from rfl]
  cases res with
  | ok a => exact action { s with bindings := a.2 } a.1
  | _ => exact .inr ⟨rfl, rfl⟩

private theorem applyArgs (w : World) (heap : Heap) (cfg : Config) (args : List Val) :
    splitApply w heap (assumingMemory cfg) args = splitApply w heap cfg args := rfl

end

private theorem statement (s : State) (fr : Frame) (rest : List Frame) (stmt : Stmt) :
    follows s.config (stepStatement s fr rest stmt) (stepStatement (enabled s) fr rest stmt) := by
  have value (slot : Option Nat) (rhs : Rhs) :=
    let f := { fr with resultSlot := slot }
    let a := { s with frames := f :: rest }
    complete { a with choiceCount := rhs.nextChoice a.choiceCount } (eval a f rhs)
  cases stmt with
  | eval rhs => exact value none rhs
  | assign i rhs => exact value (some i) rhs
  | _ =>
    simp only [stepStatement, enabled]
    repeat' first | exact Or.inr ⟨rfl, rfl⟩ | exact failure s _ | split

private theorem world (s : State) (age f : Val) (args : List Val) :
    follows s.config (stepWorldCall s age f args) (stepWorldCall (enabled s) age f args) := by
  unfold stepWorldCall enabled
  repeat' first | exact Or.inr ⟨rfl, rfl⟩ | exact failure s _ | split

private theorem call (s : State) (cfg : Config) (op : Builtin) (args : List Val) (fuse : Option Bool) :
    follows s.config
      (match builtin s.world s.heap cfg op args fuse s.bindings with
      | .ok a => completeAction s a
      | r => s.failure r)
      (match builtin s.world s.heap (assumingMemory cfg) op args fuse s.bindings with
      | .ok a => completeAction (enabled s) a
      | r => (enabled s).failure r) := by
  have h := complete s (builtin_tracks s.world s.heap cfg op args fuse s.bindings)
  rw [complete_eq, complete_eq] at h
  exact h

end MemoryMode

open MemoryMode in
theorem step_memory (s : State) :
    let t := { s with config := { s.config with assumeMemory := true } }
    (step t).control = .finished (.gap outOfMemoryGap) ∨ (step s).config = s.config ∧
      step t = { step s with config := { (step s).config with assumeMemory := true } } := by
  change follows s.config (step s) (step (enabled s))
  unfold step
  dsimp only [enabled]
  split
  case h_1 | h_4 | h_5 | h_6 => exact .inr ⟨rfl, rfl⟩
  case h_7 | h_8 | h_9 => exact world s _ _ _
  case h_14 | h_15 | h_16 | h_17 => exact MemoryMode.modify s _ _
  case h_18 | h_19 | h_20 | h_21 => exact globals s _ _
  case h_11 =>
    rw [applyArgs _ _ s.config]
    repeat' split
    all_goals first | exact Or.inr ⟨rfl, rfl⟩ | exact failure s _
  case h_22 =>
    simp only [Config.forCall]
    generalize Builtin.choosesNaN _ = c
    cases c
    · exact call { s with choiceCount := s.choiceCount.next _ } s.config _ _ _
    · exact call { s with choiceCount := s.choiceCount.next _ } (s.config.numbered _) _ _ _
  case h_23 =>
    have text (id args) : chosenText s.world (assumingMemory s.config) id args = chosenText s.world s.config id args := rfl
    split
    · simp only [text]
      generalize (s.world.returnTypeMethod == _) = c
      cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals first | exact Or.inr ⟨rfl, rfl⟩ | exact failure s _
    · exact failure s _
  case h_24 =>
    split
    · exact .inr ⟨rfl, rfl⟩
    · rename_i fr rest _
      cases (fr.pc == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · cases fr.body.code[fr.pc - 1]? with
        | some stmt => exact statement s fr rest stmt
        | none => exact failure s _
      · exact .inr ⟨rfl, rfl⟩
  all_goals
    repeat' split
    all_goals first | exact Or.inr ⟨rfl, rfl⟩ | exact failure s _

private theorem run_one (s : State) : run 1 s = step s := by
  cases h : s.control with
  | finished o => simp only [run, h, step]
  | _ => simp only [run, h]

theorem run_memory (n : Nat) (s : State) :
    let t := { s with config := { s.config with assumeMemory := true } }
    (∃ k ≤ n, (run k t).control = .finished (.gap outOfMemoryGap)) ∨
      run n s = { run n t with config := s.config } := by
  induction n generalizing s with
  | zero => exact .inr rfl
  | succ n ih =>
    intro t
    rcases step_memory s with h | ⟨hc, hs⟩
    · exact .inl ⟨1, Nat.succ_le_succ (Nat.zero_le n), by rw [run_one]; exact h⟩
    · change step t = _ at hs
      rcases ih (step s) with ⟨k, hk, e⟩ | e
      · exact .inl ⟨1 + k, by omega, by rw [run_add, run_one, hs]; exact e⟩
      · right
        rw [Nat.add_comm n 1, run_add, run_add, run_one, run_one, hs]
        exact e.trans (by rw [hc])

end J2L.Import
