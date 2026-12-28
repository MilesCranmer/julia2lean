import Julia2Lean.Import.Step
import Julia2Lean.Import.Ssa

/-!
# What a run does, as a value, loops included

`Does heads s r` says what the machine does from `s`: it ends with an outcome
(`some (.inr o)`), it gets to the loop head `heads t` with possibly extra SSA values
(`some (.inl t)`), or it runs forever (`none`). -/

namespace J2L.Import

/-- Repeat `body` until it leaves the loop. `none` means the loop runs forever. -/
def loop {X T : Type} (body : X → Option ((X ⊕ T) ⊕ Outcome)) (x : X) : Option (T ⊕ Outcome) :=
  match body x with
  | none => none
  | some (.inl (.inl x')) => loop body x'
  | some (.inl (.inr t)) => some (.inl t)
  | some (.inr o) => some (.inr o)
partial_fixpoint


def Reaches {T : Type} (heads : T → State) (s : State) : Option (T ⊕ Outcome) → Prop
  | some (.inr o) => ∃ n, (run n s).control = .finished o
  | some (.inl t) => ∃ n, StateLe (heads t) (run (n + 1) s)
  | none => ∀ n o, (run n s).control ≠ .finished o

def Does {T : Type} (heads : T → State) (s : State) (r : Option (T ⊕ Outcome)) : Prop :=
  r = some (.inr (.gap undef)) ∨ Reaches heads s r

namespace Does
variable {T : Type} {heads : T → State} {s s' : State} {r r₁ r₂ : Option (T ⊕ Outcome)}

theorem done {o : Outcome} (h : s.control = .finished o) : Does heads s (some (.inr o)) := .inr ⟨0, h⟩

theorem arrive {t : T} (h : run 1 s = s') (h' : StateLe (heads t) s') : Does heads s (some (.inl t)) :=
  .inr ⟨0, h ▸ h'⟩

theorem seg {k : Nat} (h : run k s = s') (h' : Does heads s' r) : Does heads s r := by
  rcases h' with hu | h'
  · exact .inl hu
  right
  match r with
  | some (.inr o) =>
    obtain ⟨n, hn⟩ := h'
    exact ⟨k + n, by rw [run_add, h, hn]⟩
  | some (.inl t) =>
    obtain ⟨n, hn⟩ := h'
    exact ⟨k + n, by rw [Nat.add_assoc, run_add, h]; exact hn⟩
  | none =>
    intro n o hn
    apply h' n o
    rw [← h, ← run_add, Nat.add_comm]
    exact run_control _ _ _ _ hn

theorem split {q : Prop} [Decidable q] (h₁ : q → Does heads s r₁) (h₂ : ¬q → Does heads s r₂) :
    Does heads s (if q then r₁ else r₂) := by
  by_cases hq : q
  · rw [ite_eq_left hq]; exact h₁ hq
  · rw [ite_eq_right hq]; exact h₂ hq

theorem at_ (h : s = s') (h' : Does heads s' r) : Does heads s r := h ▸ h'

/-- Extra SSA values change nothing. -/
theorem mono (running : ∀ t, (heads t).control = .running) (h : StateLe s s') (hr : Does heads s r) : Does heads s' r := by
  rcases hr with hu | hr
  · exact .inl hu
  match r with
  | some (.inr o) =>
    obtain ⟨n, hn⟩ := hr
    rcases run_mono h n with hu | hl
    · left; rw [show o = .gap undef from by unfold Undef at hu; rw [hn] at hu; cases hu; rfl]
    · right; obtain ⟨gs, _, hg⟩ := hl; exact ⟨n, by rw [hg]; exact hn⟩
  | some (.inl t) =>
    obtain ⟨n, hn⟩ := hr
    right
    rcases run_mono h (n + 1) with hu | hl
    · obtain ⟨gs, _, hg⟩ := hn
      unfold Undef at hu; rw [hg] at hu; simp only [running] at hu; contradiction
    · obtain ⟨gs, h₁, hg⟩ := hn
      obtain ⟨gs', h₂, hg'⟩ := hl
      refine ⟨n, gs', ?_, by rw [hg', hg]⟩
      rw [hg] at h₂; exact h₁.trans h₂
  | none =>
    right
    intro n o hn
    rcases run_mono h n with hu | hl
    · exact hr n _ hu
    · obtain ⟨gs, _, hg⟩ := hl; rw [hg] at hn; exact hr n o hn

end Does

/-- If one pass through the loop from the head `S x` does what `body x` says, the machine
does what `loop body x` says, including running forever. -/
theorem Does.loop {X T : Type} {heads : T → State} (hh : ∀ t, (heads t).control = .running) (S : X → State)
    (body : X → Option ((X ⊕ T) ⊕ Outcome)) (running : ∀ x, (S x).control = .running)
    (h : ∀ x, Does (T := X ⊕ T) (Sum.elim S heads) (S x) (body x)) (x : X) : Does heads (S x) (loop body x) := by
  have sound : ∀ x r, Import.loop body x = some r → Does heads (S x) (some r) := by
    apply Import.loop.partial_correctness
    intro rec ih x r hr
    have hx := h x
    split at hr
    · contradiction
    · rename_i x' hb
      rw [hb] at hx
      rcases hx with hu | ⟨n, hn⟩
      · cases hu
      · exact .seg (k := n + 1) rfl (.mono hh hn (ih x' r hr))
    · rename_i t hb
      rw [hb] at hx; cases hr
      rcases hx with hu | hx
      · cases hu
      · exact .inr hx
    · rename_i o hb
      rw [hb] at hx; cases hr
      rcases hx with hu | hx
      · cases hu; exact .inl rfl
      · exact .inr hx
  match hl : Import.loop body x with
  | some r => exact sound x r hl
  | none =>
    right
    intro n
    induction n using Nat.strongRecOn generalizing x with
    | _ n ih =>
      intro o hn
      have hx := h x
      rw [Import.loop.eq_def] at hl
      split at hl
      · rename_i hb; rw [hb] at hx
        rcases hx with hu | hx
        · cases hu
        · exact hx n o hn
      · rename_i x' hb
        rw [hb] at hx
        rcases hx with hu | ⟨k, hk⟩
        · cases hu
        have hk : StateLe (S x') (run (k + 1) (S x)) := hk
        by_cases hle : n ≤ k + 1
        · have := run_control n (k + 1 - n) _ o hn
          obtain ⟨gs, _, hg⟩ := hk
          rw [Nat.add_sub_cancel' hle, hg] at this
          simp only [running] at this; contradiction
        · have hn' : (run (n - (k + 1)) (run (k + 1) (S x))).control = .finished o := by
            rw [← run_add, Nat.add_sub_cancel' (by omega)]; exact hn
          rcases run_mono hk (n - (k + 1)) with hu | hl'
          · exact ih (n - (k + 1)) (by omega) x' hl _ hu
          · obtain ⟨gs, _, hg⟩ := hl'
            rw [hg] at hn'; exact ih (n - (k + 1)) (by omega) x' hl o hn'
      · contradiction
      · contradiction

/-- The loop heads outside every loop: none. -/
def noHeads : Empty → State := nofun

theorem noHeads_running : ∀ t, (noHeads t).control = .running := nofun

theorem elim_running {X T : Type} {S : X → State} {heads : T → State} (h : ∀ x, (S x).control = .running)
    (h' : ∀ t, (heads t).control = .running) : ∀ t, (Sum.elim S heads t).control = .running
  | .inl x => h x
  | .inr t => h' t

end J2L.Import
