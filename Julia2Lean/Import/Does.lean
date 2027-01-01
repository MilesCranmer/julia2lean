import Julia2Lean.Import.Step
import Julia2Lean.Import.Ssa
import Julia2Lean.Import.Recursion

/-!
# What a run does, as a value, loops and calls included

`Does q heads s r` says what the machine does from `s`: it ends with an outcome
(`some (.inr o)`), it gets to a state that `heads t` describes, with possibly extra SSA values
(`some (.inl t)`), or it runs forever (`none`). `heads` describes the states at the heads of the enclosing
loops and, in a theorem about a call, those in which the call is over.

`q` weakens the claim of `none`: with `q = some n`, that the machine has not ended after `n` steps, and with
`q = none`, nothing. A run that calls itself needs this, because what it does is proved by induction. -/

namespace J2L.Import

/-- How a run is over: its outcome, the objects in memory at that time, and what else is known then. -/
structure End where
  outcome : Outcome
  heap : Heap
  claim : Prop

/-- Repeat `body` until it leaves the loop. `none` means the loop runs forever. -/
def loop {X T : Type} (body : X → Option ((X ⊕ T) ⊕ End)) (x : X) : Option (T ⊕ End) :=
  match body x with
  | none => none
  | some (.inl (.inl x')) => loop body x'
  | some (.inl (.inr t)) => some (.inl t)
  | some (.inr o) => some (.inr o)
partial_fixpoint


def Reaches {T : Type} (q : Option Nat) (heads : T → State → Prop) (s : State) : Option (T ⊕ End) → Prop
  | some (.inr e) => ∃ n, (run n s).control = .finished e.outcome ∧ (run n s).heap = e.heap ∧ e.claim
  | some (.inl t) => ∃ n s', heads t s' ∧ StateLe s' (run (n + 1) s)
  | none => ∀ n, q = some n → ∀ o, (run n s).control ≠ .finished o

def Does {T : Type} (q : Option Nat) (heads : T → State → Prop) (s : State) (r : Option (T ⊕ End)) : Prop :=
  (∃ heap claim, claim ∧ r = some (.inr ⟨.gap undef, heap, claim⟩)) ∨ Reaches q heads s r

/-- The machine is still running, or about to call, return or unwind. -/
def Unfinished (s : State) : Prop := ∀ o, s.control ≠ .finished o

theorem unfinished_running {s : State} (h : s.control = .running) : Unfinished s := fun o e => by rw [h] at e; cases e
theorem unfinished_returning {s : State} {v : Val} (h : s.control = .returning v) : Unfinished s := fun o e => by rw [h] at e; cases e
theorem unfinished_unwinding {s : State} {v : Val} (h : s.control = .unwinding v) : Unfinished s := fun o e => by rw [h] at e; cases e
theorem unfinished_call {s : State} {f : Val} {args : List Val} (h : s.control = .call f args) : Unfinished s :=
  fun o e => by rw [h] at e; cases e

/-- The state is `S t`. -/
def Exactly {T : Type} (S : T → State) (t : T) (s : State) : Prop := s = S t

/-- The state is `S x`, and the variables satisfy the invariant `I`. -/
def Holding {X : Type} (I : X → Prop) (S : X → State) (x : X) (s : State) : Prop := I x ∧ s = S x

namespace Does
variable {T : Type} {q : Option Nat} {heads : T → State → Prop} {s s' : State} {r r₁ r₂ : Option (T ⊕ End)}

theorem done {o : Outcome} {p : Prop} (h : s.control = .finished o) (hp : p) : Does q heads s (some (.inr ⟨o, s.heap, p⟩)) :=
  .inr ⟨0, h, rfl, hp⟩

theorem arrive {t : T} {s₀ : State} (h : run 1 s = s') (h₀ : heads t s₀) (h' : StateLe s₀ s') : Does q heads s (some (.inl t)) :=
  .inr ⟨0, s₀, h₀, h ▸ h'⟩

theorem seg {k : Nat} (h : run k s = s') (h' : Does q heads s' r) : Does q heads s r := by
  rcases h' with hu | h'
  · exact .inl hu
  right
  match r with
  | some (.inr o) =>
    obtain ⟨n, hn⟩ := h'
    exact ⟨k + n, by rw [run_add, h]; exact hn⟩
  | some (.inl t) =>
    obtain ⟨n, s₀, h₀, hn⟩ := h'
    exact ⟨k + n, s₀, h₀, by rw [Nat.add_assoc, run_add, h]; exact hn⟩
  | none =>
    intro n hq o hn
    apply h' n hq o
    rw [← h, ← run_add, Nat.add_comm]
    exact run_control _ _ _ _ hn

theorem split {p : Prop} [Decidable p] (h₁ : p → Does q heads s r₁) (h₂ : ¬p → Does q heads s r₂) :
    Does q heads s (if p then r₁ else r₂) := by
  by_cases hp : p
  · rw [ite_eq_left hp]; exact h₁ hp
  · rw [ite_eq_right hp]; exact h₂ hp

theorem at_ (h : s = s') (h' : Does q heads s' r) : Does q heads s r := h ▸ h'

/-- Extra SSA values change nothing. -/
theorem mono (open_ : ∀ t s, heads t s → Unfinished s) (h : StateLe s s') (hr : Does q heads s r) : Does q heads s' r := by
  rcases hr with hu | hr
  · exact .inl hu
  match r with
  | some (.inr o) =>
    obtain ⟨n, hn⟩ := hr
    rcases run_mono h n with hu | hl
    · left
      obtain ⟨outcome, heap, claim⟩ := o
      refine ⟨heap, claim, hn.2.2, ?_⟩
      rw [show outcome = .gap undef from by unfold Undef at hu; rw [hn.1] at hu; cases hu; rfl]
    · right; obtain ⟨gs, _, hg⟩ := hl; exact ⟨n, by rw [hg]; exact hn⟩
  | some (.inl t) =>
    obtain ⟨n, s₀, h₀, hn⟩ := hr
    right
    rcases run_mono h (n + 1) with hu | hl
    · obtain ⟨gs, _, hg⟩ := hn
      unfold Undef at hu; rw [hg] at hu; exact absurd hu (open_ t _ h₀ _)
    · obtain ⟨gs, h₁, hg⟩ := hn
      obtain ⟨gs', h₂, hg'⟩ := hl
      refine ⟨n, s₀, h₀, gs', ?_, by rw [hg', hg]⟩
      rw [hg] at h₂; exact h₁.trans h₂
  | none =>
    right
    intro n hq o hn
    rcases run_mono h n with hu | hl
    · exact hr n hq _ hu
    · obtain ⟨gs, _, hg⟩ := hl; rw [hg] at hn; exact hr n hq o hn

/-- The claim for more steps contains the one for fewer. -/
theorem weaken {q' : Option Nat} (h : ∀ n, q' = some n → ∃ m, q = some m ∧ n ≤ m) (hr : Does q heads s r) : Does q' heads s r := by
  rcases hr with hu | hr
  · exact .inl hu
  right
  match r with
  | some (.inr o) => exact hr
  | some (.inl t) => exact hr
  | none =>
    intro n hn o ho
    obtain ⟨m, hm, hle⟩ := h n hn
    apply hr m hm o
    rw [← Nat.add_sub_cancel' hle]; exact run_control _ _ _ _ ho

end Does

/-- If one pass through the loop from the head `S x` does what `body x` says, the machine
does what `loop body x` says, including running forever. The variables satisfy `I` at every pass. -/
theorem Does.loop {X T : Type} {q : Option Nat} {heads : T → State → Prop} (hh : ∀ t s, heads t s → Unfinished s) (I : X → Prop)
    (S : X → State) (body : X → Option ((X ⊕ T) ⊕ End)) (open_ : ∀ x, Unfinished (S x))
    (h : ∀ x, I x → Does (T := X ⊕ T) q (Sum.elim (Holding I S) heads) (S x) (body x)) (x : X) (hI : I x) :
    Does q heads (S x) (loop body x) := by
  have sound : ∀ x r, Import.loop body x = some r → I x → Does q heads (S x) (some r) := by
    apply Import.loop.partial_correctness
    intro rec ih x r hr hI
    have hx := h x hI
    split at hr
    · contradiction
    · rename_i x' hb
      rw [hb] at hx
      rcases hx with ⟨_, _, _, hu⟩ | ⟨n, _, ⟨hI', rfl⟩, hn⟩
      · cases hu
      · exact .seg (k := n + 1) rfl (.mono hh hn (ih x' r hr hI'))
    · rename_i t hb
      rw [hb] at hx; cases hr
      rcases hx with ⟨_, _, _, hu⟩ | hx
      · cases hu
      · exact .inr hx
    · rename_i o hb
      rw [hb] at hx; cases hr
      rcases hx with ⟨heap, claim, hc, hu⟩ | hx
      · cases hu; exact .inl ⟨heap, claim, hc, rfl⟩
      · exact .inr hx
  match hl : Import.loop body x with
  | some r => exact sound x r hl hI
  | none =>
    right
    intro N hq o ho
    -- Not after `N` steps, so not before either.
    suffices ∀ n, n ≤ N → ∀ x, I x → Import.loop body x = none → ∀ o, (run n (S x)).control ≠ .finished o from
      this N (Nat.le_refl N) x hI hl o ho
    clear hl ho hI x o
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hN x hI hl o hn
      have hx := h x hI
      rw [Import.loop.eq_def] at hl
      split at hl
      · rename_i hb; rw [hb] at hx
        rcases hx with ⟨_, _, _, hu⟩ | hx
        · cases hu
        · apply hx N hq o
          rw [← Nat.add_sub_cancel' hN]; exact run_control _ _ _ _ hn
      · rename_i x' hb
        rw [hb] at hx
        rcases hx with ⟨_, _, _, hu⟩ | ⟨k, _, ⟨hI', rfl⟩, hk⟩
        · cases hu
        by_cases hle : n ≤ k + 1
        · have := run_control n (k + 1 - n) _ o hn
          obtain ⟨gs, _, hg⟩ := hk
          rw [Nat.add_sub_cancel' hle, hg] at this
          exact open_ x' _ this
        · have hn' : (run (n - (k + 1)) (run (k + 1) (S x))).control = .finished o := by
            rw [← run_add, Nat.add_sub_cancel' (by omega)]; exact hn
          rcases run_mono hk (n - (k + 1)) with hu | hl'
          · exact ih (n - (k + 1)) (by omega) (by omega) x' hI' hl _ hu
          · obtain ⟨gs, _, hg⟩ := hl'
            rw [hg] at hn'; exact ih (n - (k + 1)) (by omega) (by omega) x' hI' hl o hn'
      · contradiction
      · contradiction

/-! ## Calls -/

/-- A run that waits for `r` and goes on with `k`. -/
def after {T U : Type} (r : Option (T ⊕ End)) (k : T → Option (U ⊕ End)) : Option (U ⊕ End) :=
  match r with
  | none => none
  | some (.inl t) => k t
  | some (.inr o) => some (.inr o)

/-- Put together what a call does and what happens after it. `R t` describes the states in which the call is over. -/
theorem Does.call {T U : Type} {q : Option Nat} {heads : U → State → Prop} {R : T → State → Prop} {s : State} {r : Option (T ⊕ End)}
    {k : T → Option (U ⊕ End)} (hh : ∀ t s, heads t s → Unfinished s) (h : Does q R s r) (hk : ∀ t s, R t s → Does q heads s (k t)) :
    Does q heads s (after r k) := by
  match r with
  | none => rcases h with ⟨_, _, _, hu⟩ | h
            · cases hu
            · exact .inr h
  | some (.inr o) => rcases h with ⟨heap, claim, hc, hu⟩ | h
                     · exact .inl ⟨heap, claim, hc, by cases hu; rfl⟩
                     · exact .inr h
  | some (.inl t) =>
    rcases h with ⟨_, _, _, hu⟩ | ⟨n, s₀, h₀, hn⟩
    · cases hu
    · exact .seg (k := n + 1) rfl (.mono hh hn (hk t s₀ h₀))

/-- `Does.call` for a call that always ends in the same way. -/
theorem Does.resume {T U : Type} {q : Option Nat} {heads : U → State → Prop} {R : T → State → Prop} {s : State} {t : T}
    {r : Option (U ⊕ End)} (hh : ∀ t s, heads t s → Unfinished s) (h : Does q R s (some (.inl t)))
    (hk : ∀ s, R t s → Does q heads s r) : Does q heads s r := by
  rcases h with ⟨_, _, _, hu⟩ | ⟨n, s₀, h₀, hn⟩
  · cases hu
  · exact .seg (k := n + 1) rfl (.mono hh hn (hk s₀ h₀))

/-- What a method that calls itself does. The state `S x fs es` calls it with arguments `x`, while the frames `fs` wait and
the exceptions `es` are being handled. `B` is the state one step later. `R x fs es t` describes the states in which the
call is over. `h` says what the method does if its calls of itself do what `f` says. -/
theorem Does.recursion {X T : Type} {q : Option Nat} (body : (X → Option (T ⊕ End)) → X → Option (T ⊕ End))
    (mono : Lean.Order.monotone body) (S B : X → List Frame → List Val → State) (R : X → List Frame → List Val → T → State → Prop)
    (hS : ∀ x fs es, Unfinished (S x fs es)) (first : ∀ x fs es, run 1 (S x fs es) = B x fs es)
    (h : ∀ q', (∀ n, q' = some n → ∃ m, q = some m ∧ n ≤ m) → ∀ f : X → Option (T ⊕ End),
      (∀ x fs es, Does q' (R x fs es) (S x fs es) (f x)) → ∀ x fs es, Does q' (R x fs es) (B x fs es) (body f x))
    (x : X) (fs : List Frame) (es : List Val) : Does q (R x fs es) (S x fs es) (recursion body mono x) := by
  have sound : ∀ x r, _root_.recursion body mono x = some r → ∀ q fs es, Does q (R x fs es) (S x fs es) (some r) := by
    apply recursion.partial_correctness
    intro f ih x r hr q fs es
    have := h none nofun f (fun x fs es => by
      cases hf : f x with
      | none => exact .inr nofun
      | some r => exact ih x r hf none fs es) x fs es
    rw [hr] at this
    rcases Does.seg (first x fs es) this with hu | h
    · exact .inl hu
    · right; match r with
      | .inl t => exact h
      | .inr o => exact h
  have total : ∀ n, (∃ m, q = some m ∧ n ≤ m) → ∀ x fs es, Does (some n) (R x fs es) (S x fs es) (_root_.recursion body mono x) := by
    intro n
    induction n with
    | zero =>
      intro _ x fs es
      cases hr : _root_.recursion body mono x with
      | some r => exact sound x r hr _ fs es
      | none => right; intro n hn o; cases hn; exact hS x fs es o
    | succ n ih =>
      intro ⟨m, hm, hle⟩ x fs es
      have small : ∀ k, some n = some k → ∃ m, q = some m ∧ k ≤ m := fun k hk => by cases hk; exact ⟨m, hm, Nat.le_of_succ_le hle⟩
      have := h (some n) small (_root_.recursion body mono) (ih ⟨m, hm, Nat.le_of_succ_le hle⟩) x fs es
      rw [← recursion_unfold body mono] at this
      cases hr : _root_.recursion body mono x with
      | some r => exact sound x r hr _ fs es
      | none =>
        rw [hr] at this
        rcases this with ⟨_, _, _, hu⟩ | h
        · cases hu
        · right; intro k hk o ho; cases hk
          apply h n rfl o
          rw [← first, ← run_add, Nat.add_comm]; exact ho
  cases hq : q with
  | some n => exact total n ⟨n, hq, Nat.le_refl n⟩ x fs es
  | none =>
    cases hr : _root_.recursion body mono x with
    | some r => exact sound x r hr _ fs es
    | none => exact .inr nofun

section
open Lean.Order
variable {γ : Type} [PartialOrder γ]

@[partial_fixpoint_monotone] theorem monotone_after {T U : Type} (r : γ → Option (T ⊕ End)) (k : γ → T → Option (U ⊕ End))
    (hr : monotone r) (hk : ∀ t, monotone fun c => k c t) : monotone fun c => after (r c) (k c) := by
  intro c d hcd
  refine flat_le fun a ha => ?_
  cases hs : r c with
  | none => simp [after, hs] at ha
  | some t =>
    have := flat_some (hr c d hcd) hs
    simp only [after, hs, this] at ha ⊢
    cases t with
    | inl t => exact flat_some (hk t c d hcd) ha
    | inr o => exact ha

@[partial_fixpoint_monotone] theorem monotone_loop {X T : Type} (body : γ → X → Option ((X ⊕ T) ⊕ End))
    (h : ∀ x, monotone fun c => body c x) (x : X) : monotone fun c => loop (body c) x := by
  intro c d hcd
  have : ∀ x r, loop (body c) x = some r → loop (body d) x = some r := by
    apply loop.partial_correctness
    intro f ih x r hr
    rw [loop]
    cases hs : body c x with
    | none => rw [hs] at hr; cases hr
    | some a =>
      rw [show body d x = some a from flat_some (h x c d hcd) hs]
      rw [hs] at hr
      match a with
      | .inl (.inl x') => exact ih x' r hr
      | .inl (.inr t) => exact hr
      | .inr o => exact hr
  exact flat_le (this x)

@[partial_fixpoint_monotone] theorem monotone_elim {A B : Type} {C : Type} [PartialOrder C] (f : γ → A → C) (g : γ → B → C)
    (hf : ∀ a, monotone fun c => f c a) (hg : ∀ b, monotone fun c => g c b) (t : A ⊕ B) :
    monotone fun c => Sum.elim (f c) (g c) t := by
  cases t with
  | inl a => exact hf a
  | inr b => exact hg b

end

/-- What the machine does, whatever is asked of a run that never ends. -/
def Runs {T : Type} (heads : T → State → Prop) (s : State) (r : Option (T ⊕ End)) : Prop := ∀ q, Does q heads s r

/-- The loop heads outside every loop: none. -/
def noHeads : Empty → State → Prop := nofun

theorem noHeads_open : ∀ t s, noHeads t s → Unfinished s := nofun

theorem elim_open {X T : Type} {S : X → State → Prop} {heads : T → State → Prop} (h : ∀ x s, S x s → Unfinished s)
    (h' : ∀ t s, heads t s → Unfinished s) : ∀ t s, Sum.elim S heads t s → Unfinished s
  | .inl x => h x
  | .inr t => h' t

theorem exactly_open {T : Type} {S : T → State} (h : ∀ t, Unfinished (S t)) : ∀ t s, Exactly S t s → Unfinished s := by
  rintro t _ rfl; exact h t

theorem holding_open {X : Type} {I : X → Prop} {S : X → State} (h : ∀ x, Unfinished (S x)) :
    ∀ x s, Holding I S x s → Unfinished s := by
  rintro x _ ⟨_, rfl⟩; exact h x

theorem elim_does {A B U : Type} {q : Option Nat} {heads : U → State → Prop} {R : A → State} {R' : B → State → Prop}
    {k : A → Option (U ⊕ End)} {k' : B → Option (U ⊕ End)} (h : ∀ a, Does q heads (R a) (k a))
    (h' : ∀ b s, R' b s → Does q heads s (k' b)) : ∀ t s, Sum.elim (Exactly R) R' t s → Does q heads s (Sum.elim k k' t)
  | .inl a, _, rfl => h a
  | .inr b, s, hs => h' b s hs

theorem noHeads_does {U : Type} {q : Option Nat} {heads : U → State → Prop} (k : Empty → Option (U ⊕ End)) :
    ∀ t s, noHeads t s → Does q heads s (k t) := nofun

/-- `Does.resume` for a known state. -/
theorem resume_exactly {T : Type} {S : T → State} {t : T} {P : State → Prop} (h : P (S t)) : ∀ s, Exactly S t s → P s := by
  rintro _ rfl; exact h

end J2L.Import
