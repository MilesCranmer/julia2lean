import Julia2Lean.Import.Step
import Julia2Lean.Import.Place
import Julia2Lean.Import.PlaceLocal
import Julia2Lean.Import.Recursion

/-!
# What a run does, as a value, loops and calls included

`Does E final q heads s r` says what the machine does from `s`: it ends with an outcome
(`some (.inr o)`), it gets to a state that `heads t` describes (`some (.inl t)`), or it runs
forever (`none`). Both kinds of arrival allow extra SSA values and a placement of the heap
that fixes the addresses in `E`. `heads` describes the states at the heads of the enclosing
loops and, in a theorem about a call, those in which the call is over. Only a root run
(`final = true`) can finish the machine. A callee must stop before its caller resumes.

Every description, including `none`, assumes that no allocation exceeds the memory limit.
An oversized request stops the whole run, even in a callee.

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

/-- A model gap can disappear when the machine runs with more SSA values or a different heap. -/
def SafeOutcome : Outcome → Prop
  | .gap _ => False
  | _ => True

def Reaches {T : Type} (E : Array Nat) (final : Bool) (q : Option Nat) (heads : T → State → Prop) (s : State) :
    Option (T ⊕ End) → Prop
  | some (.inr e) => final = true ∧ ∃ n s', s'.control = .finished e.outcome ∧ s'.heap = e.heap ∧ e.claim ∧
      SafeOutcome e.outcome ∧ PlaceLe E s' (run n s)
  | some (.inl t) => ∃ n s', heads t s' ∧ PlaceLe E s' (run (n + 1) s)
  | none => ∀ n, q = some n → ∀ o, (run n s).control ≠ .finished o

def OutOfMemory (s : State) : Prop := ∃ k, (run k s).control = .finished (.gap outOfMemoryGap)

def Does {T : Type} (E : Array Nat) (final : Bool) (q : Option Nat) (heads : T → State → Prop) (s : State)
    (r : Option (T ⊕ End)) : Prop :=
  OutOfMemory s ∨ (∃ heap claim, claim ∧ r = some (.inr ⟨.gap undef, heap, claim⟩)) ∨ Reaches E final q heads s r

private theorem OutOfMemory.before {s t : State} (ho : OutOfMemory t) {k : Nat} (h : run k s = t) : OutOfMemory s := by
  obtain ⟨n, hn⟩ := ho
  exact ⟨k + n, by rw [run_add, h]; exact hn⟩

private theorem not_gap_of_oom {s : State} (ho : s.control = .finished (.gap outOfMemoryGap)) : ¬s.IsGap :=
  fun ⟨_, hm, ne⟩ => ne (Outcome.gap.inj (Control.finished.inj (hm.symm.trans ho)))

private theorem OutOfMemory.mono {E : Array Nat} {s t : State} (ho : OutOfMemory s) (h : PlaceLe E s t) : OutOfMemory t := by
  obtain ⟨n, hn⟩ := ho
  have hl := (h.run_mono n).resolve_left (not_gap_of_oom hn)
  obtain ⟨_, _, _, _, _, hc⟩ := hl.finished hn
  exact ⟨n, hc⟩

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

private theorem PlaceLe.run_unfinished {E : Array Nat} {s t : State} (h : PlaceLe E s t) {n : Nat}
    (hs : Unfinished (run n s)) : Unfinished (run n t) := by
  rcases h.run_mono n with ⟨_, hg, _⟩ | hl
  · exact False.elim (hs _ hg)
  · exact hl.unfinished hs

namespace Does
variable {T : Type} {E : Array Nat} {final : Bool} {q : Option Nat} {heads : T → State → Prop} {s s' : State}
    {r r₁ r₂ : Option (T ⊕ End)}

theorem done {o : Outcome} {p : Prop} (h : s.control = .finished o) (hp : p) (hs : SafeOutcome o) :
    Does E true q heads s (some (.inr ⟨o, s.heap, p⟩)) :=
  .inr (.inr ⟨rfl, 0, s, h, rfl, hp, hs, .refl _⟩)

theorem unknown (heap : Heap) : Does E final q heads s (some (.inr ⟨.gap undef, heap, True⟩)) :=
  .inr (.inl ⟨heap, True, trivial, rfl⟩)

/-- The request must fit whenever the machine has enough memory to finish the step. -/
theorem withMemory {p : Prop} (ifFits : p → Does E final q heads s r)
    (ifNot : ¬p → (run 1 s).control = .finished (.gap outOfMemoryGap)) : Does E final q heads s r := by
  by_cases hp : p
  · exact ifFits hp
  · exact .inl ⟨1, ifNot hp⟩

theorem arrive {t : T} {s₀ : State} (h : run 1 s = s') (h₀ : heads t s₀) (h' : PlaceLe E s₀ s') :
    Does E final q heads s (some (.inl t)) :=
  .inr (.inr ⟨0, s₀, h₀, h ▸ h'⟩)

theorem seg {k : Nat} (h : run k s = s') (h' : Does E final q heads s' r) : Does E final q heads s r := by
  rcases h' with ho | hu | h'
  · exact .inl (ho.before h)
  · exact .inr (.inl hu)
  right; right
  match r with
  | some (.inr o) =>
    obtain ⟨hf, n, hn⟩ := h'
    exact ⟨hf, k + n, by rw [run_add, h]; exact hn⟩
  | some (.inl t) =>
    obtain ⟨n, s₀, h₀, hn⟩ := h'
    exact ⟨k + n, s₀, h₀, by rw [Nat.add_assoc, run_add, h]; exact hn⟩
  | none =>
    intro n hq o hn
    apply h' n hq o
    rw [← h, ← run_add, Nat.add_comm]
    exact run_control _ _ _ _ hn

theorem split {p : Prop} [Decidable p] (h₁ : p → Does E final q heads s r₁) (h₂ : ¬p → Does E final q heads s r₂) :
    Does E final q heads s (if p then r₁ else r₂) := by
  by_cases hp : p
  · rw [ite_eq_left hp]; exact h₁ hp
  · rw [ite_eq_right hp]; exact h₂ hp

theorem at_ (h : s = s') (h' : Does E final q heads s' r) : Does E final q heads s r := h ▸ h'

/-- Extra SSA values and a placement fixing `E` preserve what the run does. -/
theorem mono (open_ : ∀ t s, heads t s → Unfinished s) (h : PlaceLe E s s') (hr : Does E final q heads s r) :
    Does E final q heads s' r := by
  rcases hr with ho | hu | hr
  · exact .inl (ho.mono h)
  · exact .inr (.inl hu)
  right; right
  match r with
  | some (.inr o) =>
    obtain ⟨hf, n, s₀, hc, he, hp, hs, hn⟩ := hr
    rcases h.run_mono n with hg | hl
    · obtain ⟨_, hg, _⟩ := hn.isGap_iff.mpr hg
      rw [Control.finished.inj (hc.symm.trans hg)] at hs
      exact False.elim hs
    · exact ⟨hf, n, s₀, hc, he, hp, hs, hn.trans hl⟩
  | some (.inl t) =>
    obtain ⟨n, s₀, h₀, hn⟩ := hr
    rcases h.run_mono (n + 1) with ⟨_, hg, _⟩ | hl
    · exact False.elim (hn.unfinished (open_ t _ h₀) _ hg)
    · exact ⟨n, s₀, h₀, hn.trans hl⟩
  | none => exact fun n hq => h.run_unfinished (hr n hq)

/-- The claim for more steps contains the one for fewer. -/
theorem weaken {q' : Option Nat} (h : ∀ n, q' = some n → ∃ m, q = some m ∧ n ≤ m) (hr : Does E final q heads s r) :
    Does E final q' heads s r := by
  refine hr.imp_right (Or.imp_right ?_)
  intro hr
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
theorem Does.loop {X T : Type} {E : Array Nat} {final : Bool} {q : Option Nat} {heads : T → State → Prop}
    (hh : ∀ t s, heads t s → Unfinished s) (I : X → Prop)
    (S : X → State) (body : X → Option ((X ⊕ T) ⊕ End)) (open_ : ∀ x, Unfinished (S x))
    (h : ∀ x, I x → Does (T := X ⊕ T) E final q (Sum.elim (Holding I S) heads) (S x) (body x)) (x : X) (hI : I x) :
    Does E final q heads (S x) (loop body x) := by
  have sound : ∀ x r, Import.loop body x = some r → I x → Does E final q heads (S x) (some r) := by
    apply Import.loop.partial_correctness
    intro rec ih x r hr hI
    have hx := h x hI
    split at hr
    · contradiction
    · rename_i x' hb
      rw [hb] at hx
      rcases hx with ho | ⟨_, _, _, hu⟩ | ⟨n, _, ⟨hI', rfl⟩, hn⟩
      · exact .inl ho
      · cases hu
      · exact .seg (k := n + 1) rfl (.mono hh hn (ih x' r hr hI'))
    · rename_i t hb
      rw [hb] at hx; cases hr
      rcases hx with ho | ⟨_, _, _, hu⟩ | hx
      · exact .inl ho
      · cases hu
      · exact .inr (.inr hx)
    · rename_i o hb
      rw [hb] at hx; cases hr
      rcases hx with ho | ⟨heap, claim, hc, hu⟩ | hx
      · exact .inl ho
      · cases hu; exact .inr (.inl ⟨heap, claim, hc, rfl⟩)
      · exact .inr (.inr hx)
  match hl : Import.loop body x with
  | some r => exact sound x r hl hI
  | none =>
    by_cases oom : OutOfMemory (S x)
    · exact .inl oom
    right; right
    intro N hq o ho
    -- Not after `N` steps, so not before either.
    suffices ∀ n, n ≤ N → ∀ x, I x → Import.loop body x = none → ¬OutOfMemory (S x) → Unfinished (run n (S x)) from
      this N (Nat.le_refl N) x hI hl oom o ho
    clear hl ho hI oom x o
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hN x hI hl enough o hn
      have hx := (h x hI).resolve_left enough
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
          rw [Nat.add_sub_cancel' hle] at this
          exact hk.unfinished (open_ x') _ this
        · have hn' : (run (n - (k + 1)) (run (k + 1) (S x))).control = .finished o := by
            rw [← run_add, Nat.add_sub_cancel' (by omega)]; exact hn
          have enough' : ¬OutOfMemory (S x') := fun ho => enough ((ho.mono hk).before (k := k + 1) rfl)
          exact hk.run_unfinished (ih (n - (k + 1)) (by omega) (by omega) x' hI' hl enough') o hn'
      · contradiction
      · contradiction

/-! ## Calls -/

/-- The loop heads outside every loop: none. -/
def noHeads : Empty → State → Prop := nofun

/-- Every way a call can stop has a corresponding state above the waiting frames. -/
def MovesHeads {T : Type} (s : State) (p : Placement) (rest : List Frame) (R R' : T → State → Prop) : Prop :=
  ∀ t u, R t u → Unfinished u ∧ u.world = s.world ∧ u.config = s.config ∧
    p.n ≤ u.heap.size ∧ R' t (u.place p rest)

theorem MovesHeads.empty {s : State} {p : Placement} {rest : List Frame} :
    MovesHeads s p rest noHeads noHeads := nofun

theorem MovesHeads.cons {X T : Type} {s : State} {p : Placement} {rest : List Frame}
    {S S' : X → State} {R R' : T → State → Prop}
    (hu : ∀ x, Unfinished (S x)) (hw : ∀ x, (S x).world = s.world) (hc : ∀ x, (S x).config = s.config)
    (hn : ∀ x, p.n ≤ (S x).heap.size) (he : ∀ x, (S x).place p rest = S' x)
    (tail : MovesHeads s p rest R R') :
    MovesHeads s p rest (Sum.elim (Exactly S) R) (Sum.elim (Exactly S') R') := by
  rintro (x | t) u h
  · change u = S x at h
    subst u
    exact ⟨hu x, hw x, hc x, hn x, he x⟩
  · exact tail t u h

/-- Run a call in its caller's heap. The caller's objects and waiting frames can
refer only to addresses that already exist when the call starts. -/
theorem Does.place {T : Type} {E : Array Nat} {q : Option Nat} {R R' : T → State → Prop}
    {s t : State} {r : Option (T ⊕ End)} {p : Placement} {rest : List Frame}
    (hp : p.Good s.world) (hn : p.n ≤ s.heap.size) (hs : s.Plain) (hw : s.world.Closed)
    (he : ∀ a ∈ E, a < p.big.size)
    (hb : ∀ f : Nat → Nat, (∀ a, a < p.big.size → f a = a) → p.big.map (HeapObject.move f) = p.big)
    (hr : ∀ f : Nat → Nat, (∀ a, a < p.big.size → f a = a) → rest.map (Frame.move f) = rest)
    (ht : t = s.place p rest) (moves : MovesHeads s p rest R R')
    (h : Does (Array.range p.n) false q R s r) : Does E false q R' t r := by
  rcases h with ⟨n, ho⟩ | hu | h
  · exact .inl ⟨n, by rw [ht]; exact run_place_oom hp hn hs hw rest n ho⟩
  · exact .inr (.inl hu)
  right; right
  match r with
  | some (.inr _) => cases h.1
  | some (.inl a) =>
    obtain ⟨n, u, hu, hl⟩ := h
    obtain ⟨open_, world, config, size, moved⟩ := moves a u hu
    refine ⟨n, u.place p rest, moved, ?_⟩
    rw [run_place_of_eq hp hn hs hw rest ht.symm _ (hl.unfinished open_)]
    have plain : u.Plain := by unfold State.Plain; rw [config]; exact hs
    exact hl.under (world.symm ▸ hp) size plain (world.symm ▸ hw) he hb hr
  | none =>
    intro n hq o ho
    have hu := h n hq
    rw [run_place_of_eq hp hn hs hw rest ht.symm n hu] at ho
    change (run n s).control.move p.addr = .finished o at ho
    cases hc : (run n s).control <;> rw [hc] at ho <;> cases ho
    exact hu _ hc

/-- A run that waits for `r` and goes on with `k`. -/
def after {T U : Type} (r : Option (T ⊕ End)) (k : T → Option (U ⊕ End)) : Option (U ⊕ End) :=
  match r with
  | none => none
  | some (.inl t) => k t
  | some (.inr o) => some (.inr o)

/-- Put together what a call does and what happens after it. `R t` describes the states in which the call is over. -/
theorem Does.call {T U : Type} {E : Array Nat} {final : Bool} {q : Option Nat} {heads : U → State → Prop}
    {R : T → State → Prop} {s : State} {r : Option (T ⊕ End)} {k : T → Option (U ⊕ End)}
    (hh : ∀ t s, heads t s → Unfinished s) (h : Does E false q R s r) (hk : ∀ t s, R t s → Does E final q heads s (k t)) :
    Does E final q heads s (after r k) := by
  rcases h with ho | ⟨heap, claim, hc, rfl⟩ | h
  · exact .inl ho
  · exact .inr (.inl ⟨heap, claim, hc, rfl⟩)
  match r with
  | none => exact .inr (.inr h)
  | some (.inr _) => cases h.1
  | some (.inl t) =>
    obtain ⟨n, s₀, h₀, hn⟩ := h
    exact .seg (k := n + 1) rfl (.mono hh hn (hk t s₀ h₀))

/-- `Does.call` for a call that always ends in the same way. -/
theorem Does.resume {T U : Type} {E : Array Nat} {final : Bool} {q : Option Nat} {heads : U → State → Prop}
    {R : T → State → Prop} {s : State} {t : T} {r : Option (U ⊕ End)}
    (hh : ∀ t s, heads t s → Unfinished s) (h : Does E false q R s (some (.inl t)))
    (hk : ∀ s, R t s → Does E final q heads s r) : Does E final q heads s r := by
  rcases h with ho | ⟨_, _, _, hu⟩ | ⟨n, s₀, h₀, hn⟩
  · exact .inl ho
  · cases hu
  · exact .seg (k := n + 1) rfl (.mono hh hn (hk s₀ h₀))

/-- A recursive method starts at `S x` and takes one step to `B x`. Each recursive
call must satisfy `I`, but the result of `body` depends only on the arguments. -/
theorem Does.recursion {X T : Type} {E : Array Nat} {q : Option Nat} (body : (X → Option (T ⊕ End)) → X → Option (T ⊕ End))
    (mono : Lean.Order.monotone body) (I : X → Prop) (S B : X → State) (R : X → T → State → Prop)
    (hS : ∀ x, I x → Unfinished (S x)) (first : ∀ x, I x → run 1 (S x) = B x)
    (h : ∀ q', (∀ n, q' = some n → ∃ m, q = some m ∧ n ≤ m) → ∀ f : X → Option (T ⊕ End),
      (∀ x, I x → Does E false q' (R x) (S x) (f x)) → ∀ x, I x → Does E false q' (R x) (B x) (body f x))
    (x : X) (hI : I x) : Does E false q (R x) (S x) (recursion body mono x) := by
  have sound : ∀ x r, _root_.recursion body mono x = some r → ∀ q, I x → Does E false q (R x) (S x) (some r) := by
    apply recursion.partial_correctness
    intro f ih x r hr q hI
    have := h none nofun f (fun x hI => by
      cases hf : f x with
      | none => exact .inr (.inr nofun)
      | some r => exact ih x r hf none hI) x hI
    rw [hr] at this
    refine (Does.seg (first x hI) this).imp_right (Or.imp_right ?_)
    intro h
    cases r <;> exact h
  have total : ∀ n, (∃ m, q = some m ∧ n ≤ m) → ∀ x, I x →
      Does E false (some n) (R x) (S x) (_root_.recursion body mono x) := by
    intro n
    induction n with
    | zero =>
      intro _ x hI
      cases hr : _root_.recursion body mono x with
      | some r => exact sound x r hr _ hI
      | none => right; right; intro n hn o; cases hn; exact hS x hI o
    | succ n ih =>
      intro ⟨m, hm, hle⟩ x hI
      have small : ∀ k, some n = some k → ∃ m, q = some m ∧ k ≤ m := fun k hk => by cases hk; exact ⟨m, hm, Nat.le_of_succ_le hle⟩
      have := h (some n) small (_root_.recursion body mono) (ih (small _ rfl)) x hI
      rw [← recursion_unfold body mono] at this
      cases hr : _root_.recursion body mono x with
      | some r => exact sound x r hr _ hI
      | none =>
        rw [hr] at this
        rcases this with ho | ⟨_, _, _, hu⟩ | h
        · exact .inl (ho.before (first x hI))
        · cases hu
        · right; right; intro k hk o ho; cases hk
          apply h n rfl o
          rw [← first x hI, ← run_add, Nat.add_comm]; exact ho
  cases hq : q with
  | some n => exact total n ⟨n, hq, Nat.le_refl n⟩ x hI
  | none =>
    cases hr : _root_.recursion body mono x with
    | some r => exact sound x r hr _ hI
    | none => exact .inr (.inr nofun)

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

/-- Restrict the interpreter to operations that commute with changing the heap. -/
def localConfig (cfg : Config) : Config := { cfg with localOnly := true }

def localState (s : State) : State := { s with config := localConfig s.config }

/-- Every claim is about the ordinary interpreter. The proof may run the local fragment instead. -/
def Runs {T : Type} (E : Array Nat) (heads : T → State → Prop) (s : State) (r : Option (T ⊕ End)) : Prop :=
  (∀ q, Does E true q heads s r) ∨ (∀ q, Does E true q heads (localState s) r)

theorem Runs.normal {T : Type} {E : Array Nat} {heads : T → State → Prop} {s : State} {r : Option (T ⊕ End)}
    (h : ∀ q, Does E true q heads s r) : Runs E heads s r := .inl h

theorem Runs.restricted {T : Type} {E : Array Nat} {heads : T → State → Prop} {s : State} {r : Option (T ⊕ End)}
    (h : ∀ q, Does E true q heads (localState s) r) : Runs E heads s r := .inr h

private theorem enough_for_run {s u : State} (enough : ∀ k, (run k s).control ≠ .finished (.gap outOfMemoryGap))
    (hu : u = s ∨ u = localState s) : ¬OutOfMemory u := by
  rintro ⟨k, hk⟩
  apply enough k
  rcases hu with rfl | rfl
  · exact hk
  · rw [(run_local k s).resolve_left (not_gap_of_oom hk)]
    exact hk

theorem Runs.never {E : Array Nat} {s : State} (h : Runs E noHeads s none)
    (enough : ∀ k, (run k s).control ≠ .finished (.gap outOfMemoryGap)) (n : Nat) : Unfinished (run n s) := by
  have aux {u : State} (hu : u = s ∨ u = localState s) (h : Does E true (some n) noHeads u none) :
      Unfinished (run n u) := by
    rcases h.resolve_left (enough_for_run enough hu) with ⟨_, _, _, he⟩ | h
    · cases he
    · exact h n rfl
  rcases h with h | h
  · exact aux (.inl rfl) (h (some n))
  have hu := aux (.inr rfl) (h (some n))
  rcases run_local n s with ⟨_, hg, _⟩ | he
  · exact False.elim (hu _ hg)
  · rw [he]; exact hu

theorem Runs.finished {E : Array Nat} {s : State} {e : End} (h : Runs E noHeads s (some (.inr e)))
    (enough : ∀ k, (run k s).control ≠ .finished (.gap outOfMemoryGap)) :
    (e.outcome = .gap undef ∧ e.claim) ∨ ∃ (n : Nat) (p : Placement), p.Good s.world ∧ p.Fixes E ∧ p.n ≤ e.heap.size ∧
      (run n s).heap = p.heap e.heap ∧ (run n s).control = .finished (e.outcome.move p.addr) ∧ e.claim := by
  suffices ∀ u : State, u = s ∨ u = localState s → Does E true none noHeads u (some (.inr e)) →
      (e.outcome = .gap undef ∧ e.claim) ∨ ∃ (n : Nat) (p : Placement), p.Good s.world ∧ p.Fixes E ∧ p.n ≤ e.heap.size ∧
        (run n s).heap = p.heap e.heap ∧ (run n s).control = .finished (e.outcome.move p.addr) ∧ e.claim by
    rcases h with h | h
    · exact this s (.inl rfl) (h none)
    · exact this (localState s) (.inr rfl) (h none)
  rintro u hu (ho | ⟨_, _, hc, he⟩ | ⟨_, n, t, hc, hh, claim, safe, le⟩)
  · exact (enough_for_run enough hu ho).elim
  · cases he; exact .inl ⟨rfl, hc⟩
  have hw : t.world = s.world := by
    have ht : (run n u).world = t.world := by obtain ⟨_, _, _, _, _, _, eq⟩ := le.witness; rw [eq]; rfl
    rw [← ht, run_world]
    rcases hu with rfl | rfl <;> rfl
  obtain ⟨p, hp, hf, hn, he, ho⟩ := le.finished hc
  refine .inr ⟨n, p, hw ▸ hp, hf, hh ▸ hn, ?_, ?_, claim⟩
  all_goals
    rcases hu with rfl | rfl
    · first | exact he.trans (congrArg p.heap hh) | exact ho
    · rcases run_local n s with hg | hr
      · obtain ⟨_, hg, _⟩ := le.isGap_iff.mpr hg
        rw [Control.finished.inj (hc.symm.trans hg)] at safe
        exact False.elim safe
      · rw [hr]; first | exact he.trans (congrArg p.heap hh) | exact ho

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

theorem elim_does {A B U : Type} {E : Array Nat} {final : Bool} {q : Option Nat} {heads : U → State → Prop}
    {R : A → State} {R' : B → State → Prop} {k : A → Option (U ⊕ End)} {k' : B → Option (U ⊕ End)}
    (h : ∀ a, Does E final q heads (R a) (k a)) (h' : ∀ b s, R' b s → Does E final q heads s (k' b)) :
    ∀ t s, Sum.elim (Exactly R) R' t s → Does E final q heads s (Sum.elim k k' t)
  | .inl a, _, rfl => h a
  | .inr b, s, hs => h' b s hs

theorem noHeads_does {U : Type} {E : Array Nat} {final : Bool} {q : Option Nat} {heads : U → State → Prop}
    (k : Empty → Option (U ⊕ End)) : ∀ t s, noHeads t s → Does E final q heads s (k t) := nofun

/-- `Does.resume` for a known state. -/
theorem resume_exactly {T : Type} {S : T → State} {t : T} {P : State → Prop} (h : P (S t)) : ∀ s, Exactly S t s → P s := by
  rintro _ rfl; exact h

theorem holding_self {T : Type} {I : T → Prop} {S : T → State} {t : T} (h : I t) : Holding I S t (S t) :=
  ⟨h, rfl⟩

theorem MovesHeads.holding {X T : Type} {s : State} {p : Placement} {rest : List Frame}
    {I : X → Prop} {S S' : X → State} {R R' : T → State → Prop}
    (hu : ∀ x, I x → Unfinished (S x)) (hw : ∀ x, I x → (S x).world = s.world)
    (hc : ∀ x, I x → (S x).config = s.config) (hn : ∀ x, I x → p.n ≤ (S x).heap.size)
    (he : ∀ x, I x → (S x).place p rest = S' x) (tail : MovesHeads s p rest R R') :
    MovesHeads s p rest (Sum.elim (Holding I S) R) (Sum.elim (Holding I S') R') := by
  rintro (x | t) u h
  · obtain ⟨hx, rfl⟩ := show Holding I S x u from h
    exact ⟨hu x hx, hw x hx, hc x hx, hn x hx, hx, he x hx⟩
  · exact tail t u h

theorem elim_holding {A B U : Type} {E : Array Nat} {final : Bool} {q : Option Nat} {heads : U → State → Prop}
    {I : A → Prop} {R : A → State} {R' : B → State → Prop} {k : A → Option (U ⊕ End)} {k' : B → Option (U ⊕ End)}
    (h : ∀ a, I a → Does E final q heads (R a) (k a)) (h' : ∀ b s, R' b s → Does E final q heads s (k' b)) :
    ∀ t s, Sum.elim (Holding I R) R' t s → Does E final q heads s (Sum.elim k k' t)
  | .inl a, _, ⟨ha, rfl⟩ => h a ha
  | .inr b, s, hs => h' b s hs

theorem resume_holding {T : Type} {I : T → Prop} {S : T → State} {t : T} {P : State → Prop}
    (h : I t → P (S t)) : ∀ s, Holding I S t s → P s := by
  rintro _ ⟨ht, rfl⟩; exact h ht

end J2L.Import
