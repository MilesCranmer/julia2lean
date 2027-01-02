import Julia2Lean.Import.PlaceStep
import Julia2Lean.Import.PlaceLift

/-!
# Changing the heap around a run

`PlaceLe E s t` lets the engine use a proof about `s` for `t`. It may discard
unreachable objects and unused SSA values. Addresses in `E` have to stay fixed.
-/

namespace J2L.Import

private theorem run_next (n : Nat) (s : State) : run (n + 1) s = run n (step s) := by
  cases hc : s.control with
  | finished o => rw [run, hc, show step s = s by simp [step, hc], run_finished n _ _ hc]
  | _ => simp only [run, hc]

private theorem active_of_next {s : State} {n : Nat}
    (h : ∀ o, (run n (step s)).control = .finished o → o = .gap outOfMemoryGap) :
    s.Active := by
  by_cases hf : s.frames = []
  · right
    have next : ∀ o, (step s).control = .finished o → o = .gap outOfMemoryGap := by
      intro o ho
      exact h o (by rw [run_finished n _ _ ho, ho])
    cases hc : s.control with
    | call f xs => exact .inl ⟨f, xs, rfl⟩
    | finished o => exact .inr ⟨o, rfl⟩
    | returning v =>
      have e := next (observedReturn v) (by simp [step, hc, hf])
      unfold observedReturn at e
      split at e
      · exact False.elim ((by decide : addressChoiceGap ≠ outOfMemoryGap) (Outcome.gap.inj e))
      · contradiction
    | running =>
      have e := next (.gap "empty execution frame stack") (by simp [step, hc, hf])
      exact False.elim ((by decide : "empty execution frame stack" ≠ outOfMemoryGap) (Outcome.gap.inj e))
    | unwinding e => cases next (.threw e) (by simp [step, hc, hf])
  · exact .inl hf

private theorem place_run {p : Placement} {s : State} (hp : p.Good s.world) (hn : p.n ≤ s.heap.size)
    (hs : s.Plain) (hw : s.world.Closed) (rest : List Frame) (n : Nat)
    (hr : rest = [] ∨ ∀ o, (run n s).control = .finished o → o = .gap outOfMemoryGap) :
    (run n s).IsGap ∨ (run n (s.place p rest) = (run n s).place p rest ∧
      (run n s).world = s.world ∧ (run n s).Plain ∧ p.n ≤ (run n s).heap.size) := by
  induction n generalizing s with
  | zero => exact .inr ⟨rfl, rfl, hs, hn⟩
  | succ n ih =>
    rw [run_next] at hr
    rw [run_next, run_next]
    have gap (h : (step s).IsGap) : (run n (step s)).IsGap := by
      obtain ⟨m, hm, ne⟩ := h
      exact ⟨m, by rw [run_finished n _ _ hm, hm], ne⟩
    rcases step_place hp hn hs hw rest (hr.imp_right active_of_next) with hg | eq
    · exact .inl (gap hg)
    rw [eq]
    obtain ⟨he, hs', hn'⟩ := step_place_preserves hs
    rcases ih (he.symm ▸ hp) (Nat.le_trans hn hn') hs' (he.symm ▸ hw) hr with hg | ⟨hrun, hw', h⟩
    · exact .inl hg
    · exact .inr ⟨hrun, hw'.trans he, h⟩

/-- With a caller, stop the small run when it is about to return or unwind.
Without a caller the same equation holds all the way to a final outcome. -/
theorem run_place {p : Placement} {s : State} (hp : p.Good s.world) (hn : p.n ≤ s.heap.size)
    (hs : s.Plain) (hw : s.world.Closed) (rest : List Frame) (n : Nat)
    (hr : rest = [] ∨ ∀ o, (run n s).control ≠ .finished o) :
    (run n s).IsGap ∨ run n (s.place p rest) = (run n s).place p rest :=
  (place_run hp hn hs hw rest n (hr.imp_right fun h o he => (h o he).elim)).imp_right And.left

theorem run_place_oom {p : Placement} {s : State} (hp : p.Good s.world) (hn : p.n ≤ s.heap.size)
    (hs : s.Plain) (hw : s.world.Closed) (rest : List Frame) (n : Nat)
    (ho : (run n s).control = .finished (.gap outOfMemoryGap)) :
    (run n (s.place p rest)).control = .finished (.gap outOfMemoryGap) := by
  rcases place_run hp hn hs hw rest n (.inr fun o he => Control.finished.inj (he.symm.trans ho)) with
    ⟨msg, hm, ne⟩ | ⟨eq, _⟩
  · exact (ne (Outcome.gap.inj (Control.finished.inj (hm.symm.trans ho)))).elim
  · rw [eq]; simp only [State.place, ho, Control.move, Outcome.move]

/-- A concrete call certificate leaves the waiting stack opaque to reduction. -/
theorem run_place_of_eq {p : Placement} {s t : State} (hp : p.Good s.world) (hn : p.n ≤ s.heap.size)
    (hs : s.Plain) (hw : s.world.Closed) (rest : List Frame) (ht : s.place p rest = t) (n : Nat)
    (hr : ∀ o, (run n s).control ≠ .finished o) : run n t = (run n s).place p rest := by
  subst t
  exact (run_place hp hn hs hw rest n (.inr hr)).resolve_left fun ⟨_, h, _⟩ => hr _ h

/-- Adding only SSA values works even for runs outside the local fragment. -/
def PlaceLe (E : Array Nat) (s t : State) : Prop :=
  StateLe s t ∨ (s.Plain ∧ s.world.Closed ∧ ∃ p : Placement, p.Good s.world ∧ p.Fixes E ∧
    p.n ≤ s.heap.size ∧ StateLe (s.place p []) t)

notation:50 s:51 " ≼[" E:0 "] " t:51 => PlaceLe E s t

namespace PlaceLe

variable {E : Array Nat} {s t u : State}

theorem refl (s : State) : s ≼[E] s := .inl (.refl _)

theorem of_ssa (h : StateLe s t) : s ≼[E] t := .inl h

theorem of_eq {p : Placement} (hp : p.Good s.world) (hf : p.Fixes E) (hn : p.n ≤ s.heap.size)
    (hs : s.Plain) (hw : s.world.Closed) (he : s.place p [] = t) : s ≼[E] t :=
  .inr ⟨hs, hw, p, hp, hf, hn, he ▸ StateLe.refl _⟩

theorem of_place {p : Placement} (hp : p.Good s.world) (hf : p.Fixes E) (hn : p.n ≤ s.heap.size)
    (hs : s.Plain) (hw : s.world.Closed) (he : StateLe (s.place p []) t) : s ≼[E] t :=
  .inr ⟨hs, hw, p, hp, hf, hn, he⟩

private def empty : Placement := ⟨#[], #[]⟩

private theorem empty_addr : empty.addr = id := by
  funext i
  simp [Placement.addr, Placement.n, empty]

private theorem place_empty (s : State) : s.place empty [] = s := by
  simp [State.place, Placement.heap, empty_addr, show empty.n = 0 from rfl,
    show empty.big = #[] from rfl]

theorem witness (h : s ≼[E] t) : ∃ p : Placement, p.Good s.world ∧ p.Fixes E ∧
    p.n ≤ s.heap.size ∧ StateLe (s.place p []) t := by
  rcases h with h | ⟨_, _, he⟩
  · refine ⟨empty, ⟨?_, ?_, ?_⟩, ?_, Nat.zero_le _, by rwa [place_empty]⟩
    · exact fun i hi => (Nat.not_lt_zero i hi).elim
    · exact fun i hi => (Nat.not_lt_zero i hi).elim
    · intro i _; rw [empty_addr]; rfl
    · intro i _; rw [empty_addr]; rfl
  · exact he

private theorem ssa_trans (a : StateLe s t) (b : StateLe t u) : StateLe s u := by
  obtain ⟨gs, hgs, rfl⟩ := a
  obtain ⟨ks, hks, rfl⟩ := b
  exact ⟨_, hgs.trans hks, rfl⟩

private theorem compose {p q : Placement} (hp : p.Good s.world) (hq : q.Good s.world)
    (hn : p.n ≤ s.heap.size) (hm : q.n ≤ (p.heap s.heap).size) :
    s.place (p.comp q s.heap) [] = (s.place p []).place q [] := by
  simp only [State.place, hp.heap_comp hq hn hm HeapObject.move_move, Placement.addr_comp hn hm,
    List.append_nil, List.map_map, moveBindings_moveBindings, Val.move_move, Control.move_move]
  simp [Function.comp_def]

theorem trans (h : s ≼[E] t) (h' : t ≼[E] u) : s ≼[E] u := by
  rcases h' with h' | ⟨ht, hw, q, hq, hg, hm, hb⟩
  · rcases h with h | ⟨hs, hw, p, hp, hf, hn, h⟩
    · exact of_ssa (ssa_trans h h')
    · exact of_place hp hf hn hs hw (ssa_trans h h')
  obtain ⟨p, hp, hf, hn, ha⟩ := h.witness
  obtain ⟨gs, hgs, rfl⟩ := ha
  change q.Good s.world at hq
  change q.n ≤ (p.heap s.heap).size at hm
  refine of_place (hp.comp hq hn hm) ?_ (by simp [Placement.n_comp]) ht hw ?_
  · intro i hi
    rw [Placement.addr_comp hn hm, Function.comp_apply, hf i hi, hg i hi]
  · rw [compose hp hq hn hm]
    exact ssa_trans (StateLe.place ⟨gs, hgs, rfl⟩ q) hb

private theorem add_rest {fs gs : List Frame} {stage : Stage} (h : FramesLe [] stage fs gs) (rest : List Frame) :
    FramesLe [] stage (fs ++ rest) (gs ++ rest) := by
  induction h with
  | rest => exact .refl _
  | cons h hn _ ih => exact .cons h hn ih

/-- A method may discard its own garbage while keeping its caller's
objects and waiting frames unchanged. -/
theorem under {p : Placement} {rest : List Frame} (h : s ≼[Array.range p.n] t) (hp : p.Good s.world)
    (hn : p.n ≤ s.heap.size) (hs : s.Plain) (hw : s.world.Closed) (he : ∀ a ∈ E, a < p.big.size)
    (hb : ∀ f : Nat → Nat, (∀ a, a < p.big.size → f a = a) → p.big.map (HeapObject.move f) = p.big)
    (hr : ∀ f : Nat → Nat, (∀ a, a < p.big.size → f a = a) → rest.map (Frame.move f) = rest) :
    s.place p rest ≼[E] t.place p rest := by
  obtain ⟨q, hq, hf, hm, hssa⟩ := h.witness
  obtain ⟨r, hg, hl, fix, commute, heaps⟩ := hp.lift hq hf hn hm hb
  refine of_place hg (fun a ha => fix a (he a ha)) hl hs hw ?_
  have eq : (s.place p rest).place r [] = (s.place q []).place p rest := by
    have val : Val.move r.addr ∘ Val.move p.addr = Val.move p.addr ∘ Val.move q.addr := by
      funext v; simp only [Function.comp_apply, Val.move_move, commute]
    have frame : Frame.move r.addr ∘ Frame.move p.addr = Frame.move p.addr ∘ Frame.move q.addr := by
      funext fr; simp only [Function.comp_apply, Frame.move_move, commute]
    simp only [State.place, List.append_nil, List.map_append, List.map_map, frame, val, hr _ fix,
      heaps, Val.move_move, Control.move_move, moveBindings_moveBindings, commute]
  rw [eq]
  obtain ⟨gs, hgs, rfl⟩ := hssa
  refine ⟨_, ?_, rfl⟩
  rw [show stageOf ((s.place q []).place p rest).control = stageOf (s.place q []).control from stageOf_move _ _]
  exact add_rest (hgs.move p.addr) rest

theorem control (h : s ≼[E] t) : ∃ p : Placement, p.Good s.world ∧ p.Fixes E ∧
    p.n ≤ s.heap.size ∧ t.heap = p.heap s.heap ∧ t.control = s.control.move p.addr := by
  obtain ⟨p, hp, hf, hn, _, _, rfl⟩ := h.witness
  exact ⟨p, hp, hf, hn, rfl, rfl⟩

theorem finished (h : s ≼[E] t) {o : Outcome} (ho : s.control = .finished o) :
    ∃ p : Placement, p.Good s.world ∧ p.Fixes E ∧ p.n ≤ s.heap.size ∧
      t.heap = p.heap s.heap ∧ t.control = .finished (o.move p.addr) := by
  obtain ⟨p, hp, hf, hn, he, hc⟩ := h.control
  exact ⟨p, hp, hf, hn, he, by rw [hc, ho]; rfl⟩

theorem unfinished (h : s ≼[E] t) (hs : ∀ o, s.control ≠ .finished o) : ∀ o, t.control ≠ .finished o := by
  obtain ⟨p, _, _, _, _, hc⟩ := h.control
  intro o ho
  rw [hc] at ho
  cases e : s.control <;> first | exact False.elim (hs _ e) | rw [e] at ho; cases ho

theorem isGap_iff (h : s ≼[E] t) : s.IsGap ↔ t.IsGap := by
  obtain ⟨p, _, _, _, _, hc⟩ := h.control
  unfold State.IsGap
  rw [hc]
  cases s.control <;> simp [Control.move]
  rename_i o
  cases o <;> simp [Outcome.move]

theorem run_mono (h : s ≼[E] t) (n : Nat) : (run n s).IsGap ∨ run n s ≼[E] run n t := by
  rcases h with h | ⟨hs, hw, p, hp, hf, hn, he⟩
  · rcases Import.run_mono h n with hu | h'
    · exact .inl ⟨undef, hu, by decide⟩
    · exact .inr (.inl h')
  rcases place_run hp hn hs hw [] n (.inl rfl) with hg | ⟨eq, ew, hs', hn'⟩
  · exact .inl hg
  rcases Import.run_mono he n with hu | h'
  · unfold Undef at hu
    rw [eq] at hu
    have hplace : run n s ≼[E] (run n s).place p [] :=
      of_eq (ew.symm ▸ hp) hf hn' hs' (ew.symm ▸ hw) rfl
    exact .inl (hplace.isGap_iff.mpr ⟨undef, hu, by decide⟩)
  · rw [eq] at h'
    exact .inr (of_place (ew.symm ▸ hp) hf hn' hs' (ew.symm ▸ hw) h')

end PlaceLe
end J2L.Import
