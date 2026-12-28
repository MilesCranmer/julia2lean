import Julia2Lean.Runtime.Machine

/-! # Facts about whole runs of the machine -/

namespace J2L

theorem run_finished (n : Nat) (s : State) (o : Outcome) (h : s.control = .finished o) :
    run n s = s := by
  cases n <;> simp [run, h]

theorem run_add (a b : Nat) (s : State) : run (a + b) s = run b (run a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add]
    cases h : s.control with
    | finished o => simp [run, h, run_finished b s o h]
    | _ => simp [run, h, ih]

theorem run_control (n k : Nat) (s : State) (o : Outcome) (h : (run n s).control = .finished o) :
    (run (n + k) s).control = .finished o := by
  rw [run_add, run_finished k _ o h, h]

/-- The body of a frame of method `id` whose code comes from `code`. -/
def methodBody (w : World) (id : Nat) (code : FrameCode) : CodeInfo :=
  (frameCode w id code).getD default

end J2L
