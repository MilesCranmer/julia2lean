import Functions
open J2L J2L.Import

open Lean Elab Term in
/-- The Julia session of the imported functions. -/
elab "session" : term => do
  let some w := (← getConstInfo `total.agrees).type.find? fun e => e.isConst && e.constName!.getString! == "world"
    | throwError "no session"
  return w

open Lean Elab Tactic Meta in
/-- Prove an equation where both sides are the same once the kernel evaluates them. -/
elab "by_evaluation" : tactic => do
  let goal ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← goal.getType)).eq? | throwError "not an equation"
  goal.assign (← mkEqRefl a)
  replaceMainGoal []

noncomputable section

/-- An `Int[]` argument, including a memory with zero capacity. -/
def withEmpty (before : Heap) : Heap :=
  withVector session Int64 (bitsCoding 64 8) (.inline 8 (.bits (.dt (session).wk.int64 []) 64))
    false before 0 #[] {} 0 0

theorem empty_placed (before : Heap) :
    JuliaType.placed session (#[] : Array Int64) before (.obj before.size) (withEmpty before) := by
  let l := Layout.bits (.dt (session).wk.int64 []) 64
  refine ⟨.inline 8 l, 8, l, false, 0, 0, {}, ?_, .inl rfl, by decide, by decide, by decide, fit_empty, fun _ => rfl, rfl, rfl, ?_⟩
  · by_evaluation
  · intro i hi; cases hi

/-- The method theorem covers this concrete placement. -/
theorem total_of_empty :
    AgreesIn session (Config.forWorld session) (withEmpty (sessionHeap session)) total.julia
      [.obj (sessionHeap session).size] (some (.ok (0 : Int64))) fun s returned after =>
      JuliaType.represents session after s returned ∧
      JuliaType.represents session after (#[] : Array Int64) (.obj (sessionHeap session).size) := by
  have zero : total #[] = some 0 := by by_evaluation
  have h := total.agrees #[] _ _ (empty_placed _)
  rw [zero] at h
  exact h

/-- `Int[]` also returns the empty vector when the method constructs it. -/
theorem made_empty : AgreesWith session (Config.forWorld session) made.julia [] (some (.ok (#[] : Array Int64))) :=
  made.agrees

def afterFirst := withEmpty (sessionHeap session)

theorem two_placed :
    JuliaType.placed session (#[] : Array Int64) (sessionHeap session) (.obj (sessionHeap session).size) afterFirst ∧
    JuliaType.placed session (#[] : Array Int64) afterFirst (.obj afterFirst.size) (withEmpty afterFirst) :=
  ⟨empty_placed _, empty_placed _⟩

/-- Even though the two vector arguments have separate heap entries, Julia sees one empty memory. -/
theorem two_share : identical session (withEmpty afterFirst) {}
    (.obj ((sessionHeap session).size + 1)) (.obj (afterFirst.size + 1)) = .ok true := by by_evaluation

example (x : Float) : first_or #[] x = x := by by_evaluation
example (n : Named) : count_items n = n.items.size.toInt64 + n.id := rfl
