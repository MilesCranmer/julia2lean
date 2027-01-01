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

/-- The memory that empty vectors of `Int` share, and the objects when a call gets `Int[]`. -/
def sharedAddress : Nat := match emptyMemoryOf session Int64 (sessionHeap session) with
  | .ok (.obj m, _) => m
  | _ => 0
def withShared (heap : Heap) : Heap := match emptyMemoryOf session Int64 heap with
  | .ok (_, between) => between
  | _ => #[]

theorem shared_exists : emptyMemoryOf session Int64 (sessionHeap session) = .ok (.obj sharedAddress, withShared (sessionHeap session)) := by
  by_evaluation

/-- The theorems speak about the empty vector on the shared memory: a call can get it for `#[]`. -/
theorem shared_placed : ∃ v memory, PlacedOnShared session Int64 (sessionHeap session) v memory ∧
    JuliaType.placed session (#[] : Array Int64) (sessionHeap session) v memory :=
  have h : PlacedOnShared session Int64 (sessionHeap session) _ _ := ⟨_, _, shared_exists, rfl, rfl⟩
  ⟨_, _, h, .inr ⟨rfl, h⟩⟩

/-- `total` of it is 0 in the interpreter. -/
theorem total_of_shared (v : Val) (memory : Heap) (h : PlacedOnShared session Int64 (sessionHeap session) v memory) :
    AgreesIn session (Config.forWorld session) memory total.julia [v] (some (.ok (0 : Int64))) fun s returned after =>
      JuliaType.represents session after s returned ∧ JuliaType.represents session after (#[] : Array Int64) v := by
  have zero : total #[] = some 0 := by by_evaluation
  have := total.agrees #[] v memory (.inr ⟨rfl, h⟩)
  rw [zero] at this
  exact this

/-- The memory after a call got `Int[]` as its first argument. -/
def afterFirst : Heap :=
  (withShared (sessionHeap session)).push (vectorObject session Int64 sharedAddress (.ofNat 64 (memoryAddress sharedAddress)) 0)

/-- What `Int[]` makes is that vector: the same value with the same memory. -/
theorem made_is_shared : ∃ steps v, (run steps (startState session (Config.forWorld session) made.julia [])).outcome = .returned v ∧
    (run steps (startState session (Config.forWorld session) made.julia [])).heap = afterFirst ∧
    PlacedOnShared session Int64 (sessionHeap session) v afterFirst := by
  let cfg := Config.forWorld session
  rcases made._run cfg.nanChoice cfg.negativeDefaultNaN (defaultFused session) none neverSame (fun _ _ => []) none with
    ⟨_, _, _, h⟩ | ⟨n, control, heap, _⟩
  · cases h
  · exact ⟨n, _, outcome_finished control, heap.trans (by by_evaluation), _, _, shared_exists, by by_evaluation, rfl⟩

/-- A second argument `Int[]` is another vector on the same memory. -/
theorem two_share : emptyMemoryOf session Int64 afterFirst = .ok (.obj sharedAddress, afterFirst) := by by_evaluation

theorem two_placed : ∃ v w memory, JuliaType.placed session (#[] : Array Int64) (sessionHeap session) v afterFirst ∧
    JuliaType.placed session (#[] : Array Int64) afterFirst w memory :=
  ⟨_, _, _, .inr ⟨rfl, _, _, shared_exists, rfl, rfl⟩, .inr ⟨rfl, _, _, two_share, rfl, rfl⟩⟩

example (x : Float) : first_or #[] x = x := by by_evaluation
example (n : Named) : count_items n = n.items.size.toInt64 + n.id := rfl
