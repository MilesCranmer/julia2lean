import Functions

/-- What Julia makes of `Dict(3 => 7)`. -/
def one : «Dict{Int64, Int64}» :=
  { slots := ⟨#[252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, keys := ⟨#[3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    vals := ⟨#[7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ndel := 0, count := 1, age := 2, idxfloor := 1, maxprobe := 0 }

/-- The same after Julia deleted the key. The bytes of the pair stay where they were. -/
def none_left : «Dict{Int64, Int64}» :=
  { one with slots := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, count := 0, age := 3 }

theorem forget_there : forget! one 3 = some (.ok none_left) := by cbv

theorem forget_absent : forget! one 4 = some (.ok one) := by cbv

theorem forget_empty (d : «Dict{Int64, Int64}») (k : Int64) (h : d.count = 0) : forget! d k = some (.ok d) := by
  cases d
  subst h
  rfl

theorem forget_false : ¬∀ d k, forget! d k = some (.ok d) := by refute

theorem take_there : take_key! one 3 = some (.ok (7, none_left)) := by cbv

theorem take_absent : take_key! one 4 = some (.error .KeyError) := by cbv

theorem take_false : ¬∀ d k, take_key! d k = some (.error .KeyError) := fun h =>
  nomatch take_there.symm.trans (h one 3)

theorem missing_law (p q r : Float) : missing_ids #[⟨5, 0, p⟩, ⟨6, 2, q⟩, ⟨7, 0, r⟩] = some #[5, 7] := by cbv

theorem missing_false : ¬∀ parts, missing_ids parts = some #[] := by refute

-- A mistake of the importer is never shown as a goal without a context.
#guard J2L.Import.explainPanic { exitCode := 1, stdout := "", stderr := "PANIC at f Lean.File:1:2: reason" } "unknown goal" ==
  "its proof stops at a mistake in julia2lean (f Lean.File:1:2: reason). Please report it with this function"
