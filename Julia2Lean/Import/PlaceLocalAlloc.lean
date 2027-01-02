import Julia2Lean.Import.PlaceDefs

/-! Running with `assumeMemory` preserves a result or stops at the first allocation
that exceeds the limit. In either case a bind skips exactly the same continuations
until the allocation fails. -/

namespace J2L.Import.MemoryMode

abbrev assumingMemory (c : Config) : Config := { c with assumeMemory := true }

def Tracks (r t : Result α) : Prop := t = .gap outOfMemoryGap ∨ r = t

theorem Tracks.refl (r : Result α) : Tracks r r := .inr rfl

theorem Tracks.bind {r t : Result α} {f g : α → Result β} (h : Tracks r t)
    (k : ∀ a, Tracks (f a) (g a)) : Tracks (r >>= f) (t >>= g) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  cases r with
  | ok a => exact k a
  | _ => exact .inr rfl

theorem Tracks.ite {p : Prop} [Decidable p] {a b c d : Result α}
    (h : Tracks a b) (k : Tracks c d) : Tracks (if p then a else c) (if p then b else d) := by
  split <;> assumption

theorem Tracks.fold {xs : List α} {b : β} {f g : β → α → Result β}
    (h : ∀ b a, Tracks (f b a) (g b a)) : Tracks (xs.foldlM f b) (xs.foldlM g b) := by
  induction xs generalizing b with
  | nil => exact .inr rfl
  | cons a xs ih => exact (h b a).bind fun b => ih (b := b)

theorem Tracks.forList {xs : List α} {b : β} {f g : α → β → Result (ForInStep β)}
    (h : ∀ a b, Tracks (f a b) (g a b)) : Tracks (forIn xs b f) (forIn xs b g) := by
  induction xs generalizing b with
  | nil => exact .inr rfl
  | cons a xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    apply (h a b).bind
    rintro (b | b)
    · exact .inr rfl
    · exact ih

theorem Tracks.forRange {xs : Std.Legacy.Range} {b : β} {f g : Nat → β → Result (ForInStep β)}
    (h : ∀ a b, Tracks (f a b) (g a b)) : Tracks (forIn xs b f) (forIn xs b g) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  exact Tracks.forList h

variable (w : World) (heap : Heap) (cfg : Config)

set_option maxHeartbeats 1000000

scoped macro "track_with " rule:tactic : tactic => `(tactic|
  repeat' first
    | with_reducible exact Tracks.refl _
    | with_reducible apply Tracks.bind
    | with_reducible apply Tracks.ite
    | (intro x; try dsimp only)
    | with_reducible ($rule:tactic)
    | split
    | exact Tracks.refl _)

scoped macro "track" : tactic => `(tactic| track_with fail)

theorem memoryNew (t n : Val) :
    Tracks (J2L.memoryNew w heap cfg t n) (J2L.memoryNew w heap (assumingMemory cfg) t n) := by
  unfold J2L.memoryNew
  track
  all_goals exact .inl rfl

theorem allocString (len : Nat) :
    Tracks (J2L.allocString w heap cfg len) (J2L.allocString w heap (assumingMemory cfg) len) := by
  simp only [J2L.allocString, assumingMemory]
  track
  all_goals exact .inl rfl

theorem allocExpr (head : Val) (n : Nat) :
    Tracks (J2L.allocExpr w heap cfg head n) (J2L.allocExpr w heap (assumingMemory cfg) head n) := by
  unfold J2L.allocExpr
  track
  all_goals exact memoryNew _ _ _ _ _

theorem newExpr (head : Val) (args : List Val) :
    Tracks (J2L.newExpr w heap cfg head args) (J2L.newExpr w heap (assumingMemory cfg) head args) := by
  unfold J2L.newExpr
  track
  all_goals exact allocExpr _ _ _ _ _

theorem copyAst (fuel : Nat) (v : Val) :
    Tracks (J2L.copyAst w cfg fuel heap v) (J2L.copyAst w (assumingMemory cfg) fuel heap v) := by
  induction fuel generalizing heap v with
  | zero => exact .inr rfl
  | succ fuel ih =>
    have refs (a m) : (memoryRegion (assumingMemory cfg) a m).ref = (memoryRegion cfg a m).ref := rfl
    simp only [J2L.copyAst, refs]
    track
    all_goals first | exact allocExpr _ _ _ _ _ | apply Tracks.fold
    track
    all_goals exact ih _ _

theorem copyString (p : Pointer) (len : Nat) :
    Tracks (J2L.copyString w heap cfg p len) (J2L.copyString w heap (assumingMemory cfg) p len) := by
  unfold J2L.copyString
  apply (allocString w heap cfg len).bind
  intro x
  exact .inr rfl

theorem memoryToString (m : Val) (len : Nat) :
    Tracks (J2L.memoryToString w heap cfg m len) (J2L.memoryToString w heap (assumingMemory cfg) m len) := by
  have known (a m) : (memoryRegion (assumingMemory cfg) a m).known = (memoryRegion cfg a m).known := rfl
  simp only [J2L.memoryToString, known]
  track
  all_goals exact allocString _ _ _ _

end J2L.Import.MemoryMode
