import Julia2Lean.Import.PlaceLocalAlloc

namespace J2L.Import.MemoryMode

variable (w : World) (heap : Heap) (cfg : Config)

set_option maxHeartbeats 1000000

private theorem allocIndices (np len : Nat) :
    Tracks (IdentitySet.allocIndices w heap cfg np len)
      (IdentitySet.allocIndices w heap (assumingMemory cfg) np len) := by
  simp only [IdentitySet.allocIndices]
  track
  all_goals exact memoryNew _ _ _ _ _

private theorem rehash (fuel : Nat) (keys idxs : Val) (size np : Nat) :
    Tracks (IdentitySet.rehash fuel w heap cfg keys idxs size np)
      (IdentitySet.rehash fuel w heap (assumingMemory cfg) keys idxs size np) := by
  induction fuel generalizing heap size with
  | zero => exact .inr rfl
  | succ fuel ih =>
    simp only [IdentitySet.rehash]
    track
    all_goals first | exact allocIndices _ _ _ _ _ | apply Tracks.forList
    track
    all_goals exact ih _ _

private theorem insert (fuel : Nat) (keys idxs : Val) (i : Nat) :
    Tracks (IdentitySet.insert fuel w heap cfg keys idxs i)
      (IdentitySet.insert fuel w heap (assumingMemory cfg) keys idxs i) := by
  induction fuel generalizing heap idxs with
  | zero => exact .inr rfl
  | succ fuel ih =>
    simp only [IdentitySet.insert]
    track_with (first | exact rehash _ _ _ _ _ _ _ _ | exact ih _ _)

private theorem putKey (keys key p : Val) :
    Tracks (IdentitySet.putKey w heap cfg keys key p)
      (IdentitySet.putKey w heap (assumingMemory cfg) keys key p) := by
  unfold IdentitySet.putKey
  track
  all_goals exact memoryNew _ _ _ _ _

set_option smartUnfolding false
set_option maxHeartbeats 3000000
private theorem branch {p : Prop} [Decidable p] {a b : p → Result α} {c d : ¬p → Result α}
    (h : ∀ hp, Tracks (a hp) (b hp)) (k : ∀ hp, Tracks (c hp) (d hp)) :
    Tracks (dite p a c) (dite p b d) := by
  split
  · exact h _
  · exact k _

private theorem heapForeign (name : String) (ret : JType) (args : List Val) :
    Tracks (heapCFunction w heap cfg name ret args) (heapCFunction w heap (assumingMemory cfg) name ret args) := by
  apply branch
  all_goals repeat' first | with_reducible apply branch | (intro h) | exact Or.inr rfl
  all_goals subst name
  all_goals rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try exact .inr rfl
  all_goals
    repeat' first
      | exact allocString _ _ _ _
      | exact copyString _ _ _ _ _
      | exact memoryNew _ _ _ _ _
      | exact memoryToString _ _ _ _ _
      | apply Tracks.bind
      | apply Tracks.ite
      | (intro x)
      | exact Or.inr rfl

private theorem foreign (bindings : List (Nat × Nat)) (name : String) (ret : JType) (args : List Val) :
    Tracks (cFunction w heap bindings cfg name ret args)
      (cFunction w heap bindings (assumingMemory cfg) name ret args) := by
  unfold cFunction
  split
  all_goals try exact .inr rfl
  exact (heapForeign w heap cfg name ret args).bind fun _ => .inr rfl

theorem foreignWithIdSet (bindings : List (Nat × Nat)) (name : String) (ret : JType) (args : List Val) :
    Tracks (cFunctionWithIdSet w heap bindings cfg name ret args)
      (cFunctionWithIdSet w heap bindings (assumingMemory cfg) name ret args) := by
  simp only [cFunctionWithIdSet, assumingMemory]
  split
  · exact .inr rfl
  split
  · exact .inr rfl
  split
  all_goals track_with (first
    | exact putKey _ _ _ _ _ _
    | exact insert _ _ _ _ _ _ _
    | exact foreign _ _ _ _ _ _ _
    | apply Tracks.forRange)

end J2L.Import.MemoryMode
