import Julia2Lean.Import.PlaceLocalAlloc

namespace J2L.Import.MemoryMode

set_option smartUnfolding false
set_option maxHeartbeats 3000000

-- Only the ordinary dispatch can allocate. The address check can return a gap
-- or complete an intrinsic without ever calling that continuation.
theorem builtin_tracks (w : World) (heap : Heap) (cfg : Config) (op : Builtin) (args : List Val)
    (fuse : Option Bool) (bindings : List (Nat × Nat)) :
    Tracks (builtin w heap cfg op args fuse bindings)
      (builtin w heap (assumingMemory cfg) op args fuse bindings) := by
  unfold builtin
  apply Tracks.ite
  · exact .inr rfl
  extract_lets finish f g
  clear_value finish
  have hi : intrinsic w heap (assumingMemory cfg) op args fuse = intrinsic w heap cfg op args fuse := rfl
  have ordinary : Tracks (f ()) (g ()) := by
    unfold f g
    clear f g
    rw [hi]
    clear hi
    delta builtin.match_8 builtin._sparseCasesOn_8
    cases op <;> dsimp only
    case memorynew =>
      rcases args with _ | ⟨t, _ | ⟨n, _ | _⟩⟩
      · exact .inr rfl
      · exact .inr rfl
      · exact (memoryNew w heap cfg t n).bind fun _ => .inr rfl
      · exact .inr rfl
    case _expr =>
      cases args with
      | nil => exact .inr rfl
      | cons head args => exact (newExpr w heap cfg head args).bind fun _ => .inr rfl
    all_goals exact .inr rfl
  clear_value f g
  rw [hi]
  split <;> first | exact ordinary | apply Tracks.ite <;> first | exact ordinary | exact .inr rfl

end J2L.Import.MemoryMode
