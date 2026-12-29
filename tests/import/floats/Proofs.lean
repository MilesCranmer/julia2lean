import Init.Data.Float

open Float.Model in
private theorem unpacked_add_comm (spec : Format) (x y : UnpackedFloat) :
    UnpackedFloat.add spec x y = UnpackedFloat.add spec y x := by
  cases x <;> cases y <;> try rfl
  case infinity.infinity a b => cases a <;> cases b <;> rfl
  case zero.zero a b => cases a <;> cases b <;> rfl
  case finite.finite => simp only [UnpackedFloat.add, Int.min_comm, Int.add_comm]

theorem float_add_comm (x y : Float) : x + y = y + x :=
  congrArg (fun z => Float.ofModel (Float.Model.pack z))
    (unpacked_add_comm .binary64 x.toModel.unpack y.toModel.unpack)

theorem float_relu_nonnegative (x : Float) :
    ¬ (if x < 0.0 then 0.0 else x) < 0.0 := by
  split
  · decide
  · assumption

theorem float_relu_nan (x : Float) (h : x.isNaN) :
    (if x < 0.0 then 0.0 else x) = x := by
  apply ite_eq_right
  change x.toModel.unpack.isNaN = true at h
  change ¬ decide (x.toModel.unpack.lt (0.0 : Float).toModel.unpack = true) = true
  generalize x.toModel.unpack = u at h ⊢
  cases u <;> simp [Float.Model.UnpackedFloat.isNaN] at h
  decide

#print axioms float_add_comm
#print axioms float_relu_nonnegative
#print axioms float_relu_nan
