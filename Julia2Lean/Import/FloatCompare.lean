import Julia2Lean.Import.FloatOps

namespace J2L.Import

open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat

private theorem compare_swap (x y : UnpackedFloat) :
    y.compare x = (x.compare y).map Ordering.swap := by
  rcases x with (⟨_ | _⟩ | _ | _ | ⟨_ | _, _, _, _⟩) <;>
    rcases y with (⟨_ | _⟩ | _ | _ | ⟨_ | _, _, _, _⟩) <;> first | rfl |
      simp [UnpackedFloat.compare, Ordering.swap_then, Int.compare_swap, Nat.compare_swap]

private theorem lt_false_of_le (x y : UnpackedFloat) (h : decide (x.le y = true) = true) :
    (decide (y.lt x = true) = true) = False := by
  rw [UnpackedFloat.lt, compare_swap]
  rcases hc : x.compare y with (_ | ⟨_ | _ | _⟩) <;> simp_all [UnpackedFloat.le]

theorem float_lt_false_of_le (x y : Float) (h : x ≤ y) : (y < x) = False :=
  lt_false_of_le x.toModel.unpack y.toModel.unpack h

theorem float_lt_false_of_le32 (x y : Float32) (h : x ≤ y) : (y < x) = False :=
  lt_false_of_le x.toModel.unpack y.toModel.unpack h

private theorem lt_or_eq (x y : UnpackedFloat) :
    (¬ decide (x.lt y = true) = true → x.beq y = true) = (decide (x.le y = true) = true) := by
  unfold UnpackedFloat.lt UnpackedFloat.le UnpackedFloat.beq
  rcases x.compare y with (_ | ⟨_ | _ | _⟩) <;> decide

theorem float_lt_or_eq (x y : Float) : (¬ x < y → (x == y) = true) = (x ≤ y) :=
  lt_or_eq x.toModel.unpack y.toModel.unpack

theorem float_lt_or_eq32 (x y : Float32) : (¬ x < y → (x == y) = true) = (x ≤ y) :=
  lt_or_eq x.toModel.unpack y.toModel.unpack

private theorem ne_self (x : UnpackedFloat) : (!(x.beq x)) = x.isNaN := by
  rcases x with (⟨_ | _⟩ | _ | _ | ⟨_ | _, _, _, _⟩) <;> first | rfl |
    simp [UnpackedFloat.beq, UnpackedFloat.compare, isNaN]

theorem float_ne_self (x : Float) : (!(x == x)) = x.isNaN :=
  ne_self x.toModel.unpack

theorem float_ne_self32 (x : Float32) : (!(x == x)) = x.isNaN :=
  ne_self x.toModel.unpack

private theorem sub_self (f : Format) (x : UnpackedFloat) :
    sub f x x = if x.isFinite then .zero .positive else .notANumber := by
  cases x with
  | notANumber => rfl
  | infinity s | zero s => cases s <;> rfl
  | finite => simp [sub, decreaseExponent, normalize, isFinite]

theorem float_finite (x : Float) : (!((x - x).isNaN)) = x.isFinite := by
  change (!(Float.Model.pack (sub Format.binary64 x.toModel.unpack x.toModel.unpack)).isNaN) =
    x.toModel.unpack.isFinite
  rw [sub_self]
  cases x.toModel.unpack.isFinite <;> rfl

theorem float_finite32 (x : Float32) : (!((x - x).isNaN)) = x.isFinite := by
  change (!(Float32.Model.pack (sub Format.binary32 x.toModel.unpack x.toModel.unpack)).isNaN) =
    x.toModel.unpack.isFinite
  rw [sub_self]
  cases x.toModel.unpack.isFinite <;> rfl

end J2L.Import
