import Functions
import Proofs

example (x : Float) : square x = x * x + 1.0 := rfl
example (x : Float32) : square32 x = x * x + 1.0 := rfl
example (x : Float) : safe_sqrt x = if 0.0 ≤ x then x.sqrt else Float.nan := rfl
example (x : Float) : clip x = if 1.0 < x then 1.0 else if x < -1.0 then -1.0 else x := rfl
example (x y : Float) : average x y = (x + y) / 2.0 := rfl
example (x : Float) : blend x = 0.1 * x + 0.9 := rfl
example (x : Float) : small_or_large x = if x < 2.5e-7 then 1e300 else -0.75 := rfl
example (x : Float32) : scaled x = 0.3 * x := rfl
example (n : Int64) : from_int n = n.toFloat := rfl
example (x : Float) : round_down x = J2L.round64 .floor x := rfl
example (x : Float) : magnitude x = x.abs := rfl
example (x : Float) : not_number x = x.isNaN := rfl
example (x : Float) : finite_number x = x.isFinite := rfl
example (x : Float32) : negated x = -x := rfl
example (n : Int64) : to_single n = n.toFloat32 := rfl
example (x : Float32) : single_root x =
    if x < 0.0 then .error .DomainError else .ok x.sqrt := rfl
example : to_int 3.0 = .ok 3 := by decide
example : to_int 0.5 = .error .InexactError := by decide
example : smallest (-0.0) 0.0 = -0.0 := by decide
example : largest (-0.0) 0.0 = 0.0 := by decide
example : unit_sign (-0.0) = -0.0 := by decide
example : guarded_sign Float.nan = false := by decide
example : guarded_sign (-0.0) = true := by decide
example : guarded_sign 0.0 = false := by decide
example : guarded_copy (-0.0) = -1.0 := by decide
example : guarded_copy Float.nan = 0.0 := by decide
example : guarded_bits Float.nan = 0 := by decide
example : guarded_bits (-0.0) = 0x8000000000000000 := by decide
example : guarded_difference Float.inf = false := by decide
example : harmonic 2 = some 1.5 := by
  unfold harmonic
  exact whileLoop_eq 2 rfl

theorem relu_nonnegative (x : Float) : ¬ relu x < 0.0 := float_relu_nonnegative x

theorem relu_nan (x : Float) (h : x.isNaN) : relu x = x := float_relu_nan x h

-- Lean's propositional equality identifies every NaN, but distinguishes the two zeros.
theorem plus_commutes (x y : Float) : plus x y = plus y x := float_add_comm x y

theorem plus_not_associative : ¬∀ x y z : Float, plus (plus x y) z = plus x (plus y z) := by refute
theorem self_subtraction : ¬∀ x : Float, minus_self x == 0.0 := by refute
theorem square_bound : ¬∀ x : Float, square x ≥ 1.0 := by refute
theorem cancellation : ¬∀ x y : Float, cancel x y == x := by refute
theorem square32_bound : ¬∀ x : Float32, square32 x ≥ 1.0 := by refute

#print square
#print square32
#print relu
#print safe_sqrt
#print clip
#print average
#print blend
#print small_or_large
#print scaled
#print from_int
#print round_down
#print harmonic
#print harmonic.step
#print plus
#print minus_self
#print cancel
#print magnitude
#print smallest
#print largest
#print not_number
#print finite_number
#print unit_sign
#print to_int
#print negated
#print to_single
#print single_root
#print guarded_sign
#print guarded_copy
#print guarded_bits
#print guarded_difference
#check square.agrees
#check square.agreesWithNaNs
