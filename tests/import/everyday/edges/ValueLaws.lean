import Values

example (x : Int64) : parity x = if x % 2 = 0 then "even" else "odd" := rfl
example (x : Int64) : direction x = if 0 < x then ⟨"up"⟩ else ⟨"down"⟩ := rfl
example (a b : Int64) : sum_and_difference a b = (a + b, a - b) := rfl
example : labelled 7 = ("big $ é", 7, ()) := by decide
example (x : Int64) : forget x = () := rfl
example : checked_pair 0 = .error .ArgumentError := by decide

example (x : Int64) (h : ones_in x = 0) : x = 0 := by unfold ones_in at h; bv_decide
example (x : UInt32) (h : x ≥ 2147483648) : leading x = 0 := by unfold leading; bv_decide
example (x : Int16) (h : x % 2 = 1) : trailing x = 0 := by unfold trailing; bv_decide
example (x : UInt64) : swapped (swapped x) = x := by unfold swapped; bv_decide
example : power_of_two 64 = true := by decide
example (a b : Int64) : percent a b = (100 * a).toFloat / b.toFloat := rfl
example (x : Int64) : from_zeros x = x := by simp [from_zeros]

example (x : Int64) : picks_type x = if x = 987654321 then 1 else 0 := rfl
example (x : Float) : picks_between x = if x == 987654321.0 then 1 else 0 := rfl
example (x : Int64) : picks_together x = if x = 987654321 then 1 else 0 := rfl
example (x : Int64) : picks_same x = 1 := rfl
example (x : Int64) : runs_newer x = 2 := rfl

/-! The agreement theorems name the Julia value. -/

open J2L in
example (w : World) (s : String) (v : Val) : JuliaType.represents w #[] s v = (v = stringVal s) := rfl
example : union_below 987654321 = true ∧ invokes 987654321 = 1 ∧ names_type 987654321 = true ∧ same_object 987654321 = true := by decide
example (x : Int64) : redefined x = x + 2 := rfl
example : ring 5 = .ok 10 ∧ ring 0 = .ok 40 ∧ ring (-1) = .ok 30 := by decide
#check @parity.agrees
#check @sum_and_difference.agrees
#check @forget.agrees
example (x : Int64) (h : 0 < x) : or_nothing x = .some x := by simp [or_nothing, h]
example : or_nothing (-3) = .nothing := by decide
#print axioms or_nothing.agrees
example (x : Int64) : (right_nested x).2 = (x, x) := rfl
#print axioms right_nested.agrees
#print axioms parity.agrees
#print axioms labelled.agrees
#print axioms half_and_sign.agrees
#print axioms swapped.agrees
