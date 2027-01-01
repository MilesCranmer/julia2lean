import Points

theorem getx_mk (x : Float) : getx { t := {}, x } = x := rfl
theorem getx_false : ¬∀ p : «Point{2, Float64}», getx p ≤ 100.0 := by refute

theorem shift_getx (p : «Point{2, Float64}») (d : Float) : getx (shift p d) = getx p + d := rfl
theorem shift_false : ¬∀ (p : «Point{2, Float64}») (d : Float), shift (shift p d) (-d) = p := by refute

theorem make_x (x : Int64) : (make x).x = x := rfl
theorem make_false : ¬∀ x : Int64, make x = make (x + 1) := by refute

theorem double_make (x : Int64) : double (make x) = make (2 * x) := rfl
theorem double_false : ¬∀ p : «Point{:a, Int64}», p.x ≤ (double p).x := by refute

theorem flag_raise (x : Bool) : flag (raise x) = !x := by cases x <;> rfl
theorem flag_false : ¬∀ p : «Point{true, Bool}», flag p = p.x := by refute
theorem raise_false : ¬∀ p : «Point{true, Bool}», raise (flag p) = p := by refute

theorem nested_nest (x : Float) : nested (nest x) = x := rfl
theorem nested_false : ¬∀ p : «Point{(1, 2), Point{2, Float64}}», nest (nested p + 1.0) = p := by refute
theorem nest_false : ¬∀ x : Float, nest x = nest (-x) := by refute
