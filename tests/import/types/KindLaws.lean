import Kinds

theorem area_comm (w h : Int64) : area ⟨w, h⟩ = area ⟨h, w⟩ := by simp [area, Int64.mul_comm]
theorem area_false : ¬∀ r : Rect, 0 ≤ area r := by refute
theorem grow_one (r : Rect) : grow r 1 = r := by simp [grow]
theorem grow_false : ¬∀ r : Rect, (grow r 12345).w = 987654321 → (grow r 12345).h = 1 := by refute

theorem border_self (r : Rect) : border ⟨r, r⟩ = 0 := by simp [border]
theorem border_false : ¬∀ f : Frame, border f = 0 := by refute

theorem width_zero (x : Int64) : width.«Box{Int64}» ⟨x, x⟩ = 0 := by simp [width.«Box{Int64}»]
theorem width_false : ¬∀ b : «Box{Int64}», b.lo ≤ b.hi → 0 ≤ width.«Box{Int64}» b := by refute
theorem width_float_false : ¬∀ b : «Box{Float64}», b.lo + width.«Box{Float64}» b = b.hi := by refute

theorem conjugate_twice (z : «Complex{Int64}») : conjugate (conjugate z) = z := by simp [conjugate]
theorem conjugate_false : ¬∀ z : «Complex{Int64}», conjugate z = z := by refute

theorem negate_num (q : «Rational{Int64}») (h : q.num ≠ Int64.minValue) : (negate q).map (·.num) = .ok (-q.num) := by
  simp [negate, h, Except.map]
theorem negate_false : ¬∀ q : «Rational{Int64}», negate q = .ok q := by refute
-- The theorems cover every value of the type, and `Rational` refuses this one.
theorem negate_zero_false : ¬∀ q : «Rational{Int64}», q.den = 0 → negate q ≠ .ok ⟨0, 0⟩ := by refute

theorem span_mk (a b : Int64) : span ⟨a, b⟩ = b - a := rfl
theorem span_false : ¬∀ r : «UnitRange{Int64}», 0 ≤ span r := by refute

theorem turned_mk (a : Int64) (b : Float) : turned ⟨a, b⟩ = ⟨b, a⟩ := rfl
theorem turned_false : ¬∀ p : «Pair{Int64, Float64}», (turned p).first = 0.0 := by refute

theorem named_x (a : Int64) : (named a).x = a := rfl
theorem named_false : ¬∀ a : Int64, (named a).y = true := by refute
theorem chosen_named (a : Int64) (h : 0 < a) : chosen (named a) = a := by simp [chosen, named, h]
theorem chosen_false : ¬∀ p : «@NamedTuple{x::Int64, y::Bool}», chosen p = p.x := by refute

theorem swap_mk (a : Int64) (b : Float) : swap (a, b) = (b, a) := rfl
theorem swap_false : ¬∀ t : Int64 × Float, (swap t).2 = 0 := by refute

theorem isletter_a : isletter_ ⟨0x61000000⟩ = true := by decide
theorem isletter_false : ¬∀ c : Julia.Char, isletter_ c = false := by refute

theorem nothing_at_eq (x : Int64) : nothing_at x = () := rfl
theorem nothing_at_false : ¬∀ x : Int64, nothing_at x = () → x = 0 := by refute

theorem turn_three (c : Color) : turn (turn (turn c)) = c := by cases c <;> rfl
theorem turn_false : ¬∀ c : Color, turn (turn c) = c := by refute

theorem orzero_some (x : Int64) : orzero (.some x) = x := rfl
theorem orzero_false : ¬∀ x : Maybe Int64, orzero x = 0 → x = .nothing := by refute
theorem half_odd (x : Int64) (h : x % 2 ≠ 0) : half x = .nothing := by simp [half, h]
theorem half_false : ¬∀ x : Int64, half x = .nothing := by refute

theorem total_square (s : Int64) : total (.Square ⟨s⟩) = s * s + 1 := rfl
theorem total_false : ¬∀ a : Shape, 0 < total a := by refute
theorem total_solver_false : ¬∀ s : Square, total (.Square s) ≠ 15241578750190522 := by refute

theorem twice_eq (x : Int64) : twice.Int64 x = x + x := rfl
theorem twice_false : ¬∀ x : Float, twice.Float64 x = x := by refute

theorem clampto_default (x : Int64) : clampto x = clampto_with x 0 10 := rfl
theorem clampto_false : ¬∀ x lo hi : Int64, lo ≤ clampto_with x lo hi ∧ clampto_with x lo hi ≤ hi := by refute

theorem count_mk (n : Int64) : count ⟨n⟩ = n := rfl
theorem count_false : ¬∀ c : Counter, 0 ≤ count c := by refute
theorem bump_mk (n : Int64) : «bump!» ⟨n⟩ = ⟨n + 1⟩ := rfl
theorem bump_false : ¬∀ c : Counter, c.n < («bump!» c).n := by refute
theorem reset_eq (c : Counter) (n : Int64) : «reset!» c n = ⟨n⟩ := rfl
theorem reset_false : ¬∀ (c : Counter) (n : Int64), «reset!» c n = c := by refute
theorem take_eq (c : Counter) : «take!» c = (c.n, ⟨0⟩) := rfl
theorem take_false : ¬∀ c : Counter, («take!» c).2 = c := by refute

theorem line_zero (l : Line) : Line_call l 0 = l.b := by simp [Line_call]
theorem line_false : ¬∀ (l : Line) (x : Int64), Line_call l x = l.b := by refute
theorem origin_eq (T : «Type{Rect}») (w : Int64) : origin T w = ⟨w, 0⟩ := rfl
theorem origin_false : ¬∀ (T : «Type{Rect}») (w : Int64), (origin T w).w = 0 := by refute
theorem last_of_two (x y : Int64) : last_of.Int64_Int64 x y = y := rfl
theorem last_of_false : ¬∀ x y : Int64, last_of.Int64_Int64 x y = x := by refute
theorem inner_mk (x y : Int64) (b : Bool) : inner ⟨x, (b, y)⟩ = (b, y) := rfl
theorem inner_false : ¬∀ t : «Tuple{Int64, Tuple{Bool, Int64}}», (inner t).1 = true := by refute
