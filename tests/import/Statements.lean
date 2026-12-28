import Laws

/-!
What `Laws.lean` must prove about the functions `import_julia "numbers.jl"` defines.
These statements are the definition of done: change `Laws.lean`, never this file.
-/

-- Laws for every input
example : ∀ a b : Int8, clampadd a b ≤ 100 := cap
example : ∀ a b : Int64, (avg a b).toInt = (a.toInt + b.toInt) / 2 := avg_exact
example : ∀ a b : UInt8, (absdiff a b).toNat = max a.toNat b.toNat - min a.toNat b.toNat := absdiff_exact
example : ∀ x : Int64, signword x = if x < 0 then 1 else 0 := signword_eq
example : ∀ x : Int64, isneg x = true ↔ x < 0 := isneg_iff
example : ∀ a b : Int64, bothneg a b = (isneg a && isneg b) := bothneg_eq
example : ∀ a b : Int64, pairsum a b = a + b := pairsum_eq
example : ∀ a : Int64, sum4 a = 10 * a := sum4_eq
example : ∀ (c : Bool) (x : Int64), pick c x = if c then x else 3 * x := pick_eq
example : ∀ x : Int8, double.Int8 x = 2 * x := double8_eq
example : ∀ x : Int64, double.Int64 x = 2 * x := double64_eq

-- Laws that are false, refuted by an input
example : ¬∀ a b : Int8, (clampadd a b).toInt = min (a.toInt + b.toInt) 100 := cap_not_exact
example : ¬∀ lo hi : Int64, lo ≤ hi → lo ≤ midpoint lo hi ∧ midpoint lo hi ≤ hi := midpoint_overflows

-- Exceptions carry Julia's name
example : clampdiv Int64.minValue (-1) = .error .DivideError := clampdiv_throws
example : ∀ a b : Int64, ¬(a = Int64.minValue ∧ b = -1) →
    clampdiv a b = .ok (if b = 0 then 0 else a / b) := clampdiv_ok
example : ∀ a b : Int64, trydiv a b =
    if b = 0 ∨ (a = Int64.minValue ∧ b = -1) then -1 else a / b := trydiv_eq

-- Loops: `none` means the call never returns
example : sumto Int64.maxValue = none := sumto_forever
example : ∀ n : Int64, 0 ≤ n → ∃ r, sumrange n = some r ∧ 2 * r = n * (n + 1) := sumrange_sum
example : ∀ a : Int64, gcd2 a 0 = some a := gcd2_zero
example : collatz 27 = some 111 := collatz_27

-- The printed functions read like the Julia they came from
example : clampadd = fun a b => if 100 < a + b then 100 else a + b := rfl
example : midpoint = fun lo hi => (lo + hi) / 2 := rfl
example : avg = fun (a b : Int64) => (a &&& b) + ((a ^^^ b) >>> 1) := rfl
example : absdiff = fun a b => if b < a then a - b else b - a := rfl
