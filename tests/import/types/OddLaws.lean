import Odd

theorem plain_eq (x : Int64) : plain x = x + 1 := rfl
theorem count_of_int (x : Int64) (b : Bool) : count_of ⟨.inr x, b⟩ = x := rfl
theorem count_of_false : ¬∀ r : Reading, count_of r = 0 := by refute
theorem clash_one (x : Int64) : clash.A_B ⟨x⟩ = x + 1 := rfl
theorem clash_two (x y : Int64) : clash.«A, B» ⟨x⟩ ⟨y⟩ = x + y := rfl
theorem clash_int (x y : Int64) : clash.Int64_Int64 x y = x - y := rfl
theorem add_one_eq (x d : Int64) : add_one_with.Int64_Int64 x d = x + d := rfl
theorem unnamed_eq (x x1 : Int64) : unnamed_with x x1 = x1 := rfl
theorem both_made_eq (m : Made) : both_made m = m.mk__ - m.mk_ := rfl
theorem dotted_one (x : Int64) : dotted (.Left_Right__C ⟨x⟩) = dotted (.Left__Right__C ⟨x⟩) := rfl
theorem quotes_eq (x : Int64) : quotes ⟨x⟩ = x := rfl
theorem dollar_eq (x : Int64) : dollar ⟨x⟩ = x + 1 := rfl
theorem opening_eq (x : Int64) : opening ⟨x⟩ = x + 2 := rfl
theorem noted_eq (n : «Noted{Int32(1), :number1_}») : noted n = n.x := rfl
theorem odd_names (x : Int64) : «m>>1» x = x + 1 ∧ «m\n2» x = x + 2 := ⟨rfl, rfl⟩
theorem lists_false : ¬∀ a b, lists a b = 0 := by refute
theorem sized_eq (x by_ : Int64) : Inner.sized_with x by_ = x + by_ := rfl
theorem sized!_eq (x by_ : Int64) : Inner.sized_with! x by_ = x + 100 * by_ := rfl
theorem third_eq (x : Int64) : third.Int64 x = (x, ⟨"third"⟩) := rfl
theorem second_eq (x : Bool) : second.Bool x = (x, ⟨"second"⟩) := rfl
#check @lists
