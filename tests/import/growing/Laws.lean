import Functions

#print even_numbers
#print move_all!
#print with_squares
#print deposit!
#print join!
#print take_out!

theorem join_law (a b : Array Int64) : join! a b = a ++ b := by
  unfold join!
  split
  · next h => rw [Array.eq_empty_of_size_eq_zero h, Array.append_empty]
  · rw [Array.extract_size]

theorem join_false : ¬∀ a b, join! a b = b ++ a := by refute

theorem deposit_law (a : Account) (amount : Int64) :
    (deposit! a amount).2 = { a with history := a.history.push amount } := rfl

theorem deposit_false : ¬∀ a amount, (deposit! a amount).2 = a := by refute

#print axioms join_law
#print axioms deposit_law
#print axioms even_numbers.agrees
#print axioms move_all!.agrees
#print axioms with_squares.agrees
#print axioms deposit!.agrees
#print axioms join!.agrees
#print axioms take_out!.agrees
