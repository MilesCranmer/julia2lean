import Other

/-! Laws about methods on the types of a program. -/

theorem zero_eq : zero {} = ⟨0, 0⟩ := rfl

theorem line_at_zero (l : Line) : Line_call l 0 = l.offset := by simp [Line_call]

theorem unwrap_eq (x : Int64) : unwrap.«Box{Int64}» ⟨x⟩ = x := rfl

theorem largest_ge (a b c : Int64) : b ≤ largest.Int64_Int64_Int64 a b c := by
  simp only [largest.Int64_Int64_Int64]; bv_decide

theorem single_eq (x : Int64) : single x = ⟨x⟩ := rfl

theorem swap_eq (a b c : Int64) : swap ⟨a, (b, c)⟩ = ((b, c), a) := rfl

theorem no_tax_on_food (i : Item) (h : i.category = ⟨"food"⟩) : taxed i = i.price := by simp [taxed, h]

/-- The Julia file never mentions this category. -/
theorem tax_on_books (i : Item) (h : i.category = ⟨"books"⟩) : taxed i = i.price + i.price * 20 / 100 := by simp [taxed, h]

theorem taxed_rename (i : Item) (name : String) : taxed (rename i name) = taxed i := rfl

theorem is_called_name (i : Item) : is_called i i.name = true := by simp [is_called]

theorem next_card_ok (c : Card) (h : 2 ≤ c.rank) (h' : c.rank < 14) : next_card c = .ok ⟨c.rank + 1⟩ := by
  have h₁ : 2 ≤ c.rank + 1 := by bv_decide
  have h₂ : c.rank + 1 ≤ 14 := by bv_decide
  simp [next_card, h₁, h₂]

theorem no_card_after_ace : next_card ⟨14⟩ = .error .ErrorException := by decide

theorem days_throws (m : Int64) (h : 12 < m) : days m = .error .AssertionError := by
  have h₁ : ¬m ≤ 12 := by bv_decide
  simp [days, h₁]

theorem caught_seven (x : Int64) : caught x = if x = 7 then 1 else 0 := by simp [caught]

theorem odd_only_throws : odd_only 4 = .error .ErrorException := by decide

theorem doubled_eq (n : Int64) : doubled ⟨n⟩ = ⟨2 * n⟩ := rfl

theorem tilt_by (x : Int64) : tilt_with x 2 = x + 2 ∧ tilt_with! x 2 = x + 100 * 2 := ⟨rfl, rfl⟩

theorem kinds : kind.«Sized{Int32(1)}» ⟨987654321⟩ = 1 ∧ kind.«Sized{1}» ⟨987654321⟩ = 2 ∧ kind.«Sized{-1}» ⟨4⟩ = 7 := by decide

/-- Both files use the Lean type `Item`. -/
theorem taxed_cheaper (a b : Item) (h : a.price < b.price) : taxed (cheaper a b) = taxed a := by simp [cheaper, h]

/-- Three files have a type `Card`, and each has its own. -/
theorem suit_of_card (c : Julia2.Card) : suit_of c = c.suit := rfl

theorem flip_card_twice (c : Julia.Card) : flip_card (flip_card c) = c := by simp [flip_card]

/-- Some value stands for a symbol that the session does not have, so `taxed.agrees` speaks about it. -/
theorem absent_symbol (w : J2L.World) (id : Nat) (h : w.symbols[id]? = none)
    (absent : w.symbols.noneBut (· == "books") none = true) :
    ∃ v, J2L.JuliaType.represents w #[] (⟨"books"⟩ : JuliaSymbol) v := ⟨.sym id, id, rfl, .inr ⟨h, absent⟩⟩

theorem nameless_empty : nameless "" = true ∧ nameless "é" = false := by decide +kernel
theorem bytes_left_eq (s : String) (n : Int64) : bytes_left s n = n - s.utf8ByteSize.toInt64 := rfl
theorem initial_bytes : initial "" = 0 ∧ initial "A" = 65 ∧ initial "é" = 195 := by decide +kernel

theorem codepoint_values :
    codepoint_ ⟨0x41000000⟩ = .ok 65 ∧ codepoint_ ⟨0xc3a90000⟩ = .ok 233 ∧
    codepoint_ ⟨0x80000000⟩ = .error (.other "Base.InvalidCharError") := by decide +kernel
