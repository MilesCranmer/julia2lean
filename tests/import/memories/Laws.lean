import Functions

#print axioms dict_length.agrees
#print axioms dict_has.agrees
#print axioms dict_empty.agrees
#print axioms dict_get.agrees
#print axioms dict_at.agrees
#print axioms dict_total.agrees
#print axioms word_count.agrees
#print axioms word_at.agrees
#print axioms word_pairs.agrees
#print axioms set_length.agrees
#print axioms memory_length.agrees
#print axioms memory_id.agrees
#print axioms nested_length.agrees
#print axioms nested_id.agrees
#print axioms first_word.agrees
#print axioms first_symbol.agrees
#print axioms «write_first!».agrees
#print axioms nothings.agrees
#print axioms marks.agrees

example (d : «Dict{Int64, Int64}») : dict_length d = d.count := rfl
example (d : «Dict{String, Int64}») : word_count d = d.count := rfl
example (s : «Set{Int64}») : set_length s = s.dict.count := rfl
example (x : Counts) : nested_length x = x.values.count := rfl
example (x : Numbers) : memory_length x = x.values.data.size.toInt64 := rfl
example : first_word ⟨#[none]⟩ = .error .UndefRefError := by decide
example : first_word ⟨#[some "hi"]⟩ = .ok "hi" := by decide
example : first_symbol ⟨#[none]⟩ = .error .UndefRefError := by decide
example : first_symbol ⟨#[some ⟨"hi"⟩]⟩ = .ok ⟨"hi"⟩ := by decide
example : «write_first!» ⟨#[1, 2]⟩ 9 = .ok ⟨#[9, 2]⟩ := by decide
example : nothings 5 = .ok 5 := by decide
example : ¬∀ n, nothings n = .ok n := by refute
example : marks 3 3 = .ok true := by decide
example : ¬∀ n i, marks n i = .ok true := by refute
example : ¬∀ (x : Numbers), memory_length x = 0 := by refute
