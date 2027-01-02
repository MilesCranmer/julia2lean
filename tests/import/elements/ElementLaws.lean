import Functions

theorem pair_single (i : Int64) (s : String) : first_pair #[(i, s)] = i := rfl
theorem tuple_push (v : Array (Int64 × String)) (x : Int64 × String) : add_tuple! v x = v.push x := rfl
theorem string_push (v : Array String) (s : String) : add_string! v s = v.push s := rfl
theorem pair_false : ¬∀ v, first_pair v = 0 := by refute

theorem labels_single (s : String) : label_all #[s] = some #[(1, s)] := by cbv
theorem labels_false : ¬∀ v, label_all v = some #[] := by refute

theorem slot_single (i : Int64) (s : String) : first_slot ⟨#[(i, s)]⟩ = i := rfl
theorem slot_false : ¬∀ v, first_slot v = 0 := by refute

theorem row_single (x : Int64) (y : Bool) : first_row #[⟨x, y⟩] = x := rfl
theorem row_push (x : Int64) (y : Bool) : add_row! #[] ⟨x, y⟩ = #[⟨x, y⟩] := by cases y <;> rfl
theorem row_false : ¬∀ v, first_row v = 0 := by refute

theorem entry_single (i : Int64) (s : String) : first_key #[⟨i, s⟩] = i := rfl
theorem entry_push (v : Array «Pair{Int64, String}») (x : «Pair{Int64, String}») : add_entry! v x = v.push x := rfl
theorem entry_false : ¬∀ v, first_key v = 0 := by refute

theorem signal_single (s : Signal) : first_signal #[s] = s := rfl
theorem signal_push (v : Array Signal) (s : Signal) : add_signal! v s = v.push s := by cases s <;> rfl
theorem signal_false : ¬∀ v, first_signal v = .stop := by refute

theorem char_single (c : Julia.Char) : first_char #[c] = c := rfl
theorem char_push (v : Array Julia.Char) (c : Julia.Char) : add_char! v c = v.push c := rfl
theorem char_false : ¬∀ v, first_char v = ⟨0⟩ := by refute

theorem label_single (i : Int64) (s : Signal) : label_signal #[⟨(⟨⟩, ⟨i, s⟩)⟩] = s := rfl
theorem label_push (v : Array Label) (i : Int64) (s : Signal) :
    add_label! v ⟨(⟨⟩, ⟨i, s⟩)⟩ = v.push ⟨(⟨⟩, ⟨i, s⟩)⟩ := by cases s <;> rfl
theorem label_false : ¬∀ v, label_signal v = .stop := by refute
