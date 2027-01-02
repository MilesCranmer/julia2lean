import Functions

theorem first_word (s : String) : headword #[s] = s := rfl

theorem first_sample (x : Float) : firstsample #[x] = x := rfl

theorem first_label (e : Entry) : label #[e] 1 = .ok e.name := rfl

theorem hits_outside (v : Array Entry) : hits v 0 = .error .BoundsError := by simp [hits]

theorem two_bytes : wordbytes #["é"] 1 = .ok 2 := rfl

theorem count_empty : wordcount #[] = some 0 := rfl

theorem scaled_reading (r : Reading) : measured #[r] 1 = .ok (scaled r) := rfl

theorem weight_pair (x y : Float) : weighted #[x] #[y] 1 = .ok (x * y) := rfl

theorem wordcount_false : ¬∀ v, wordcount v = some 0 := by refute

theorem no_negative_length : oom_catch_sym 987654321 (-1) = .ok (-1) := rfl

theorem above_limit : oom_catch_sym 987654321 274877906945 = .error .undefined := rfl
