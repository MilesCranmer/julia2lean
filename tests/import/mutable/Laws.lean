import Functions
open J2L

open Lean Elab Term in
/-- The Julia session of the imported functions. -/
elab "session" : term => do
  let some w := (← getConstInfo `bump!.agrees).type.find? fun e => e.isConst && e.constName!.getString! == "world"
    | throwError "no session"
  return w

/-! What the functions return: the value, and then the new contents of what they change. -/

example : Counter → Counter := bump!
example : Counter → Counter := reset!
example : Counter → Int64 := value
example : Counter → Int64 × Counter := take!
example : Account → Int64 → Except JuliaError (Int64 × Account) := withdraw!
example : Account → Account → Int64 → Account × Account := transfer!
example : Game → Game := win!
example : Both → Counter → Int64 × Both × Counter := share!
example : Maybe Counter → Int64 × Maybe Counter := count!

theorem bump_adds (c : Counter) : (bump! c).n = c.n + 1 := rfl

theorem take_empties (c : Counter) : take! c = (c.n, { n := 0 }) := rfl

theorem maybe_agrees_with_itself (c : Counter) (go : Bool) : (maybe! c go).1 = (maybe! c go).2.n := by
  cases go <;> rfl

theorem transfer_keeps_sum (a b : Account) (x : Int64) :
    (transfer! a b x).1.balance + (transfer! a b x).2.balance = a.balance + b.balance := by
  change a.balance - x + (b.balance + x) = _
  rw [Int64.sub_eq_add_neg, Int64.add_assoc, Int64.add_comm b.balance, ← Int64.add_assoc (-x), Int64.add_left_neg, Int64.zero_add]

theorem withdraw_never_negative (a a' : Account) (x left : Int64) (hx : 0 ≤ x) (h : withdraw! a x = .ok (left, a')) :
    0 ≤ left ∧ a'.balance = left := by
  unfold withdraw! at h
  split at h
  · cases h
  · rename_i enough
    cases h
    refine ⟨?_, rfl⟩
    have h₁ : x.toInt ≤ a.balance.toInt := Int64.le_iff_toInt_le.mp (Int64.not_lt.mp enough)
    have h₀ : 0 ≤ x.toInt := Int64.le_iff_toInt_le.mp hx
    have := a.balance.toInt_lt
    rw [Int64.le_iff_toInt_le, Int64.toInt_sub, Int.bmod_eq_of_le] <;> simp <;> omega

theorem table_of_nothing (b : «Box{Int64}») (n : Int64) (h : n < 1) : table! b n = some (b.x, b) := by
  unfold table!; rw [if_neg (Int64.not_le.mpr h)]

theorem swap_twice (x : Both) : swap! (swap! x) = x := rfl

theorem win_keeps_level (g : Game) : (win! g).level = g.level := rfl

/-- `value` changes nothing: if Julia has enough memory for the call, the object is still `c` after it. -/
theorem value_changes_nothing (c : Counter) (v : Val) (memory : Heap) (h : JuliaType.placed session c (sessionHeap session) v memory)
    (enoughMemory : ¬RunsOutOfMemoryIn session (Config.forWorld session) memory value.julia [v]) :
    ∃ enough, ∀ fuel, enough ≤ fuel →
      JuliaType.represents session (run fuel (startIn session (Config.forWorld session) memory value.julia [v])).heap c v := by
  obtain ⟨enough, ends⟩ := value.agrees c v memory h none enoughMemory
  refine ⟨enough, fun fuel hf => ?_⟩
  obtain ⟨_, _, h⟩ := EndsIn.returned (ends fuel hf)
  exact h.2

/-! For every argument there is a memory that the theorems are about, and it holds the argument. -/

theorem counter_placed (c : Counter) : ∃ v memory, JuliaType.placed session c (sessionHeap session) v memory ∧
    JuliaType.represents session memory c v ∧ memory.size = (sessionHeap session).size + 1 :=
  ⟨_, _, ⟨[_], _, ⟨_, ⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩, ⟨_, [_], rfl, Array.getElem?_push_size, rfl, trivial⟩, Array.size_push _⟩

/-- Two arguments are two objects, and what one holds stays when the other one comes behind it. -/
theorem accounts_placed (a b : Account) : ∃ v w between memory, JuliaType.placed session a (sessionHeap session) v between ∧
    JuliaType.placed session b between w memory ∧
    JuliaType.represents session memory a v ∧ JuliaType.represents session memory b w ∧ v ≠ w := by
  refine ⟨_, _, _, _, ⟨[_, _], _, ⟨_, ⟨rfl, rfl⟩, _, ⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩, ⟨[_, _], _, ⟨_, ⟨rfl, rfl⟩, _, ⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩,
    ⟨_, [_, _], rfl, ?_, rfl, rfl, trivial⟩, ⟨_, [_, _], rfl, Array.getElem?_push_size, rfl, rfl, trivial⟩, ?_⟩
  · rw [Array.getElem?_push_lt (by simp)]; simp
  · simp
