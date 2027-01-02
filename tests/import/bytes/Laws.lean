import Functions

#print axioms word_at.agrees
#print axioms tag_of.agrees
#print axioms last_half.agrees
#print axioms second_word.agrees
#print axioms signed_byte.agrees
#print axioms hash_text.agrees
#print axioms same_hash.agrees
#print axioms has_key.agrees
#print axioms get_key.agrees
#print axioms at_key.agrees
#print axioms in_set.agrees
#print axioms string_of.agrees
#print axioms units.agrees

/-! ## Numbers of several bytes -/

theorem word_at_inside (s : String) (i : Int64) (h : 1 ≤ i) (h' : i ≤ s.utf8ByteSize.toInt64 - 7) :
    word_at s i = .ok (s.word64 i) := by simp [word_at, h, h']
example : word_at "abcdefgh" 1 = .ok 0x6867666564636261 := by decide
theorem word_at_false : ¬∀ s i, word_at s i = .ok 0 := by refute

theorem tag_of_short (s : String) (h : s.utf8ByteSize.toInt64 < 4) : tag_of s = 0 := by simp [tag_of, h]
example : tag_of "abcd" = 0x64636261 := by decide
theorem tag_of_false : ¬∀ s, tag_of s = 1 := by refute

/-- The last two bytes, with the last one on top. -/
theorem last_half_bytes (v : Array UInt8) (h : 2 ≤ v.size) (h' : v.size < 2 ^ 62) :
    (last_half v).toNat = v[v.size - 2].toNat + 256 * v[v.size - 1].toNat := by
  have hn : ¬v.size.toInt64 < 2 := by
    rw [show (2 : Int64) = Nat.toInt64 2 from rfl, Nat.toInt64_lt (by omega) (by omega)]; omega
  have hi : v.size.toInt64 - 1 = (v.size - 2 + 1).toInt64 := by
    rw [show (1 : Int64) = Nat.toInt64 1 from rfl, ← Nat.toInt64_sub (by omega)]; congr 1; omega
  have hj : (v.size - 2 + 1).toInt64 + 1 = (v.size - 1 + 1).toInt64 := by
    rw [Nat.toInt64_add_one]; congr 1; omega
  have lo : 1 ≤ (v.size - 2 + 1).toInt64 := by
    rw [show (1 : Int64) = Nat.toInt64 1 from rfl, Nat.toInt64_le (by omega) (by omega)]; omega
  have hi' : (v.size - 2 + 1).toInt64.toInt < 2 ^ 62 := by rw [Nat.toInt_toInt64 (by omega)]; omega
  rw [last_half, ite_eq_right hn, hi, v.toNat_word16 lo hi', hj, v.getAt_toInt64 (by omega) (by omega), v.getAt_toInt64 (by omega) (by omega)]
theorem last_half_false : ¬∀ v, last_half v = 0 := by refute

theorem second_word_short (v : Array UInt8) (i : Int64) (h : v.size.toInt64 < 16) : second_word v i = .ok 0 := by
  simp [second_word, h]
theorem second_word_false : ¬∀ v i, second_word v i = .ok 1 := by refute

theorem signed_byte_inside (v : Array UInt8) (i : Int64) (h : 1 ≤ i ∧ i ≤ v.size.toInt64) :
    signed_byte v i = .ok (v.getAt i).toInt8 := by simp [signed_byte, h]
example : signed_byte #[255] 1 = .ok (-1) := by decide
theorem signed_byte_false : ¬∀ v i, signed_byte v i = .ok 0 := by refute

/-! ## Strings as keys -/

/-- Equal strings have equal hashes. -/
theorem same_hash_self (s : String) : same_hash s s = (hash_text s).map fun _ => true := by
  have h : same_hash.hash s = hash_text s := rfl
  rw [same_hash, h]
  cases hash_text s <;> simp
theorem same_hash_false : ¬∀ s t, same_hash s t = some true := by refute

/-- Nothing is a key of an empty dictionary. -/
theorem has_key_empty (d : «Dict{String, Int64}») (s : String) (h : d.count = 0) :
    (has_key d s).map (·.map (·.1)) = some (.ok false) := by simp [has_key, h, Except.map]
theorem get_key_empty (d : «Dict{String, Int64}») (s : String) (h : d.count = 0) :
    (get_key d s).map (·.map (·.1)) = some (.ok 0) := by simp [get_key, h, Except.map]
