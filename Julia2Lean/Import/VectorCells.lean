import Julia2Lean.Import.Payloads

/-!
# The cells of a vector

A `Memory` object keeps its elements as bytes and references. `Coding.fill` writes a Lean array over them, whatever else
they hold. Storing an element, or one more element at the end, gives the cells of the changed array.
-/

namespace J2L

namespace IdMap
variable {α : Type}

private def root : IdMap α → Option α
  | .empty => none
  | .node h _ _ => h
private def even : IdMap α → IdMap α
  | .empty => .empty
  | .node _ z _ => z
private def odd : IdMap α → IdMap α
  | .empty => .empty
  | .node _ _ o => o

private theorem key_cases (k : Nat) : k = 0 ∨ (∃ i, k = 2 * i + 2) ∨ ∃ i, k = 2 * i + 1 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · by_cases h0 : k = 0
    · exact .inl h0
    · exact .inr (.inl ⟨k / 2 - 1, by omega⟩)
  · exact .inr (.inr ⟨k / 2, by omega⟩)

private theorem beq_even (i : Nat) : Nat.beq (Nat.mod (2 * i + 2) 2) 0 = true := by
  have : Nat.mod (2 * i + 2) 2 = 0 := by show (2 * i + 2) % 2 = 0; omega
  rw [this]; rfl
private theorem beq_odd (i : Nat) : Nat.beq (Nat.mod (2 * i + 1) 2) 0 = false := by
  have : Nat.mod (2 * i + 1) 2 = 1 := by show (2 * i + 1) % 2 = 1; omega
  rw [this]; rfl
private theorem div_even (i : Nat) : Nat.div (2 * i + 2) 2 = i + 1 := by show (2 * i + 2) / 2 = i + 1; omega
private theorem div_odd (i : Nat) : Nat.div (2 * i + 1) 2 = i := by show (2 * i + 1) / 2 = i; omega

private theorem get?_zero (t : IdMap α) : t.get? 0 = t.root := by cases t <;> rfl
private theorem get?_even (t : IdMap α) (i : Nat) : t.get? (2 * i + 2) = t.even.get? (i + 1) := by
  cases t with
  | empty => rfl
  | node h z o =>
    have h0 : Nat.beq (2 * i + 2) 0 = false := rfl
    rw [get?, h0, beq_even, div_even]; rfl
private theorem get?_odd (t : IdMap α) (i : Nat) : t.get? (2 * i + 1) = t.odd.get? i := by
  cases t with
  | empty => rfl
  | node h z o =>
    have h0 : Nat.beq (2 * i + 1) 0 = false := rfl
    rw [get?, h0, beq_odd, div_odd]; rfl

private theorem setBits_zero (n : Nat) (t : IdMap α) (v : Option α) :
    setBits (n + 1) t 0 v = .node v t.even t.odd := by cases t <;> rfl
private theorem setBits_even (n : Nat) (t : IdMap α) (i : Nat) (v : Option α) :
    setBits (n + 1) t (2 * i + 2) v = .node t.root (setBits n t.even (i + 1) v) t.odd := by
  have h0 : Nat.beq (2 * i + 2) 0 = false := rfl
  cases t <;> (rw [setBits, h0, beq_even, div_even]; rfl)
private theorem setBits_odd (n : Nat) (t : IdMap α) (i : Nat) (v : Option α) :
    setBits (n + 1) t (2 * i + 1) v = .node t.root t.even (setBits n t.odd i v) := by
  have h0 : Nat.beq (2 * i + 1) 0 = false := rfl
  cases t <;> (rw [setBits, h0, beq_odd, div_odd]; rfl)

private theorem get?_setBits_self (n : Nat) : ∀ (t : IdMap α) (k : Nat) (v : Option α), k < n →
    (setBits n t k v).get? k = v := by
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro t k v h
    rcases key_cases k with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [setBits_zero, get?_zero]; rfl
    · rw [setBits_even, get?_even]; exact ih _ _ _ (by omega)
    · rw [setBits_odd, get?_odd]; exact ih _ _ _ (by omega)

private theorem get?_setBits_ne (n : Nat) : ∀ (t : IdMap α) (j k : Nat) (v : Option α), j ≠ k →
    (setBits n t k v).get? j = t.get? j := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro t j k v h
    rcases key_cases k with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases key_cases j with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      simp only [setBits_zero, setBits_even, setBits_odd, get?_zero, get?_even, get?_odd, root, even, odd] <;>
      first | exact absurd rfl h | exact ih _ _ _ _ (by omega)

theorem setBits_setBits (n : Nat) : ∀ (t : IdMap α) (k : Nat) (u v : Option α),
    setBits n (setBits n t k u) k v = setBits n t k v := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro t k u v
    rcases key_cases k with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp only [setBits_zero, setBits_even, setBits_odd, root, even, odd, ih]

theorem setBits_comm (m : Nat) : ∀ (n : Nat) (t : IdMap α) (j k : Nat) (u v : Option α), j ≠ k →
    setBits n (setBits m t j u) k v = setBits m (setBits n t k v) j u := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro n t j k u v h
    cases n with
    | zero => rfl
    | succ n =>
      rcases key_cases k with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases key_cases j with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        simp only [setBits_zero, setBits_even, setBits_odd, root, even, odd] <;>
        first | exact absurd rfl h | rw [ih _ _ _ _ _ _ (by omega)]

private theorem setBits_get (n : Nat) : ∀ (t : IdMap α) (k : Nat) (v : α), t.get? k = some v →
    setBits n t k (some v) = t := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro t k v h
    cases t with
    | empty => cases h
    | node a z o =>
      rcases key_cases k with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [get?_zero] at h; rw [setBits_zero, ← h]; rfl
      · rw [get?_even] at h; rw [setBits_even, ih _ _ _ h]; rfl
      · rw [get?_odd] at h; rw [setBits_odd, ih _ _ _ h]; rfl

theorem get?_set_self (t : IdMap α) (k : Nat) (v : Option α) : (t.set k v)[k]? = v := get?_setBits_self _ _ _ _ (Nat.lt_succ_self k)

theorem get?_set_ne (t : IdMap α) {j k : Nat} (h : j ≠ k) (v : Option α) : (t.set k v)[j]? = t[j]? := get?_setBits_ne _ _ _ _ _ h

theorem get?_insert_self (t : IdMap α) (k : Nat) (v : α) : (t.insert k v)[k]? = some v := get?_setBits_self _ _ _ _ (Nat.lt_succ_self k)

theorem get?_insert_ne (t : IdMap α) {j k : Nat} (h : j ≠ k) (v : α) : (t.insert k v)[j]? = t[j]? := get?_setBits_ne _ _ _ _ _ h

theorem insert_insert (t : IdMap α) (k : Nat) (u v : α) : (t.insert k u).insert k v = t.insert k v := setBits_setBits _ _ _ _ _

theorem insert_comm (t : IdMap α) {j k : Nat} (h : j ≠ k) (u v : α) :
    (t.insert j u).insert k v = (t.insert k v).insert j u := setBits_comm _ _ _ _ _ _ _ h

/-- Writing what is there changes nothing. -/
theorem insert_get (t : IdMap α) {k : Nat} {v : α} (h : t[k]? = some v) : t.insert k v = t := setBits_get _ _ _ _ h

end IdMap

namespace Import

section
variable {α : Type}

/-- Write the values `bs`, given with their offsets, from the offset `base` on. -/
def writeBytes (m : IdMap α) (base : Nat) (bs : List (Nat × α)) : IdMap α :=
  bs.foldl (fun m b => m.insert (base + b.1) b.2) m

private theorem set_writeBytes (base k : Nat) (v : Option α) : ∀ (bs : List (Nat × α)) (m : IdMap α),
    (∀ b ∈ bs, k ≠ base + b.1) → (writeBytes m base bs).set k v = writeBytes (m.set k v) base bs
  | [], _, _ => rfl
  | b :: bs, m, h => by
    show (writeBytes (m.insert _ _) base bs).set k v = writeBytes ((m.set k v).insert _ _) base bs
    rw [set_writeBytes base k v bs _ fun a ha => h a (List.mem_cons_of_mem _ ha)]
    exact congrArg (fun t => writeBytes t base bs)
      (IdMap.setBits_comm (base + b.1 + 1) (k + 1) m _ _ (some b.2) v (h b List.mem_cons_self).symm)

private theorem insert_writeBytes (base k : Nat) (v : α) (bs : List (Nat × α)) (m : IdMap α)
    (h : ∀ b ∈ bs, k ≠ base + b.1) : (writeBytes m base bs).insert k v = writeBytes (m.insert k v) base bs :=
  set_writeBytes base k (some v) bs m h

private theorem clear_writeBytes (base p : Nat) (bs : List (Nat × α)) : ∀ (ks : List Nat) (m : IdMap α),
    (∀ k ∈ ks, ∀ b ∈ bs, p + k ≠ base + b.1) →
    ks.foldl (fun t k => t.set (p + k) none) (writeBytes m base bs) =
      writeBytes (ks.foldl (fun t k => t.set (p + k) none) m) base bs
  | [], _, _ => rfl
  | k :: ks, m, h => by
    rw [List.foldl_cons, List.foldl_cons, set_writeBytes _ _ _ _ _ (h k List.mem_cons_self),
      clear_writeBytes base p bs ks _ fun a ha => h a (List.mem_cons_of_mem _ ha)]

private theorem writeBytes_comm (p q : Nat) (as : List (Nat × α)) : ∀ (bs : List (Nat × α)) (m : IdMap α),
    (∀ a ∈ as, ∀ b ∈ bs, p + a.1 ≠ q + b.1) →
    writeBytes (writeBytes m p as) q bs = writeBytes (writeBytes m q bs) p as
  | [], _, _ => rfl
  | b :: bs, m, h => by
    show writeBytes ((writeBytes m p as).insert _ _) q bs = writeBytes (writeBytes (m.insert _ _) q bs) p as
    rw [insert_writeBytes _ _ _ as _ fun a ha => (h a ha b List.mem_cons_self).symm,
      writeBytes_comm p q as bs _ fun a ha b hb => h a ha b (List.mem_cons_of_mem _ hb)]

private theorem writeBytes_writeBytes (base : Nat) : ∀ (as bs : List (Nat × α)) (m : IdMap α),
    as.map (·.1) = bs.map (·.1) → (as.map (·.1)).Nodup →
    writeBytes (writeBytes m base as) base bs = writeBytes m base bs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | a :: as, b :: bs, m, h, hd => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [List.map_cons, List.nodup_cons] at hd
    show writeBytes ((writeBytes (m.insert _ _) base as).insert (base + b.1) b.2) base bs =
      writeBytes (m.insert (base + b.1) b.2) base bs
    rw [insert_writeBytes, h.1, IdMap.insert_insert, writeBytes_writeBytes base as bs _ h.2 hd.2]
    intro x hx e
    exact hd.1 (List.mem_map.mpr ⟨x, hx, by have := h.1; omega⟩)

theorem get?_writeBytes (base : Nat) : ∀ (bs : List (Nat × α)) (m : IdMap α),
    (bs.map (·.1)).Nodup → ∀ b ∈ bs, (writeBytes m base bs)[base + b.1]? = some b.2
  | [], _, _, _, h => absurd h List.not_mem_nil
  | a :: as, m, hd, b, hb => by
    rw [List.map_cons, List.nodup_cons] at hd
    show (writeBytes (m.insert _ _) base as)[base + b.1]? = some b.2
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [← insert_writeBytes, IdMap.get?_insert_self]
      intro x hx e
      exact hd.1 (List.mem_map.mpr ⟨x, hx, by omega⟩)
    · exact get?_writeBytes base as _ hd.2 b hb

private theorem writeBytes_eq (base : Nat) : ∀ (bs : List (Nat × α)) (m : IdMap α),
    (∀ b ∈ bs, m[base + b.1]? = some b.2) → writeBytes m base bs = m
  | [], _, _ => rfl
  | b :: bs, m, h => by
    show writeBytes (m.insert _ _) base bs = m
    rw [IdMap.insert_get m (h b List.mem_cons_self)]
    exact writeBytes_eq base bs m fun a ha => h a (List.mem_cons_of_mem _ ha)

private theorem get?_writeBytes_ne (base k : Nat) : ∀ (bs : List (Nat × α)) (m : IdMap α),
    (∀ b ∈ bs, k ≠ base + b.1) → (writeBytes m base bs)[k]? = m[k]?
  | [], _, _ => rfl
  | b :: bs, m, h => by
    show (writeBytes (m.insert _ _) base bs)[k]? = _
    rw [get?_writeBytes_ne base k bs _ fun a ha => h a (List.mem_cons_of_mem _ ha), IdMap.get?_insert_ne _ (h b List.mem_cons_self)]

private theorem writeBytes_append (m : IdMap α) (base : Nat) (as bs : List (Nat × α)) :
    writeBytes m base (as ++ bs) = writeBytes (writeBytes m base as) base bs := List.foldl_append

/-- The values `bs` with offsets that are larger by `off`. -/
def shift (off : Nat) (bs : List (Nat × α)) : List (Nat × α) := bs.map fun b => (off + b.1, b.2)

private theorem writeBytes_shift (base off : Nat) (bs : List (Nat × α)) (m : IdMap α) :
    writeBytes m base (shift off bs) = writeBytes m (base + off) bs := by
  simp only [writeBytes, shift, List.foldl_map, Nat.add_assoc]

private theorem shift_offsets (off : Nat) (bs : List (Nat × α)) : (shift off bs).map (·.1) = (bs.map (·.1)).map (off + ·) := by
  simp only [shift, List.map_map]; rfl

end

/-! ## How elements are stored -/

/-- How a memory stores elements that `E` describes: `size` bytes for each, of which `x` sets `bytes x`, and the references
`refs x`, each with the offset of its word. The other bytes are padding. -/
structure Coding (E : Type) where
  size : Nat
  bytes : E → List (Nat × UInt8)
  refs : E → List (Nat × Val) := fun _ => []

/-- The offset of the word with the byte `k`. -/
def wordOf (k : Nat) : Nat := k - k % 8

/-- The cells hold no address, and references only at the offsets where the layout `l` of the elements has them.
Clearing a reference can leave empty nodes in the address map; for plain bytes we keep both maps empty because
the interpreter checks their sizes before writing to a string. -/
def Cells.Fit (size : Nat) (l : Layout) (c : Cells) : Prop :=
  (∀ k : Nat, c.addresses[k]? = none) ∧ (refOffsets l = [] → c.refs = .empty ∧ c.addresses = .empty) ∧
    ∀ (k : Nat) (v : Val), c.refs[k]? = some v → k % size ∈ refOffsets l

theorem fit_empty {size : Nat} {l : Layout} : Cells.Fit size l ⟨.empty, .empty, .empty⟩ :=
  ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ h => nomatch h⟩

/-- From `base` on, `c` has room for a value with bytes at the offsets `bs` and references at the offsets `rs`: the words of
the bytes hold no reference, and each reference gets a whole word. -/
structure Cells.Room (c : Cells) (base : Nat) (bs rs : List Nat) : Prop where
  addresses : ∀ k : Nat, c.addresses[k]? = none
  free : ∀ b ∈ bs, c.refs[wordOf (base + b)]? = none
  aligned : ∀ r ∈ rs, (base + r) % 8 = 0
  apart : ∀ b ∈ bs, ∀ r ∈ rs, wordOf (base + b) ≠ base + r

namespace Coding

/-- Store `x` at the offset `base`. -/
def write {E : Type} (C : Coding E) (c : Cells) (base : Nat) (x : E) : Cells :=
  { c with bytes := writeBytes c.bytes base (C.bytes x), refs := writeBytes c.refs base (C.refs x) }

/-- `x` is at the offset `base` with all its bytes and references. -/
def There {E : Type} (C : Coding E) (bytes : IdMap UInt8) (ref : Nat → Option Val) (base : Nat) (x : E) : Prop :=
  (∀ b ∈ C.bytes x, bytes[base + b.1]? = some b.2) ∧ ∀ b ∈ C.refs x, ref (base + b.1) = some b.2

/-- `C` says how the interpreter stores the value `val x` with the layout `l`, as an element or as a field. -/
structure StoresAt {E : Type} (C : Coding E) (w : World) (l : Layout) (val : E → Val) : Prop where
  bytes_at : ∀ x, (C.bytes x).map (·.1) = byteOffsets l
  refs_at : ∀ x, (C.refs x).map (·.1) = refOffsets l
  noAddress : ∀ x, containsAddress (val x) = false
  encode : ∀ heap base x (c : Cells), Cells.Room c base (byteOffsets l) (refOffsets l) →
    encode w heap base l (val x) c = .ok (C.write c base x)
  decode : ∀ (r : Region) base x, (∀ k, r.address k = none) → (∀ b ∈ byteOffsets l, r.ref (wordOf (base + b)) = none) →
    C.There r.bytes r.ref base x → decode w r base l = .ok (some (val x))
  /-- A value that is read is there with all its bytes and references. -/
  decoded : ∀ (r : Region) base x, (∀ k, r.address k = none) → (∀ b ∈ byteOffsets l, r.ref (wordOf (base + b)) = none) →
    r.filled = false → J2L.decode w r base l = .ok (some (val x)) → C.There r.bytes r.ref base x

/-- The numbers are in increasing order and none is below `n`. -/
def increasingFrom : Nat → List Nat → Bool
  | _, [] => true
  | n, k :: ks => Nat.ble n k && increasingFrom (k + 1) ks

/-- Elements of `size` bytes with the layout `l` can follow each other in a memory: the fields are inside, one after the other,
and every reference has a word of its own. -/
def wellPlaced (size : Nat) (l : Layout) : Bool :=
  increasingFrom 0 (byteOffsets l) && increasingFrom 0 (refOffsets l) && (byteOffsets l).all (Nat.blt · size) &&
    (refOffsets l).all (fun r => Nat.blt r size && Nat.beq (r % 8) 0 && Nat.beq (size % 8) 0) &&
    (byteOffsets l).all fun b => (refOffsets l).all fun r => !Nat.beq (wordOf b) r

/-- `C` says how a memory stores elements, each of which is `val x` with the layout `l` for some `x`. -/
structure Stores {E : Type} (C : Coding E) (w : World) (l : Layout) (val : E → Val) : Prop extends C.StoresAt w l val where
  positive : 0 < C.size
  placed : wellPlaced C.size l = true

private theorem increasingFrom_ge : ∀ (ks : List Nat) (n : Nat), increasingFrom n ks = true → ∀ k ∈ ks, n ≤ k
  | [], _, _, _, h => absurd h List.not_mem_nil
  | a :: ks, n, h, k, hk => by
    rw [increasingFrom, Bool.and_eq_true] at h
    have ha := Nat.le_of_ble_eq_true h.1
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ha
    · have := increasingFrom_ge ks _ h.2 k hk; omega

private theorem increasingFrom_nodup : ∀ (ks : List Nat) (n : Nat), increasingFrom n ks = true → ks.Nodup
  | [], _, _ => List.nodup_nil
  | a :: ks, n, h => by
    rw [increasingFrom, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, increasingFrom_nodup ks _ h.2⟩
    have := increasingFrom_ge ks _ h.2 a ha
    omega

private theorem increasingFrom_range : ∀ k n, increasingFrom n (List.range' n k) = true
  | 0, _ => rfl
  | k + 1, n => by
    rw [List.range'_succ, increasingFrom, increasingFrom_range k (n + 1), Nat.ble_self_eq_true]; rfl

private structure Placed (size : Nat) (l : Layout) : Prop where
  bytes_nodup : (byteOffsets l).Nodup
  refs_nodup : (refOffsets l).Nodup
  bytes_lt : ∀ b ∈ byteOffsets l, b < size
  refs_lt : ∀ r ∈ refOffsets l, r < size
  refs_word : ∀ r ∈ refOffsets l, r % 8 = 0
  size_word : ∀ r ∈ refOffsets l, size % 8 = 0
  apart : ∀ b ∈ byteOffsets l, ∀ r ∈ refOffsets l, wordOf b ≠ r

private theorem placed_of {size : Nat} {l : Layout} (h : wellPlaced size l = true) : Placed size l := by
  simp only [wellPlaced, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨increasingFrom_nodup _ _ h1, increasingFrom_nodup _ _ h2, h3, fun r hr => (h4 r hr).1.1, fun r hr => Nat.eq_of_beq_eq_true (h4 r hr).1.2,
    fun r hr => Nat.eq_of_beq_eq_true (h4 r hr).2, fun b hb r hr e => by have := h5 b hb r hr; rw [e, Nat.beq_refl] at this; cases this⟩

variable {E : Type} (C : Coding E)

/-- Store `x` as element `i`. -/
def put (c : Cells) (i : Nat) (x : E) : Cells := C.write c (C.size * i) x

def fillFrom : Nat → List E → Cells → Cells
  | _, [], c => c
  | i, x :: xs, c => fillFrom (i + 1) xs (C.put c i x)

/-- The cells `c` with the elements `xs`, the first of them as element `off`. -/
def fill (c : Cells) (off : Nat) (xs : Array E) : Cells := C.fillFrom off xs.toList c

private theorem fillFrom_append (x : E) : ∀ (xs : List E) (i : Nat) (c : Cells),
    C.fillFrom i (xs ++ [x]) c = C.put (C.fillFrom i xs c) (i + xs.length) x
  | [], _, _ => rfl
  | y :: xs, i, c => by
    rw [List.cons_append, fillFrom, fillFrom, fillFrom_append x xs, List.length_cons, Nat.add_right_comm, Nat.add_assoc]

theorem put_fill_push (c : Cells) (off : Nat) (xs : Array E) (x : E) :
    C.put (C.fill c off xs) (off + xs.size) x = C.fill c off (xs.push x) := by
  rw [fill, fill, Array.toList_push, fillFrom_append, Array.length_toList]

variable {C} {w : World} {l : Layout} {val : E → Val}

private theorem apart {s i j a b : Nat} (h : i ≠ j) (ha : a < s) (hb : b < s) : s * i + a ≠ s * j + b := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this; omega
  · have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this; omega

private theorem Stores.bytes_mem (S : C.Stores w l val) {x : E} {b : Nat × UInt8} (h : b ∈ C.bytes x) : b.1 ∈ byteOffsets l :=
  S.bytes_at x ▸ List.mem_map_of_mem (f := (·.1)) h
private theorem Stores.refs_mem (S : C.Stores w l val) {x : E} {b : Nat × Val} (h : b ∈ C.refs x) : b.1 ∈ refOffsets l :=
  S.refs_at x ▸ List.mem_map_of_mem (f := (·.1)) h

theorem Stores.inside (S : C.Stores w l val) (x : E) (b : Nat × UInt8) (h : b ∈ C.bytes x) : b.1 < C.size :=
  (placed_of S.placed).bytes_lt _ (S.bytes_mem h)
theorem Stores.refs_inside (S : C.Stores w l val) (x : E) (b : Nat × Val) (h : b ∈ C.refs x) : b.1 < C.size :=
  (placed_of S.placed).refs_lt _ (S.refs_mem h)

private theorem Stores.bytes_nodup (S : C.Stores w l val) (x : E) : ((C.bytes x).map (·.1)).Nodup := by
  rw [S.bytes_at]; exact (placed_of S.placed).bytes_nodup
private theorem Stores.refs_nodup (S : C.Stores w l val) (x : E) : ((C.refs x).map (·.1)).Nodup := by
  rw [S.refs_at]; exact (placed_of S.placed).refs_nodup

/-- The words of numbers are not those of references. -/
theorem Stores.apart (S : C.Stores w l val) : ∀ b ∈ byteOffsets l, ∀ r ∈ refOffsets l, wordOf b ≠ r := (placed_of S.placed).apart

theorem Stores.refs_word (S : C.Stores w l val) : ∀ r ∈ refOffsets l, r % 8 = 0 := (placed_of S.placed).refs_word

theorem fit_clearPadding {size : Nat} {l : Layout} {c : Cells} (h : Cells.Fit size l c) (base : Nat) :
    Cells.Fit size l (c.clearPadding base size l) := h

theorem fit_put (S : C.Stores w l val) {c : Cells} (h : Cells.Fit C.size l c) (i : Nat) (x : E) : Cells.Fit C.size l (C.put c i x) := by
  refine ⟨h.1, fun e => ?_, fun k v hk => ?_⟩
  · have hr := S.refs_at x
    rw [e] at hr
    show writeBytes c.refs _ (C.refs x) = _ ∧ c.addresses = _
    rw [List.map_eq_nil_iff.mp hr]
    exact h.2.1 e
  · by_cases hx : ∃ b ∈ C.refs x, k = C.size * i + b.1
    · obtain ⟨b, hb, rfl⟩ := hx
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (S.refs_inside x b hb)]
      exact S.refs_mem hb
    · refine h.2.2 k v ?_
      rw [← hk]
      exact (get?_writeBytes_ne _ _ _ _ fun b hb e => hx ⟨b, hb, e⟩).symm

private theorem fit_fillFrom (S : C.Stores w l val) : ∀ {c : Cells} (_ : Cells.Fit C.size l c) (i : Nat) (xs : List E),
    Cells.Fit C.size l (C.fillFrom i xs c)
  | _, h, _, [] => h
  | _, h, i, x :: xs => fit_fillFrom S (fit_put S h i x) (i + 1) xs

theorem fit_fill (S : C.Stores w l val) {c : Cells} (h : Cells.Fit C.size l c) (off : Nat) (xs : Array E) :
    Cells.Fit C.size l (C.fill c off xs) := fit_fillFrom S h off xs.toList

private theorem Stores.room (S : C.Stores w l val) {c : Cells} (h : Cells.Fit C.size l c) (i : Nat) :
    Cells.Room c (C.size * i) (byteOffsets l) (refOffsets l) := by
  have p := placed_of S.placed
  have word : ∀ r ∈ refOffsets l, (C.size * i) % 8 = 0 := fun r hr => by rw [Nat.mul_mod, p.size_word r hr, Nat.zero_mul]
  refine ⟨h.1, fun b hb => ?_, fun r hr => ?_, fun b hb r hr e => ?_⟩
  · cases hv : c.refs[wordOf (C.size * i + b)]? with
    | none => rfl
    | some v =>
      have hm := h.2.2 _ v hv
      have hw := word _ hm
      have hlt := p.bytes_lt b hb
      have e : wordOf (C.size * i + b) = C.size * i + wordOf b := by simp only [wordOf]; omega
      rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by simp only [wordOf]; omega)] at hm
      exact absurd rfl (p.apart b hb _ hm)
  · have := word r hr
    have := p.refs_word r hr
    omega
  · have := word r hr
    exact p.apart b hb r hr (by simp only [wordOf] at e ⊢; omega)

theorem Stores.encode_element (S : C.Stores w l val) {c : Cells} (h : Cells.Fit C.size l c) (heap : Heap) (i : Nat) (x : E) :
    J2L.encode w heap (C.size * i) l (val x) c = .ok (C.put c i x) := S.encode heap _ x c (S.room h i)

/-- What is read where `x` was written. -/
theorem Stores.decode_element (S : C.Stores w l val) {c : Cells} (h : Cells.Fit C.size l c) {r : Region} (hb : r.bytes = c.bytes)
    (hr : r.ref = fun k => c.refs[k]?) (ha : r.address = fun k => c.addresses[k]?) {i : Nat} {x : E}
    (there : C.There c.bytes (fun k => c.refs[k]?) (C.size * i) x) : J2L.decode w r (C.size * i) l = .ok (some (val x)) :=
  S.decode r _ x (ha ▸ h.1) (hr ▸ (S.room h i).free) (by rw [hb, hr]; exact there)

theorem Stores.load_element (S : C.Stores w l val) {c : Cells} (h : Cells.Fit C.size l c) {r : Region} (hb : r.bytes = c.bytes)
    (hr : r.ref = fun k => c.refs[k]?) (ha : r.address = fun k => c.addresses[k]?) {i : Nat} {x : E}
    (there : C.There c.bytes (fun k => c.refs[k]?) (C.size * i) x) : loadElement w r (C.size * i) l = .ok (val x) := by
  have hd := S.decode_element h hb hr ha there
  have hx := S.refs_at x
  cases e : refOffsets l with
  | nil => simp only [loadElement, e, hd, bind, Result.bind, pure]
  | cons k ks =>
    rw [e] at hx
    obtain ⟨b, bs, hbs, rfl, -⟩ := List.map_eq_cons_iff.mp hx
    have hk : r.ref (C.size * i + b.1) = some b.2 := by rw [hr]; exact there.2 b (hbs ▸ List.mem_cons_self)
    simp only [loadElement, e, Region.reference, hk, hd, bind, Result.bind, pure, Option.isNone_some, Bool.false_eq_true, ite_false]

theorem Stores.element_there (S : C.Stores w l val) {c : Cells} (h : Cells.Fit C.size l c) {i : Nat} {x : E}
    (hd : J2L.decode w (cellsRegion {} 0 c) (C.size * i) l = .ok (some (val x))) :
    C.There c.bytes (fun k => c.refs[k]?) (C.size * i) x :=
  S.decoded (cellsRegion {} 0 c) _ x h.1 (S.room h i).free rfl hd

private theorem clearPadding_put (S : C.Stores w l val) (c : Cells) (i j : Nat) (x : E) :
    (C.put c i x).clearPadding (C.size * j) C.size l = C.put (c.clearPadding (C.size * j) C.size l) i x := by
  simp only [put, write, Cells.clearPadding]
  rw [clear_writeBytes]
  intro k hk b hb
  have hp : k < C.size ∧ k ∉ byteOffsets l := by
    cases l <;> simp [padding, byteOffsets, List.mem_range'_1] at hk ⊢ <;>
      first | exact hk | exact ⟨hk.1, hk.2.1⟩ | omega
  by_cases h : j = i
  · subst j
    intro e
    exact hp.2 (Nat.add_left_cancel e ▸ S.bytes_mem hb)
  · exact apart h hp.1 (S.inside x b hb)

/-- Clearing one element's padding leaves the field bytes of every element intact. -/
theorem clearPadding_fill (S : C.Stores w l val) (c : Cells) (off : Nat) (xs : Array E) (j : Nat) :
    (C.fill c off xs).clearPadding (C.size * j) C.size l = C.fill (c.clearPadding (C.size * j) C.size l) off xs := by
  unfold fill
  induction xs.toList generalizing off c with
  | nil => rfl
  | cons x xs ih => rw [fillFrom, fillFrom, ih, clearPadding_put S]

private theorem put_comm (S : C.Stores w l val) (c : Cells) {i j : Nat} (h : i ≠ j) (x y : E) :
    C.put (C.put c i x) j y = C.put (C.put c j y) i x := by
  simp only [put, write]
  rw [writeBytes_comm _ _ _ _ _ fun a ha b hb => apart h (S.inside x a ha) (S.inside y b hb),
    writeBytes_comm _ _ _ _ _ fun a ha b hb => apart h (S.refs_inside x a ha) (S.refs_inside y b hb)]

private theorem put_put (S : C.Stores w l val) (c : Cells) (i : Nat) (x y : E) :
    C.put (C.put c i x) i y = C.put c i y := by
  simp only [put, write]
  rw [writeBytes_writeBytes _ _ _ _ ((S.bytes_at x).trans (S.bytes_at y).symm) (S.bytes_nodup x),
    writeBytes_writeBytes _ _ _ _ ((S.refs_at x).trans (S.refs_at y).symm) (S.refs_nodup x)]

private theorem put_fillFrom (S : C.Stores w l val) (x : E) : ∀ (xs : List E) (i k : Nat) (c : Cells), k < i →
    C.put (C.fillFrom i xs c) k x = C.fillFrom i xs (C.put c k x)
  | [], _, _, _, _ => rfl
  | y :: xs, i, k, c, h => by
    rw [fillFrom, fillFrom, put_fillFrom S x xs _ _ _ (by omega), put_comm S c (by omega)]

private theorem fillFrom_set (S : C.Stores w l val) (x : E) : ∀ (xs : List E) (i : Nat) (c : Cells) (j : Nat),
    j < xs.length → C.put (C.fillFrom i xs c) (i + j) x = C.fillFrom i (xs.set j x) c
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | y :: xs, i, c, 0, _ => by
    show C.put (C.fillFrom (i + 1) xs (C.put c i y)) i x = C.fillFrom (i + 1) xs (C.put c i x)
    rw [put_fillFrom S x xs _ _ _ (by omega), put_put S]
  | y :: xs, i, c, j + 1, h => by
    rw [List.set_cons_succ, fillFrom, fillFrom, ← fillFrom_set S x xs _ _ _ (Nat.lt_of_succ_lt_succ h)]
    congr 1; omega

theorem put_fill_set (S : C.Stores w l val) (c : Cells) (off : Nat) (xs : Array E) {i : Nat} (h : i < xs.size) (x : E) :
    C.put (C.fill c off xs) (off + i) x = C.fill c off (xs.set i x) := by
  rw [fill, fill, Array.toList_set]
  exact fillFrom_set S x xs.toList off c i (by simpa using h)

private theorem fillFrom_there (S : C.Stores w l val) : ∀ (xs : List E) (i : Nat) (c : Cells) (j : Nat) (h : j < xs.length),
    C.There (C.fillFrom i xs c).bytes (fun k => (C.fillFrom i xs c).refs[k]?) (C.size * (i + j)) xs[j]
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | y :: xs, i, c, 0, _ => by
    rw [fillFrom, ← put_fillFrom S y xs _ _ _ (by omega)]
    exact ⟨get?_writeBytes _ _ _ (S.bytes_nodup y), get?_writeBytes _ _ _ (S.refs_nodup y)⟩
  | y :: xs, i, c, j + 1, h => by
    have := fillFrom_there S xs (i + 1) (C.put c i y) j (Nat.lt_of_succ_lt_succ h)
    rwa [Nat.add_right_comm, Nat.add_assoc] at this

/-- The elements that were written are there. -/
theorem fill_there (S : C.Stores w l val) (c : Cells) (off : Nat) (xs : Array E) {i : Nat} (h : i < xs.size) :
    C.There (C.fill c off xs).bytes (fun k => (C.fill c off xs).refs[k]?) (C.size * (off + i)) xs[i] := by
  have := fillFrom_there S xs.toList off c i (by simpa using h)
  rwa [Array.getElem_toList] at this

private theorem fillFrom_eq : ∀ (xs : List E) (i : Nat) (c : Cells),
    (∀ j (_ : j < xs.length), C.There c.bytes (fun k => c.refs[k]?) (C.size * (i + j)) xs[j]) → C.fillFrom i xs c = c
  | [], _, _, _ => rfl
  | y :: xs, i, c, h => by
    have h0 : C.There c.bytes (fun k => c.refs[k]?) (C.size * i) y := h 0 (Nat.zero_lt_succ _)
    have hp : C.put c i y = c := by
      show { c with bytes := writeBytes c.bytes (C.size * i) (C.bytes y), refs := writeBytes c.refs (C.size * i) (C.refs y) } = c
      rw [writeBytes_eq _ _ _ h0.1, writeBytes_eq _ _ _ h0.2]
    rw [fillFrom, hp]
    refine fillFrom_eq xs (i + 1) c fun j hj => ?_
    have := h (j + 1) (Nat.succ_lt_succ hj)
    rwa [Nat.add_right_comm, Nat.add_assoc]

/-- Cells that hold `xs` are cells with `xs` written over them. -/
theorem eq_fill (_S : C.Stores w l val) (c : Cells) (off : Nat) (xs : Array E)
    (h : ∀ i (_ : i < xs.size), C.There c.bytes (fun k => c.refs[k]?) (C.size * (off + i)) xs[i]) :
    c = C.fill c off xs := (fillFrom_eq xs.toList off c fun i hi => by simpa using h i (by simpa using hi)).symm

/-- The elements before `i` and from `j` on belong to the other bytes. -/
theorem fill_part (S : C.Stores w l val) (c : Cells) (off i j : Nat) (xs : Array E) :
    C.fill c off xs = C.fill (C.fill c off xs) (off + i) (xs.extract i j) := by
  refine eq_fill S _ _ _ fun k hk => ?_
  have hk' : i + k < xs.size := by rw [Array.size_extract] at hk; omega
  simpa [Nat.add_assoc] using fill_there S c off xs hk'

theorem fill_take (S : C.Stores w l val) (c : Cells) (off n : Nat) (xs : Array E) :
    C.fill c off xs = C.fill (C.fill c off xs) off (xs.extract 0 n) := fill_part S c off 0 n xs

theorem fill_overwrite (S : C.Stores w l val) (c : Cells) (off j : Nat) (xs part : Array E) (hj : j ≤ xs.size) :
    C.fill (C.fill c off xs) (off + j) part =
      C.fill (C.fill c off xs) off (xs.extract 0 j ++ part ++ xs.extract (j + part.size) xs.size) := by
  have leftFirst (a b : List E) (i : Nat) (d : Cells) :
      C.fillFrom i (a ++ b) d = C.fillFrom (i + a.length) b (C.fillFrom i a d) := by
    induction a generalizing i d with
    | nil => rfl
    | cons x a ih =>
      rw [List.cons_append, fillFrom, fillFrom, ih, List.length_cons, Nat.add_right_comm, Nat.add_assoc]
  have rightFirst (a b : List E) (i : Nat) (d : Cells) :
      C.fillFrom i (a ++ b) d = C.fillFrom i a (C.fillFrom (i + a.length) b d) := by
    induction a generalizing i d with
    | nil => rfl
    | cons x a ih =>
      rw [List.cons_append, fillFrom, fillFrom, ih, List.length_cons, Nat.add_right_comm, Nat.add_assoc,
        put_fillFrom S x b _ _ _ (by omega)]
  have len : (xs.extract 0 j).toList.length = j := by rw [Array.length_toList, Array.size_extract]; omega
  have pre := fill_take S c off j xs
  have post := fill_part S c off (j + part.size) xs.size xs
  unfold fill at pre post ⊢
  rw [Array.toList_append, Array.toList_append, List.append_assoc, leftFirst, len, ← pre, rightFirst, Array.length_toList,
    Nat.add_assoc, ← post]

/-- `fill_overwrite` for elements `i` to `i + k` of a vector. -/
theorem fill_splice (S : C.Stores w l val) (c : Cells) (off i j k : Nat) (xs ys : Array E) (hj : j ≤ xs.size) (hi : i + k ≤ ys.size) :
    C.fill (C.fill c off xs) (off + j) (#[] ++ ys.extract i (i + k)) =
      C.fill (C.fill c off xs) off (xs.extract 0 j ++ ys.extract i (i + k) ++ xs.extract (j + k) xs.size) := by
  have size : (ys.extract i (i + k)).size = k := by rw [Array.size_extract]; omega
  rw [Array.empty_append, fill_overwrite S c off j xs _ hj, size]

theorem fill_pop (S : C.Stores w l val) (c : Cells) (off : Nat) (xs : Array E) :
    C.fill c off xs = C.fill (C.fill c off xs) off xs.pop := by
  have := fill_take S c off (xs.size - 1) xs
  rwa [show xs.extract 0 (xs.size - 1) = xs.pop from Array.ext (by simp) (by intros; simp)] at this

end Coding

/-! ## Numbers and Booleans -/

/-- The `k` lowest bytes of `n`, from the offset `i` on. -/
def bytesOf : Nat → Nat → Nat → List (Nat × UInt8)
  | _, 0, _ => []
  | i, k + 1, n => (i, UInt8.ofNat (n % 256)) :: bytesOf (i + 1) k (n / 256)

/-- A number of `n` bits in `k` bytes. -/
def bitsCoding (n k : Nat) : Coding (BitVec n) where
  size := k
  bytes x := bytesOf 0 k x.toNat

private theorem bytesOf_offsets : ∀ i k n, (bytesOf i k n).map (·.1) = List.range' i k
  | _, 0, _ => rfl
  | i, k + 1, n => by rw [bytesOf, List.map_cons, bytesOf_offsets, List.range'_succ]

private theorem bytesOf_offset (i k n : Nat) (b : Nat × UInt8) (h : b ∈ bytesOf i k n) : b.1 < i + k := by
  have := List.mem_map_of_mem (f := (·.1)) h
  rw [bytesOf_offsets, List.mem_range'_1] at this
  exact this.2

private theorem writeLE_eq (base : Nat) : ∀ (k i n : Nat) (c : Cells),
    writeLE c (base + i) k n = { c with bytes := writeBytes c.bytes base (bytesOf i k n) }
  | 0, _, _, _ => rfl
  | k + 1, i, n, c => by rw [writeLE, Nat.add_assoc, writeLE_eq base k (i + 1)]; rfl

/-- Memory with the bytes `m` and nothing else. -/
private def plainRegion (m : IdMap UInt8) : Region := cellsRegion {} 0 { bytes := m }

/-- Whether the `k` bytes from `base` on are all in `m`. -/
private def there (m : IdMap UInt8) (base k : Nat) : Bool :=
  Region.known { byte := fun _ => 0, filled := false, ref := fun _ => none, address := fun _ => none, cfg := {}, bytes := m } base k

private theorem there_succ (m : IdMap UInt8) (base k : Nat) :
    there m base (k + 1) = ((m[base]?).isSome && there m (base + 1) k) := rfl

private theorem load_plain {r : Region} {base k : Nat} (h : r.plain base k = true) :
    r.load base k = if there r.bytes base k then .ok (readLE (plainRegion r.bytes) base k)
      else if r.filled then .ok (readLE r base k) else .gap unwrittenGap := by
  unfold Region.load; rw [h]; rfl

/-- What holds for the word of every byte holds for every word with one of the bytes. -/
private theorem words_of {p : Nat → Prop} {base k : Nat} (h : ∀ j < k, p (wordOf (base + j))) : ∀ m ∈ wordsOf base k, p m := by
  intro m hm
  unfold wordsOf at hm
  split at hm
  · exact absurd hm List.not_mem_nil
  · rename_i hk
    rw [beq_iff_eq] at hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    rw [List.mem_range] at hi
    have := h (8 * i - base % 8) (by omega)
    rwa [show wordOf (base + (8 * i - base % 8)) = base - base % 8 + 8 * i by simp only [wordOf]; omega] at this

private theorem plain_of {r : Region} {base k : Nat} (h : ∀ j < k, r.ref (wordOf (base + j)) = none) (h' : ∀ k, r.address k = none) :
    r.plain base k = true := by
  have hw := words_of (p := fun m => r.ref m = none) h
  unfold Region.plain
  simp only [h']
  split
  · rename_i e
    rw [Bool.and_eq_true, decide_eq_true_eq] at e
    have := h 0 e.1
    simp only [wordOf, Nat.add_zero] at this
    simp [this]
  · rw [List.all_eq_true]
    intro m hm
    simp [hw m hm]

private theorem foldlM_same {α β : Type} (f : β → α → Result β) (b : β) : ∀ as : List α, (∀ a ∈ as, f b a = .ok b) →
    as.foldlM f b = .ok b
  | [], _ => rfl
  | a :: as, h => by
    rw [List.foldlM_cons, h a List.mem_cons_self]
    exact foldlM_same f b as fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem release_free {c : Cells} {base k : Nat} (ha : ∀ m : Nat, c.addresses[m]? = none)
    (hf : ∀ j < k, c.refs[wordOf (base + j)]? = none) : c.release base k = .ok c := by
  have hw := words_of (p := fun m => c.refs[m]? = none) hf
  unfold Cells.release
  split
  · rfl
  · exact foldlM_same _ c _ fun m hm => by simp [hw m hm, ha m]

private theorem byte_of {m : IdMap UInt8} {k : Nat} {b : UInt8} (h : m[k]? = some b) :
    (plainRegion m).byte k = b.toNat := by
  simp only [plainRegion, cellsRegion, h]

private theorem there_of_bytes (m : IdMap UInt8) (base : Nat) : ∀ k i n,
    (∀ b ∈ bytesOf i k n, m[base + b.1]? = some b.2) →
    there m (base + i) k = true ∧ readLE (plainRegion m) (base + i) k = leSum k n
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, i, n, h => by
    have h0 := h _ List.mem_cons_self
    have ⟨h1, h2⟩ := there_of_bytes m base k (i + 1) (n / 256) fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨by rw [there_succ, h0]; exact h1, readLE_byte (byte_of h0) h2⟩

private theorem bytes_of_there (m : IdMap UInt8) (base : Nat) : ∀ k i, there m (base + i) k = true →
    readLE (plainRegion m) (base + i) k < 256 ^ k ∧
    ∀ b ∈ bytesOf i k (readLE (plainRegion m) (base + i) k), m[base + b.1]? = some b.2
  | 0, _, _ => ⟨Nat.one_pos, fun _ h => absurd h List.not_mem_nil⟩
  | k + 1, i, h => by
    rw [there_succ, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h.1
    have ⟨h1, h2⟩ := bytes_of_there m base k (i + 1) h.2
    have hlt := v.toNat_lt
    rw [readLE_byte (byte_of hv) (rfl : readLE (plainRegion m) (base + (i + 1)) k = _)]
    refine ⟨by rw [Nat.pow_succ]; omega, fun b hb => ?_⟩
    rw [bytesOf, show ∀ a, (v.toNat + 256 * a) % 256 = v.toNat by omega,
      show ∀ a, (v.toNat + 256 * a) / 256 = a by omega, UInt8.ofNat_toNat] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hv
    · exact h2 b hb

theorem bitsCoding_storesAt {w : World} {t : JType} {n k : Nat} (hn : (n + 7) / 8 = k) (h : 256 ^ k = 2 ^ n)
    (ht : isPointerType w t = false) : (bitsCoding n k).StoresAt w (.bits t n) (fun x => .bits t n x) := by
  subst hn
  have offset : ∀ {j}, j < (n + 7) / 8 → j ∈ byteOffsets (.bits t n) := fun hj => List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
  exact {
    bytes_at := fun x => bytesOf_offsets 0 _ _
    refs_at := fun _ => rfl
    noAddress := fun _ => by simp [containsAddress]
    encode := by
      intro heap base x c room
      have := writeLE_eq base ((n + 7) / 8) 0 x.toNat c
      simp only [J2L.encode, beq_self_eq_true, ite_true, Cells.store, bind, Result.bind, pure,
        release_free room.addresses fun j hj => room.free j (offset hj)]
      exact congrArg Result.ok this
    decode := by
      intro r base x h1 h2 hb
      obtain ⟨h3, h4⟩ := there_of_bytes r.bytes base _ 0 _ hb.1
      rw [Nat.add_zero] at h3 h4
      simp only [J2L.decode, ht]
      rw [load_plain (plain_of (fun j hj => h2 j (offset hj)) h1), h3, h4]
      show Result.ok (some (Val.bits t n _)) = _
      rw [load_stored (Nat.le_of_eq h.symm)]
    decoded := by
      intro r base x h1 h2 hf hd
      simp only [J2L.decode, ht] at hd
      rw [load_plain (plain_of (fun j hj => h2 j (offset hj)) h1), hf] at hd
      cases h3 : there r.bytes base ((n + 7) / 8) with
      | false => rw [h3] at hd; cases hd
      | true =>
        rw [h3] at hd
        have hx : BitVec.ofNat n (readLE (plainRegion r.bytes) base ((n + 7) / 8)) = x := by
          injection hd with hd; injection hd with hd; injection hd
        obtain ⟨h4, h5⟩ := bytes_of_there r.bytes base _ 0 h3
        refine ⟨?_, fun _ h => absurd h List.not_mem_nil⟩
        rw [← hx]
        simp only [bitsCoding, BitVec.toNat_ofNat]
        rw [Nat.add_zero] at h4 h5
        rwa [Nat.mod_eq_of_lt (h ▸ h4)] }

theorem bitsCoding_stores {w : World} {t : JType} {n k : Nat} (hk : 0 < k) (hn : (n + 7) / 8 = k) (h : 256 ^ k = 2 ^ n)
    (ht : isPointerType w t = false) : (bitsCoding n k).Stores w (.bits t n) (fun x => .bits t n x) where
  toStoresAt := bitsCoding_storesAt hn h ht
  positive := hk
  placed := by
    subst hn
    have hb : byteOffsets (.bits t n) = List.range' 0 ((n + 7) / 8) := rfl
    have hr : refOffsets (.bits t n) = [] := rfl
    simp only [Coding.wellPlaced, hb, hr, Coding.increasingFrom_range, Coding.increasingFrom, List.all_nil, Bool.true_and, Bool.and_true,
      Bool.and_eq_true, List.all_eq_true, bitsCoding]
    exact ⟨fun b hb => (Nat.blt_eq ▸ (by have := (List.mem_range'_1.mp hb).2; omega) : Nat.blt b _ = true), fun _ _ => trivial⟩

namespace Coding

/-- Elements `x` that are stored as `f x`. -/
def comap {E E' : Type} (C : Coding E) (f : E' → E) : Coding E' where
  size := C.size
  bytes x := C.bytes (f x)
  refs x := C.refs (f x)

theorem StoresAt.comap {E E' : Type} {C : Coding E} {w : World} {l : Layout} {val : E → Val} (S : C.StoresAt w l val) (f : E' → E) :
    (C.comap f).StoresAt w l (fun x => val (f x)) where
  bytes_at x := S.bytes_at (f x)
  refs_at x := S.refs_at (f x)
  noAddress x := S.noAddress (f x)
  encode heap base x := S.encode heap base (f x)
  decode r base x := S.decode r base (f x)
  decoded r base x := S.decoded r base (f x)

theorem Stores.comap {E E' : Type} {C : Coding E} {w : World} {l : Layout} {val : E → Val} (S : C.Stores w l val) (f : E' → E) :
    (C.comap f).Stores w l (fun x => val (f x)) where
  toStoresAt := S.toStoresAt.comap f
  positive := S.positive
  placed := S.placed

end Coding

/-- A `Bool` is a byte. -/
def boolCoding : Coding Bool where
  size := 1
  bytes b := [(0, if b then 1 else 0)]

private theorem boolCoding_eq : boolCoding = (bitsCoding 8 1).comap fun x => if x = true then 1#8 else 0#8 := by
  simp only [boolCoding, Coding.comap, bitsCoding, Coding.mk.injEq, true_and, and_true]
  funext x; cases x <;> rfl

theorem boolCoding_stores {w : World} {t : JType} (ht : isPointerType w t = false) :
    boolCoding.Stores w (.bits t 8) (fun x => .bits t 8 (if x = true then 1#8 else 0#8)) := by
  rw [boolCoding_eq]
  exact (bitsCoding_stores (by decide) rfl rfl ht).comap _

/-! ## References -/

/-- An element that is stored as the reference `val x`. -/
def refCoding {E : Type} (val : E → Val) : Coding E where
  size := 8
  bytes _ := []
  refs x := [(0, val x)]

theorem refCoding_stores {E : Type} {val : E → Val} {w : World} (h : ∀ x, containsAddress (val x) = false) :
    (refCoding val).Stores w .ref val where
  bytes_at _ := rfl
  refs_at _ := rfl
  noAddress := h
  encode := by
    intro heap base x c room
    have hb : base % 8 = 0 := room.aligned 0 List.mem_cons_self
    simp only [J2L.encode, h, hb, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true,
      Cells.setRef, Option.isNone_some, Bool.false_and, room.addresses, Option.isSome_none]
    rfl
  decode := by
    intro r base x _ _ there
    have : r.ref base = some (val x) := there.2 (0, val x) List.mem_cons_self
    simp only [J2L.decode, Region.reference, this]
  decoded := by
    intro r base x _ _ _ hd
    refine ⟨fun _ h => absurd h List.not_mem_nil, fun b hb => ?_⟩
    obtain rfl := List.mem_singleton.mp hb
    simp only [J2L.decode, Region.reference] at hd
    split at hd
    · rename_i v hv
      injection hd with hd
      exact hv.trans hd
    · simp only [bind, Result.bind, pure] at hd
      repeat' split at hd
      all_goals cases hd
  positive := by show 0 < 8; decide
  placed := by show Coding.wellPlaced 8 .ref = true; decide

/-! ## Structs

The fields of a struct are stored one after the other. Their machine values are a product that is nested to the right:
`E₁ × (E₂ × E₃)` for three fields, `E₁` for one field and `Unit` for none. -/

/-- No fields. -/
def noFields : Coding Unit where
  size := 0
  bytes _ := []

/-- One field at the offset `off`, which is the last one. -/
def lastField {E : Type} (off : Nat) (C : Coding E) : Coding E where
  size := C.size
  bytes x := shift off (C.bytes x)
  refs x := shift off (C.refs x)

/-- A field at the offset `off`, and the fields `F` behind it. -/
def nextField {E₁ E₂ : Type} (off : Nat) (C : Coding E₁) (F : Coding E₂) : Coding (E₁ × E₂) where
  size := F.size
  bytes x := shift off (C.bytes x.1) ++ F.bytes x.2
  refs x := shift off (C.refs x.1) ++ F.refs x.2

/-- A struct of `size` bytes with the fields `F`. -/
def structCoding {E : Type} (size : Nat) (F : Coding E) : Coding E := { F with size }

/-- `F` says how the interpreter stores the values `vals x` of the fields of a struct. -/
structure FieldsStore {E : Type} (F : Coding E) (w : World) (offsets : List Nat) (fields : List Layout) (vals : E → List Val) : Prop where
  bytes_at : ∀ x, (F.bytes x).map (·.1) = byteOffsetsFields offsets fields
  refs_at : ∀ x, (F.refs x).map (·.1) = refOffsetsFields offsets fields
  length : ∀ x, (vals x).length = fields.length
  noAddress : ∀ t x, containsAddress (.struct_ t (vals x)) = false
  encode : ∀ heap base x (c : Cells), Cells.Room c base (byteOffsetsFields offsets fields) (refOffsetsFields offsets fields) →
    encodeFields w heap base offsets fields (vals x) c = .ok (F.write c base x)
  decode : ∀ (r : Region) base x, (∀ k, r.address k = none) →
    (∀ b ∈ byteOffsetsFields offsets fields, r.ref (wordOf (base + b)) = none) →
    F.There r.bytes r.ref base x → decodeFields w r base offsets fields = .ok ((vals x).map some)
  decoded : ∀ (r : Region) base x, (∀ k, r.address k = none) →
    (∀ b ∈ byteOffsetsFields offsets fields, r.ref (wordOf (base + b)) = none) →
    r.filled = false → decodeFields w r base offsets fields = .ok ((vals x).map some) → F.There r.bytes r.ref base x

theorem noFields_store {w : World} : FieldsStore noFields w [] [] (fun _ => []) where
  bytes_at _ := rfl
  refs_at _ := rfl
  length _ := rfl
  noAddress _ _ := rfl
  encode _ _ _ _ _ := rfl
  decode _ _ _ _ _ _ := rfl
  decoded _ _ _ _ _ _ _ := ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

private theorem shift_there {α : Type} {f : Nat → Option α} {base off : Nat} {bs : List (Nat × α)} :
    (∀ b ∈ shift off bs, f (base + b.1) = some b.2) ↔ ∀ b ∈ bs, f (base + off + b.1) = some b.2 := by
  simp only [shift, List.mem_map]
  constructor
  · intro h b hb
    rw [Nat.add_assoc]
    exact h _ ⟨b, hb, rfl⟩
  · rintro h _ ⟨b, hb, rfl⟩
    have := h b hb
    rwa [Nat.add_assoc] at this

private theorem there_next {E₁ E₂ : Type} {off base : Nat} {C : Coding E₁} {F : Coding E₂} {bytes : IdMap UInt8} {ref : Nat → Option Val}
    {x : E₁ × E₂} : (nextField off C F).There bytes ref base x ↔ C.There bytes ref (base + off) x.1 ∧ F.There bytes ref base x.2 := by
  have hb := shift_there (f := fun k => bytes[k]?) (base := base) (off := off) (bs := C.bytes x.1)
  have hr := shift_there (f := ref) (base := base) (off := off) (bs := C.refs x.1)
  simp only [Coding.There, nextField, List.mem_append]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨hb.mp fun b m => h b (.inl m), hr.mp fun b m => h' b (.inl m)⟩, fun b m => h b (.inr m), fun b m => h' b (.inr m)⟩
  · rintro ⟨⟨h₁, h₁'⟩, h₂, h₂'⟩
    exact ⟨fun b m => m.elim (hb.mpr h₁ b) (h₂ b), fun b m => m.elim (hr.mpr h₁' b) (h₂' b)⟩

private theorem decodeFields_cons {w : World} {r : Region} {base off : Nat} {offsets : List Nat} {l : Layout} {fields : List Layout} :
    decodeFields w r base (off :: offsets) (l :: fields) =
      (J2L.decode w r (base + off) l).bind fun v => (decodeFields w r base offsets fields).bind fun vs => .ok (v :: vs) := by
  rw [decodeFields]; rfl

theorem nextField_store {E₁ E₂ : Type} {C : Coding E₁} {F : Coding E₂} {w : World} {l : Layout} {val : E₁ → Val} {off : Nat}
    {offsets : List Nat} {fields : List Layout} {vals : E₂ → List Val} (S : C.StoresAt w l val) (T : FieldsStore F w offsets fields vals) :
    FieldsStore (nextField off C F) w (off :: offsets) (l :: fields) (fun x => val x.1 :: vals x.2) := by
  have hb : byteOffsetsFields (off :: offsets) (l :: fields) = (byteOffsets l).map (off + ·) ++ byteOffsetsFields offsets fields := rfl
  have hr : refOffsetsFields (off :: offsets) (l :: fields) = (refOffsets l).map (off + ·) ++ refOffsetsFields offsets fields := rfl
  have free {base : Nat} {p : Nat → Prop} (h : ∀ b ∈ byteOffsetsFields (off :: offsets) (l :: fields), p (wordOf (base + b))) :
      (∀ b ∈ byteOffsets l, p (wordOf (base + off + b))) ∧ ∀ b ∈ byteOffsetsFields offsets fields, p (wordOf (base + b)) := by
    rw [hb] at h
    exact ⟨fun b m => by rw [Nat.add_assoc]; exact h _ (List.mem_append_left _ (List.mem_map_of_mem m)),
      fun b m => h b (List.mem_append_right _ m)⟩
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun t x => ?_, ?_, ?_, ?_⟩
  · rw [hb, nextField, List.map_append, shift_offsets, S.bytes_at, T.bytes_at]
  · rw [hr, nextField, List.map_append, shift_offsets, S.refs_at, T.refs_at]
  · rw [List.length_cons, List.length_cons, T.length]
  · show (containsAddress (val x.1) || containsAddress (.struct_ t (vals x.2))) = false
    rw [S.noAddress, T.noAddress]; rfl
  · intro heap base x c room
    have inRefs : ∀ r ∈ refOffsets l, off + r ∈ refOffsetsFields (off :: offsets) (l :: fields) := fun r m => by
      rw [hr]; exact List.mem_append_left _ (List.mem_map_of_mem m)
    have inRefs' : ∀ r ∈ refOffsetsFields offsets fields, r ∈ refOffsetsFields (off :: offsets) (l :: fields) := fun r m => by
      rw [hr]; exact List.mem_append_right _ m
    have room₁ : Cells.Room c (base + off) (byteOffsets l) (refOffsets l) :=
      ⟨room.addresses, (free (p := fun k => c.refs[k]? = none) room.free).1, fun r m => by rw [Nat.add_assoc]; exact room.aligned _ (inRefs r m),
        fun b m r m' => by rw [Nat.add_assoc base off r]; exact (free (p := fun k => k ≠ base + (off + r)) fun b m => room.apart b m _ (inRefs r m')).1 b m⟩
    have room₂ : Cells.Room (C.write c (base + off) x.1) base (byteOffsetsFields offsets fields) (refOffsetsFields offsets fields) := by
      refine ⟨room.addresses, fun b m => ?_, fun r m => room.aligned r (inRefs' r m),
        fun b m r m' => (free (p := fun k => k ≠ base + r) fun b m => room.apart b m _ (inRefs' r m')).2 b m⟩
      refine (get?_writeBytes_ne _ _ _ _ fun p hp => ?_).trans ((free (p := fun k => c.refs[k]? = none) room.free).2 b m)
      rw [Nat.add_assoc]
      exact (free (p := fun k => k ≠ base + (off + p.1)) fun b m => room.apart b m _
        (inRefs _ (S.refs_at x.1 ▸ List.mem_map_of_mem (f := (·.1)) hp))).2 b m
    have e : encodeFields w heap base (off :: offsets) (l :: fields) (val x.1 :: vals x.2) c =
        (J2L.encode w heap (base + off) l (val x.1) c).bind fun c => encodeFields w heap base offsets fields (vals x.2) c := by
      rw [encodeFields]; rfl
    rw [e, S.encode heap _ _ _ room₁]
    refine (T.encode heap base x.2 _ room₂).trans ?_
    simp only [Coding.write, nextField, writeBytes_append, writeBytes_shift]
  · intro r base x ha hf h
    have ⟨h₁, h₂⟩ := there_next.mp h
    have ⟨f₁, f₂⟩ := free (p := fun k => r.ref k = none) hf
    rw [decodeFields_cons, S.decode r _ _ ha f₁ h₁, T.decode r _ _ ha f₂ h₂]
    rfl
  · intro r base x ha hf hr' h
    have ⟨f₁, f₂⟩ := free (p := fun k => r.ref k = none) hf
    rw [decodeFields_cons] at h
    cases h₁ : J2L.decode w r (base + off) l with
    | ok v =>
      cases h₂ : decodeFields w r base offsets fields with
      | ok vs =>
        rw [h₁, h₂] at h
        obtain ⟨rfl, rfl⟩ : v = some (val x.1) ∧ vs = (vals x.2).map some := by
          injection h with h; injection h with h h'; exact ⟨h, h'⟩
        exact there_next.mpr ⟨S.decoded r _ _ ha f₁ hr' h₁, T.decoded r _ _ ha f₂ hr' h₂⟩
      | _ => rw [h₁, h₂] at h; cases h
    | _ => rw [h₁] at h; cases h

theorem FieldsStore.comap {E E' : Type} {F : Coding E} {w : World} {offsets : List Nat} {fields : List Layout} {vals : E → List Val}
    (S : FieldsStore F w offsets fields vals) (f : E' → E) : FieldsStore (F.comap f) w offsets fields (fun x => vals (f x)) where
  bytes_at x := S.bytes_at (f x)
  refs_at x := S.refs_at (f x)
  length x := S.length (f x)
  noAddress t x := S.noAddress t (f x)
  encode heap base x := S.encode heap base (f x)
  decode r base x := S.decode r base (f x)
  decoded r base x := S.decoded r base (f x)

theorem lastField_store {E : Type} {C : Coding E} {w : World} {l : Layout} {val : E → Val} {off : Nat} (S : C.StoresAt w l val) :
    FieldsStore (lastField off C) w [off] [l] (fun x => [val x]) := by
  have T := (nextField_store (off := off) S noFields_store).comap fun x : E => (x, ())
  have hb : ∀ x, ((nextField off C noFields).comap fun x : E => (x, ())).bytes x = (lastField off C).bytes x := fun x => List.append_nil _
  have hr : ∀ x, ((nextField off C noFields).comap fun x : E => (x, ())).refs x = (lastField off C).refs x := fun x => List.append_nil _
  refine ⟨fun x => hb x ▸ T.bytes_at x, fun x => hr x ▸ T.refs_at x, T.length, T.noAddress, fun heap base x c h => ?_,
    fun r base x ha hf h => T.decode r base x ha hf ?_, fun r base x ha hf h' h => ?_⟩
  · have := T.encode heap base x c h
    rwa [Coding.write, hb, hr] at this
  · rwa [Coding.There, hb, hr]
  · have := T.decoded r base x ha hf h' h
    rwa [Coding.There, hb, hr] at this

private theorem definedPrefix_some : ∀ vs : List Val, definedPrefix (vs.map some) = some vs
  | [] => rfl
  | v :: vs => by
    show (definedPrefix (vs.map some)).map (v :: ·) = _
    rw [definedPrefix_some vs]; rfl

private theorem of_definedPrefix : ∀ (os : List (Option Val)) (vs : List Val), definedPrefix os = some vs → vs.length = os.length →
    os = vs.map some
  | [], vs, h, _ => by injection h with h; subst h; rfl
  | some v :: os, vs, h, hl => by
    have h : (definedPrefix os).map (v :: ·) = some vs := h
    obtain ⟨us, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.map_cons, ← of_definedPrefix os us hu (by simpa using hl)]
  | none :: os, vs, h, hl => by
    have h : (if os.all Option.isNone then some [] else none) = some vs := h
    split at h
    · injection h with h; subst h; simp at hl
    · cases h

private theorem decodeFields_length {w : World} {r : Region} {base : Nat} : ∀ (fields : List Layout) (offsets : List Nat) (os : List (Option Val)),
    decodeFields w r base offsets fields = .ok os → os.length = fields.length
  | [], _, os, h => by rw [decodeFields] at h; injection h with h; subst h; rfl
  | _ :: _, [], _, h => by rw [decodeFields] at h; cases h
  | l :: fields, off :: offsets, os, h => by
    rw [decodeFields_cons] at h
    cases h₁ : J2L.decode w r (base + off) l with
    | ok v =>
      cases h₂ : decodeFields w r base offsets fields with
      | ok vs =>
        rw [h₁, h₂] at h
        injection h with h
        subst h
        rw [List.length_cons, List.length_cons, decodeFields_length fields offsets vs h₂]
      | _ => rw [h₁, h₂] at h; cases h
    | _ => rw [h₁] at h; cases h

/-- A struct as a field of another struct. It can have no bytes at all. -/
theorem structCoding_storesAt {E : Type} {F : Coding E} {w : World} {offsets : List Nat} {fields : List Layout} {vals : E → List Val}
    {t : JType} {size : Nat} (S : FieldsStore F w offsets fields vals) :
    (structCoding size F).StoresAt w (.struct_ t offsets fields) (fun x => .struct_ t (vals x)) where
  bytes_at := S.bytes_at
  refs_at := S.refs_at
  noAddress := S.noAddress t
  encode := S.encode
  decode := fun r base x ha hf h => by
    simp only [J2L.decode, S.decode r base x ha hf h, bind, Result.bind, definedPrefix_some, pure]
  decoded := fun r base x ha hf hr h => by
    simp only [J2L.decode, bind, Result.bind] at h
    cases hd : decodeFields w r base offsets fields with
    | ok os =>
      rw [hd] at h
      simp only at h
      cases hp : definedPrefix os with
      | none => rw [hp] at h; cases h
      | some vs =>
        rw [hp] at h
        obtain rfl : vs = vals x := by injection h with h; injection h with h; injection h
        exact S.decoded r base x ha hf hr (by rw [hd, of_definedPrefix os _ hp ((S.length x).trans (decodeFields_length _ _ _ hd).symm)])
    | _ => rw [hd] at h; cases h

/-- A struct as an element. -/
theorem structCoding_stores {E : Type} {F : Coding E} {w : World} {offsets : List Nat} {fields : List Layout} {vals : E → List Val}
    {t : JType} {size : Nat} (S : FieldsStore F w offsets fields vals) (positive : 0 < size)
    (placed : Coding.wellPlaced size (.struct_ t offsets fields) = true) :
    (structCoding size F).Stores w (.struct_ t offsets fields) (fun x => .struct_ t (vals x)) where
  toStoresAt := structCoding_storesAt S
  positive := positive
  placed := placed

end Import
end J2L
