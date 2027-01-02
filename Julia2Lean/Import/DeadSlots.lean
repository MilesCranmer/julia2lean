import Julia2Lean.Import.Run

/-!
# Local variables that are never read again

A slot is dead at a statement if every way through the code from there assigns it before
reading it, or ends. The variable of a `for` loop is dead at the head of the loop, where it
has no value before the first pass and an old one later. `Dead` is a property of the lowered
code alone. `deadTable` is a proposal for all slots and statements of a method, and `checked`
confirms it.
-/

namespace J2L.Import

/-! ## What a statement does with slots -/

def Rhs.operands : Rhs → List Arg
  | .arg a | .copyast a | .gcPreserveEnd a => [a]
  | .call f as | .new_ f as => f :: as
  | .splatnew f a => [f, a]
  | .foreigncall _ _ _ as | .gcPreserveBegin as => as
  | .isdefinedSlot i => [.slot i]
  | _ => []

def Stmt.operands : Stmt → List Arg
  | .eval r | .assign _ r => Rhs.operands r
  | .gotoIfNot a _ | .ret a | .popException a => [a]
  | .enter _ a => a.toList
  | .leave as => as
  | _ => []

/-- The statements that can follow statement `p`, apart from a handler. -/
def Stmt.next (p : Nat) : Stmt → List Nat
  | .goto d => [d]
  | .gotoIfNot _ d => [p + 1, d]
  | .ret _ | .unreachable => []
  | _ => [p + 1]

/-- The key of the slot that the statement replaces. -/
def Stmt.slot? : Stmt → Option Nat
  | .assign i _ | .newvar i => some (i - 1)
  | _ => none

/-- No statement before the next assignment reads the slot with the key `k`. With a handler
any statement could be the last one, so the code up to there must not enter one. -/
def Dead (b : CodeInfo) (k p : Nat) : Prop :=
  ∃ D : Nat → Prop, D p ∧ ∀ q, D q → ∀ st, b.code[q - 1]? = some st →
    (∀ c a, st ≠ .enter c a) ∧ (∀ i, .slot i ∈ Stmt.operands st → i - 1 ≠ k) ∧
      ∀ r ∈ Stmt.next q st, Stmt.slot? st = some k ∨ D r

namespace Dead

variable {b : CodeInfo} {k p : Nat} {st : Stmt}

theorem enter (h : Dead b k p) (hs : b.code[p - 1]? = some st) : ∀ c a, st ≠ .enter c a :=
  let ⟨_, hp, hD⟩ := h
  (hD p hp st hs).1

theorem unread (h : Dead b k p) (hs : b.code[p - 1]? = some st) : ∀ i, .slot i ∈ Stmt.operands st → i - 1 ≠ k :=
  let ⟨_, hp, hD⟩ := h
  (hD p hp st hs).2.1

theorem next (h : Dead b k p) (hs : b.code[p - 1]? = some st) {r : Nat} (hr : r ∈ Stmt.next p st) :
    Stmt.slot? st = some k ∨ Dead b k r :=
  let ⟨D, hp, hD⟩ := h
  ((hD p hp st hs).2.2 r hr).imp_right fun hr => ⟨D, hr, hD⟩

end Dead

/-! ## Finding and checking dead slots -/

/-- The keys of the slots among the operands, as a set of bits. -/
def slotBits (as : List Arg) : Nat := as.foldr (fun a m => match a with | .slot i => 2 ^ (i - 1) ||| m | _ => m) 0

theorem slotBits_of_mem {as : List Arg} {i : Nat} (h : .slot i ∈ as) : (slotBits as).testBit (i - 1) = true := by
  induction as with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [slotBits, Nat.testBit_two_pow_self]
    · have := ih h
      simp only [slotBits, List.foldr_cons] at this ⊢
      split <;> simp [this]

def Stmt.assigned (st : Stmt) : Nat := match Stmt.slot? st with | some k => 2 ^ k | none => 0

/-- The dead slots at statement `p`, from a table for `n` statements and `w` slots. -/
def deadAt (w n table p : Nat) : Nat := if Nat.ble 1 p && Nat.ble p n then (table >>> (p * w)) % 2 ^ w else 0

/-- Everything about statement `p` that `deadTable` needs: the slots that it reads, those that it replaces, and up to two
statements that can follow, in 64 bits each. -/
def slotUse (b : CodeInfo) (p : Nat) : Nat := match b.code[p - 1]? with
  | some (.enter ..) => 2 ^ 64 - 1
  | some st =>
    let next := Stmt.next p st
    slotBits (Stmt.operands st) + 2 ^ 64 * (Stmt.assigned st + 2 ^ 64 * (next.headD 0 + 2 ^ 64 * next.getLastD 0))
  | none => 0

def slotUses (b : CodeInfo) (n : Nat) : Nat := (List.range n).foldr (fun i rest => slotUse b (i + 1) + 2 ^ 256 * rest) 0

/-- The largest table that `checked` accepts. -/
def deadTable (w n uses : Nat) : Nat := Id.run do
  let part (p i : Nat) := (uses >>> (256 * (p - 1) + 64 * i)) % 2 ^ 64
  let all := 2 ^ w - 1
  let mut dead := Array.replicate (n + 1) all
  let mut changed := true
  while changed do
    changed := false
    for i in [0:n] do
      let p := n - i
      let (reads, assigned) := (part p 0, part p 1)
      let mut now := dead[p]!
      for next in [part p 2, part p 3] do
        if next != 0 then now := now &&& (dead.getD next 0 ||| assigned)
      now := now ^^^ (now &&& reads)
      if now != dead[p]! then
        dead := dead.set! p now
        changed := true
  return dead.foldr (fun m table => m + 2 ^ w * table) 0

def checked (b : CodeInfo) (w n table : Nat) : Bool := (List.range n).all fun i =>
  let here := deadAt w n table (i + 1)
  here == 0 || match b.code[i]? with
    | none => true
    | some (.enter ..) => false
    | some st => here &&& slotBits (Stmt.operands st) == 0 &&
        (Stmt.next (i + 1) st).all fun q => here &&& (deadAt w n table q ||| Stmt.assigned st) == here

theorem dead_of_checked {b : CodeInfo} {w n table k p : Nat} (h : checked b w n table = true)
    (hp : (deadAt w n table p).testBit k = true) : Dead b k p := by
  refine ⟨fun q => (deadAt w n table q).testBit k = true, hp, fun q hq st hs => ?_⟩
  have hq : (deadAt w n table q).testBit k = true := hq
  have inside : 1 ≤ q ∧ q ≤ n := by
    unfold deadAt at hq
    split at hq
    · rename_i hb; simpa using hb
    · simp at hq
  have hc := List.all_eq_true.mp h (q - 1) (by simp; omega)
  simp only [Nat.sub_add_cancel inside.1, hs] at hc
  have pos : (deadAt w n table q == 0) = false := by
    apply beq_false_of_ne; intro h0; rw [h0] at hq; simp at hq
  rw [pos, Bool.false_or] at hc
  split at hc
  · contradiction
  · contradiction
  · rename_i st' ne heq
    cases heq
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    refine ⟨fun c a he => ne c a (by rw [he]), fun i hi hk => ?_, fun r hr => ?_⟩
    · have h1 := congrArg (·.testBit k) hc.1
      simp only [Nat.testBit_and, hq, Bool.true_and, Nat.zero_testBit] at h1
      have h2 := slotBits_of_mem hi
      rw [hk, h1] at h2
      contradiction
    · have h1 := congrArg (·.testBit k) (beq_iff_eq.mp (hc.2 r hr))
      simp only [Nat.testBit_and, Nat.testBit_or, hq, Bool.true_and, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · exact .inr h1
      · left
        unfold Stmt.assigned at h1
        split at h1
        · rename_i j hj
          rw [hj, Nat.testBit_two_pow] at *
          simpa using h1
        · simp at h1

/-! ## Dropping values -/

/-- A branch of a trie, empty if nothing is in it: one set of values has one form. -/
def _root_.J2L.IdMap.join : Option α → IdMap α → IdMap α → IdMap α
  | none, .empty, .empty => .empty
  | here, zero, one => .node here zero one

/-- `t` without the keys for which `dead` holds. -/
def _root_.J2L.IdMap.without (dead : Nat → Bool) : IdMap α → IdMap α
  | .empty => .empty
  | .node here zero one => .join (if dead 0 then none else here)
      (zero.without fun k => dead (2 * k)) (one.without fun k => dead (2 * k + 1))

theorem _root_.J2L.IdMap.get?_join (here : Option α) (zero one : IdMap α) (k : Nat) :
    (IdMap.join here zero one).get? k = (IdMap.node here zero one).get? k := by
  unfold IdMap.join
  split
  · simp only [IdMap.get?]; split <;> rfl
  · rfl

theorem _root_.J2L.IdMap.get?_without (t : IdMap α) (dead : Nat → Bool) (k : Nat) :
    (t.without dead).get? k = if dead k then none else t.get? k := by
  induction t generalizing dead k with
  | empty => simp [IdMap.without, IdMap.get?]
  | node here zero one ih₀ ih₁ =>
    rw [IdMap.without, IdMap.get?_join]
    simp only [IdMap.get?, ih₀, ih₁]
    split
    · rename_i h; rw [Nat.eq_of_beq_eq_true h]
    · rename_i h
      have h : k % 2 = 0 := Nat.eq_of_beq_eq_true h
      have : 2 * Nat.div k 2 = k := by show 2 * (k / 2) = k; omega
      rw [this]
    · rename_i h
      have h : ¬ k % 2 = 0 := Nat.ne_of_beq_eq_false h
      have : 2 * Nat.div k 2 + 1 = k := by show 2 * (k / 2) + 1 = k; omega
      rw [this]

/-- Two maps that agree on a key still do after the same change of both, and agree on the key that changed. -/
theorem _root_.J2L.IdMap.get?_set_congr {a b : IdMap α} {j k : Nat} (v : Option α) (h : j = k ∨ a.get? j = b.get? j) :
    (a.set k v).get? j = (b.set k v).get? j := by
  suffices ∀ n (a b : IdMap α) j k, k < n → (j = k ∨ a.get? j = b.get? j) →
      (IdMap.setBits n a k v).get? j = (IdMap.setBits n b k v).get? j from this _ a b j k (Nat.lt_succ_self k) h
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro a b j k hk h
    have node (t : IdMap α) : ∃ h z o, t.get? j = (IdMap.node h z o).get? j ∧
        IdMap.setBits (n + 1) t k v = IdMap.setBits (n + 1) (.node h z o) k v := by
      cases t with
      | empty => exact ⟨none, .empty, .empty, by simp only [IdMap.get?]; split <;> rfl, rfl⟩
      | node h z o => exact ⟨h, z, o, rfl, rfl⟩
    obtain ⟨ha, za, oa, ga, ea⟩ := node a
    obtain ⟨hb, zb, ob, gb, eb⟩ := node b
    rw [ga, gb] at h
    rw [ea, eb]
    simp only [IdMap.setBits]
    have half (k0 : Nat.beq k 0 = false) : Nat.div k 2 < n := by
      have := Nat.ne_of_beq_eq_false k0
      show k / 2 < n
      omega
    cases k0 : Nat.beq k 0 <;> cases j0 : Nat.beq j 0 <;> cases k2 : Nat.beq (Nat.mod k 2) 0 <;>
      cases j2 : Nat.beq (Nat.mod j 2) 0 <;> simp only [IdMap.get?, j0, j2] at h ⊢ <;>
      first
      | rfl
      | exact ih _ _ _ _ (half k0) (h.imp (congrArg (Nat.div · 2)) id)
      | exact h.resolve_left fun e => by subst e; simp_all

end J2L.Import
