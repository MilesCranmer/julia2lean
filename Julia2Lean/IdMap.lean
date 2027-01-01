/-!
# Maps from natural-number ids

`IdMap α` is a finite map from `Nat` keys, stored as a binary trie on the key's
bits, least significant bit first. Generated worlds and execution frames use it
for every table indexed by an id: type names, methods, globals, symbols,
statements, SSA values and slots.

The reason is Lean's kernel. `decide` evaluates by reduction, and reducing
`List.get` or `Array.get?` takes one step per element skipped; at the sizes of a
generated world (thousands of methods) those walks made kernel checks run out of
memory. A trie lookup takes about `log₂ key` steps, and each step uses only the
kernel's accelerated `Nat.beq`, `Nat.mod` and `Nat.div` on literals.

Key `0` is stored at the root. A key `k > 0` is stored in the `zero` subtree
under key `k / 2` when `k` is even and in the `one` subtree under key `k / 2`
when `k` is odd, so every key has exactly one position.
-/

namespace J2L

inductive IdMap (α : Type) where
  | empty
  | node (here : Option α) (zero one : IdMap α)
  deriving Inhabited

namespace IdMap

variable {α : Type}

def get? : IdMap α → Nat → Option α
  | .empty, _ => none
  | .node here zero one, k =>
    match Nat.beq k 0, Nat.beq (Nat.mod k 2) 0 with
    | true, _ => here
    | false, true => zero.get? (Nat.div k 2)
    | false, false => one.get? (Nat.div k 2)

/-- Store `v` at key `k` (`none` removes the key). `bits` bounds the recursion
depth; `set` passes `k + 1`, which exceeds the number of bits of `k`. -/
def setBits : Nat → IdMap α → Nat → Option α → IdMap α
  | 0, t, _, _ => t
  | bits+1, t, k, v =>
    let (here, zero, one) := match t with
      | .empty => (none, IdMap.empty, IdMap.empty)
      | .node h z o => (h, z, o)
    match Nat.beq k 0, Nat.beq (Nat.mod k 2) 0 with
    | true, _ => .node v zero one
    | false, true => .node here (setBits bits zero (Nat.div k 2) v) one
    | false, false => .node here zero (setBits bits one (Nat.div k 2) v)

def set (t : IdMap α) (k : Nat) (v : Option α) : IdMap α := setBits (k + 1) t k v

def insert (t : IdMap α) (k : Nat) (v : α) : IdMap α := t.set k (some v)

/-- Key `i` holds the `i`-th element (0-based). -/
def ofList (xs : List α) : IdMap α :=
  (xs.foldl (fun (m, i) x => (m.insert i x, i + 1)) (IdMap.empty, 0)).1

def size : IdMap α → Nat
  | .empty => 0
  | .node here zero one => Nat.add (Nat.add (if here.isSome then 1 else 0) zero.size) one.size

/-- For a map with the keys `0, 1, ..., n`, `2 ^ depth` is larger than `n`. Unlike `size`, it needs only one path. -/
def depth : IdMap α → Nat
  | .empty => 0
  | .node _ zero _ => Nat.succ zero.depth

/-- The entry with the smallest key whose value satisfies `p`. -/
def findEntry? (p : α → Bool) (t : IdMap α) : Option (Nat × α) :=
  go 0 1 t
where
  earlier : Option (Nat × α) → Option (Nat × α) → Option (Nat × α)
    | some a, some b => if Nat.ble a.1 b.1 then some a else some b
    | some a, none => some a
    | none, b => b
  /-- The node's own key `base` is the smallest key in its subtree. -/
  go (base scale : Nat) : IdMap α → Option (Nat × α)
    | .empty => none
    | .node here zero one =>
      match here with
      | some v => if p v then some (base, v) else
          earlier (go base (2 * scale) zero) (go (base + scale) (2 * scale) one)
      | none => earlier (go base (2 * scale) zero) (go (base + scale) (2 * scale) one)

def findKey? (p : α → Bool) (t : IdMap α) : Option Nat := (t.findEntry? p).map (·.1)

instance : GetElem? (IdMap α) Nat α (fun t k => (t.get? k).isSome) where
  getElem t k h := (t.get? k).get h
  getElem? t k := t.get? k

end IdMap

end J2L
