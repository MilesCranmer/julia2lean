import Laws
open J2L

/-! `degree` of a node says how many children it has. Any Julia code can set it to something else. Such an object is not
a value of the Lean type, so no law speaks about it. The import says so in a warning. -/

/-- One object has one list of fields. -/
private theorem same_fields {heap : Heap} {a b : Nat} {s t : JType} {xs ys : Array (Option Val)}
    (h : heap[a]? = some { ty := s, fields := xs }) (same : Val.obj a = Val.obj b)
    (h' : heap[b]? = some { ty := t, fields := ys }) : xs = ys := by
  cases same
  rw [h] at h'
  injection h' with h'
  injection h'

/-- A node whose `degree` is 1 and that has no child. -/
theorem no_child (heap : Heap) (a : Nat) (node number : JType) (constant val feature op : Option Val) (t : Node)
    (h : heap[a]? = some { ty := node, fields := #[some (.bits number 8 1), constant, val, feature, op, none] }) :
    ¬«Node{Float64, 2}».At heap (.obj a) t := by
  intro holds
  cases t with
  | degree0 =>
    obtain ⟨_, _, _, same, h', _⟩ := holds
    simpa [JuliaPrim.val] using same_fields h same h'
  | degree1 =>
    obtain ⟨_, _, _, _, _, same, h', _⟩ := holds
    simpa using same_fields h same h'
  | degree2 =>
    obtain ⟨_, _, _, _, same, h', _⟩ := holds
    simpa using same_fields h same h'

/-- A node whose `degree` is 3. -/
theorem three (heap : Heap) (a : Nat) (node number : JType) (constant val feature op children : Option Val) (t : Node)
    (h : heap[a]? = some { ty := node, fields := #[some (.bits number 8 3), constant, val, feature, op, children] }) :
    ¬«Node{Float64, 2}».At heap (.obj a) t := by
  intro holds
  cases t with
  | degree0 =>
    obtain ⟨_, _, _, same, h', _⟩ := holds
    simpa [JuliaPrim.val] using same_fields h same h'
  | degree1 =>
    obtain ⟨_, _, _, _, _, same, h', _⟩ := holds
    simpa [JuliaPrim.val] using same_fields h same h'
  | degree2 =>
    obtain ⟨_, _, _, _, same, h', _⟩ := holds
    simpa [JuliaPrim.val] using same_fields h same h'

/-- Every value of the Lean type is a node somewhere. -/
example (t : Node) : ∃ heap v, «Node{Float64, 2}».At heap v t := «Node{Float64, 2}».exists t
