import PackageBuild
import PackageFunctions

/-! # Every tree exists

The theorems about functions assume a heap that holds the tree. Here the package's constructors
make one for every tree of up to about 700000 nodes, starting from the session's own heap. The
model's address space ends at `2 ^ 21` objects, and a constructor makes up to three. -/

open J2L

namespace Tree

/-- The number of nodes. -/
def size : Tree → Nat
  | const _ | var _ => 1
  | unary _ l => 1 + l.size
  | binary _ l r => 1 + l.size + r.size

/-- `Made heap t heap' a`: from `heap`, calls of the package's constructors, arguments first,
return the tree `t` at address `a` and leave `heap'`. -/
inductive Made : Heap → Tree → Heap → Nat → Prop
  | const {h h' a x} : CallReturns Package.world Package.constant [number x] h (.obj a) h' → Made h (.const x) h' a
  | var {h h' a i} : CallReturns Package.world Package.variable [number i] h (.obj a) h' → Made h (.var i) h' a
  | unary {h h₁ h' a b op l} : Made h l h₁ a →
      CallReturns Package.world Package.unary [number op, .obj a] h₁ (.obj b) h' → Made h (.unary op l) h' b
  | binary {h h₁ h₂ h' a b c op l r} : Made h l h₁ a → Made h₁ r h₂ b →
      CallReturns Package.world Package.binary [number op, .obj a, .obj b] h₂ (.obj c) h' → Made h (.binary op l r) h' c

theorem made (t : Tree) : ∀ heap, heap.Tidy Package.world → heap.size + 3 * t.size < 2 ^ 21 → ∃ heap' a,
    Made heap t heap' a ∧ heap.Grown Package.world heap' ∧ heap'.size ≤ heap.size + 3 * t.size ∧ At heap' a t := by
  induction t with
  | const x =>
    intro h ht hs
    simp only [size] at hs ⊢
    obtain ⟨h', a, c, ⟨g, s⟩, m⟩ := Build.const.agrees x h ht (by omega) (number x) ⟨rfl, J2L.Import.read64_toBits x⟩
    exact ⟨h', a, .const c, g, s, m⟩
  | var i =>
    intro h ht hs
    simp only [size] at hs ⊢
    obtain ⟨h', a, c, ⟨g, s⟩, m⟩ := Build.var.agrees i h ht (by omega)
    exact ⟨h', a, .var c, g, s, m⟩
  | unary op l ih =>
    intro h ht hs
    simp only [size] at hs ⊢
    obtain ⟨h₁, a, c₁, g₁, s₁, m₁⟩ := ih h ht (by omega)
    obtain ⟨h', b, c, ⟨g, s⟩, m⟩ := Build.unary.agrees op l h₁ a m₁ (g₁.tidy ht) (by omega)
    exact ⟨h', b, .unary c₁ c, g₁.trans g, by omega, m⟩
  | binary op l r ihl ihr =>
    intro h ht hs
    simp only [size] at hs ⊢
    obtain ⟨h₁, a, c₁, g₁, s₁, m₁⟩ := ihl h ht (by omega)
    obtain ⟨h₂, b, c₂, g₂, s₂, m₂⟩ := ihr h₁ (g₁.tidy ht) (by omega)
    obtain ⟨h', c, k, ⟨g, s⟩, m⟩ := Build.binary.agrees op l r h₂ a b (At.mono h₁ h₂ g₂.kept a l m₁) m₂
      ((g₁.trans g₂).tidy ht) (by omega)
    exact ⟨h', c, .binary c₁ c₂ k, (g₁.trans g₂).trans g, by omega, m⟩

/-- The heap that every recorded session starts with is tidy and has at most 3 objects. -/
theorem session : ∃ heap, initialHeap Package.world = .ok heap ∧ heap.Tidy Package.world ∧ heap.size ≤ 3 :=
  session_heap (n := 3) (by decide)

/-- Start from the session's heap and build any tree of up to 699000 nodes with the package's own
constructors: the heap satisfies everything that the theorems about functions assume. -/
theorem built (t : Tree) (h : t.size ≤ 699000) : ∃ session heap a, initialHeap Package.world = .ok session ∧
    Made session t heap a ∧ At heap a t ∧ heap.Tidy Package.world ∧ heap.size + 4 < 2 ^ 21 := by
  obtain ⟨session, hi, ht, hs⟩ := Tree.session
  obtain ⟨heap, a, made, grown, size, layout⟩ := made t session ht (by omega)
  exact ⟨session, heap, a, hi, made, layout, grown.tidy ht, by omega⟩

/-- Called on a tree that the package itself built from the session's heap, the interpreter ends and
returns `x`. -/
def Computes (f : Val) (t : Tree) (x : Val) : Prop :=
  ∃ session heap a, initialHeap Package.world = .ok session ∧ Made session t heap a ∧
    ∃ enough, ∀ fuel, enough ≤ fuel → (runOn Package.world heap fuel f [.obj a]).outcome = .returned x

end Tree

open Tree (Computes number)

theorem nodes_from_scratch (t : Tree) (h : t.size ≤ 699000) : Computes Package.nodes t (number (nodes t)) := by
  obtain ⟨session, heap, a, hi, made, layout, tidy, room⟩ := t.built h
  obtain ⟨_, ⟨enough, run⟩, _⟩ := nodes.runs t heap a layout tidy room
  exact ⟨session, heap, a, hi, made, enough, fun fuel hf => (run fuel hf).1⟩

theorem depth_from_scratch (t : Tree) (h : t.size ≤ 699000) : Computes Package.depth t (number (depth t)) := by
  obtain ⟨session, heap, a, hi, made, layout, tidy, room⟩ := t.built h
  obtain ⟨_, ⟨enough, run⟩, _⟩ := depth.runs t heap a layout tidy room
  exact ⟨session, heap, a, hi, made, enough, fun fuel hf => (run fuel hf).1⟩

theorem constants_from_scratch (t : Tree) (h : t.size ≤ 699000) : Computes Package.constants t (number (constants t)) := by
  obtain ⟨session, heap, a, hi, made, layout, tidy, room⟩ := t.built h
  obtain ⟨_, ⟨enough, run⟩, _⟩ := constants.runs t heap a layout tidy room
  exact ⟨session, heap, a, hi, made, enough, fun fuel hf => (run fuel hf).1⟩

theorem hasconst_from_scratch (t : Tree) (h : t.size ≤ 699000) : Computes Package.hasconst t (number (hasconst t)) := by
  obtain ⟨session, heap, a, hi, made, layout, _, _⟩ := t.built h
  obtain ⟨enough, run⟩ := hasconst.runs t heap a layout
  exact ⟨session, heap, a, hi, made, enough, fun fuel hf => (run fuel hf).1⟩

theorem hasops_from_scratch (t : Tree) (h : t.size ≤ 699000) : Computes Package.hasops t (number (hasops t)) := by
  obtain ⟨session, heap, a, hi, made, layout, _, _⟩ := t.built h
  obtain ⟨enough, run⟩ := hasops.runs t heap a layout
  exact ⟨session, heap, a, hi, made, enough, fun fuel hf => (run fuel hf).1⟩

/-- `==` on two trees that the package built one after the other. -/
theorem same_from_scratch (s t : Tree) (h : s.size + t.size ≤ 699000) :
    ∃ session heap₁ heap a b, initialHeap Package.world = .ok session ∧ Tree.Made session s heap₁ a ∧ Tree.Made heap₁ t heap b ∧
      ∃ enough, ∀ fuel, enough ≤ fuel →
        (runOn Package.world heap fuel Package.same [.obj a, .obj b]).outcome = .returned (number (same s t)) := by
  obtain ⟨session, hi, ht, hs⟩ := Tree.session
  obtain ⟨heap₁, a, made₁, grown₁, size₁, layout₁⟩ := s.made session ht (by omega)
  obtain ⟨heap, b, made₂, grown₂, size₂, layout₂⟩ := t.made heap₁ (grown₁.tidy ht) (by omega)
  obtain ⟨enough, run⟩ := same.runs s t heap a b (Tree.At.mono heap₁ heap grown₂.kept a s layout₁) layout₂
  exact ⟨session, heap₁, heap, a, b, hi, made₁, made₂, enough, fun fuel hf => (run fuel hf).1⟩
