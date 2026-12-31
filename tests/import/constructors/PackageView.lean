import Package.Names
import Julia2Lean.Import.View

/-! # The view of `Node{Float64,2}`

This is all that is written by hand about how DynamicExpressions stores a tree. -/

open J2L

noncomputable section

/-- The expression trees of DynamicExpressions with operators of up to two arguments. -/
inductive Tree where
  | const (val : Float)
  | var (feature : UInt16)
  | unary (op : UInt8) (l : Tree)
  | binary (op : UInt8) (l r : Tree)
  deriving Repr

namespace Tree

def number {α : Type} [JuliaPrim α] (x : α) : Val := JuliaPrim.val Package.world x
def float (x : BitVec 64) : Val := .bits (.dt Package.world.wk.float64 []) 64 x

/-- `Nullable(null, n)` -/
def slot (null : Bool) (n : Val) : Val := .struct_ Package.Nullable [number null, n]

def children (x y : Val) : Val :=
  .struct_ (.dt Package.world.wk.tuple [.ty Package.Nullable, .ty Package.Nullable]) [x, y]

/-- A `Node`, by its fields in the order of the declaration. -/
def node (degree constant val feature op children : Option Val) : HeapObject :=
  { ty := Package.Node, fields := #[degree, constant, val, feature, op, children] }

/-- `n` is a reference to the root of the tree. A field that the tree does not determine can hold
anything. -/
def At (heap : Heap) (n : Val) : Tree → Prop
  | .const x => ∃ a bits feature op children, n = .obj a ∧
      heap[a]? = some (node (number (0 : UInt8)) (number true) (float bits) feature op children) ∧
      JuliaPrim.represents Package.world x (float bits)
  | .var i => ∃ a val op children, n = .obj a ∧
      heap[a]? = some (node (number (0 : UInt8)) (number false) val (number i) op children)
  | .unary op l => ∃ a b constant val feature, n = .obj a ∧
      heap[a]? = some (node (number (1 : UInt8)) constant val feature (number op) (children (slot false b) (slot true n))) ∧
      At heap b l
  | .binary op l r => ∃ a b c constant val feature, n = .obj a ∧
      heap[a]? = some (node (number (2 : UInt8)) constant val feature (number op) (children (slot false b) (slot false c))) ∧
      At heap b l ∧ At heap c r

end Tree

julia_view Tree.At
