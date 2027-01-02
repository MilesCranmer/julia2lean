import Julia2Lean.Import.Ssa

/-!
# Putting a method's objects in its caller's heap

`to` lists the addresses in `big` of the objects that the method starts with.
The method's later allocations follow `big` in allocation order. For example,
when a vector at 0 replaces its memory at 1 by a new one at 2, the next loop
pass can start with two objects again, using `to := #[0, 2]`. The caller keeps
object 1, even if a different frame still has a reference to it.
-/

namespace J2L

def IdMap.map {α β : Type} (f : α → β) : IdMap α → IdMap β
  | .empty => .empty
  | .node x l r => .node (x.map f) (l.map f) (r.map f)

def Allocation.move (f : Nat → Nat) : Allocation → Allocation
  | .object a => .object (f a)
  | x => x

mutual
  def Val.move (f : Nat → Nat) (v : Val) : Val :=
    match v with
    | .obj a => .obj (f a)
    | .pointer t a i => .pointer t (a.move f) i
    | .struct_ t vs => .struct_ t (moveList f vs)
    | .svec vs => .svec (moveList f vs)
    | x => x
  termination_by structural v

  def Val.moveList (f : Nat → Nat) (vs : List Val) : List Val :=
    match vs with
    | [] => []
    | x :: xs => x.move f :: moveList f xs
  termination_by structural vs
end

@[simp] theorem Val.moveList_eq_map (f : Nat → Nat) (xs : List Val) :
    Val.moveList f xs = xs.map (Val.move f) := by
  induction xs <;> simp [Val.moveList, *]

def Cells.move (f : Nat → Nat) (c : Cells) : Cells :=
  { c with refs := c.refs.map (Val.move f), addresses := c.addresses.map fun (a, i) => (a.move f, i) }

def MemoryData.move (f : Nat → Nat) (m : MemoryData) : MemoryData :=
  { m with cells := m.cells.move f, owner := m.owner.map f }

def HeapObject.move (f : Nat → Nat) (o : HeapObject) : HeapObject :=
  { o with fields := o.fields.map (Option.map (Val.move f)), memory := o.memory.map (MemoryData.move f) }

structure Placement where
  big : Heap
  to : Array Nat

namespace Placement

def n (p : Placement) : Nat := p.to.size

def addr (p : Placement) (a : Nat) : Nat :=
  if h : a < p.n then p.to[a] else p.big.size + (a - p.n)

def heap (p : Placement) (h : Heap) : Heap :=
  p.big.mapIdx (fun b original =>
    let i := p.to.idxOf b
    if i < p.n then ((h[i]?).map (HeapObject.move p.addr)).getD original else original) ++
  (h.extract p.n h.size).map (HeapObject.move p.addr)

/-- The inverse lookup checks injectivity without a search over an infinite domain. -/
structure Good (p : Placement) (w : World) : Prop where
  inside : ∀ i, i < p.n → p.addr i < p.big.size
  inverse : ∀ i, i < p.n → p.to.idxOf (p.addr i) = i
  session : ∀ i, i < w.heap.length → p.addr i = i

def Fixes (p : Placement) (E : Array Nat) : Prop := ∀ i ∈ E, p.addr i = i

def check (p : Placement) (w : World) : Bool :=
  (List.range p.n).all (fun i => p.addr i < p.big.size && p.to.idxOf (p.addr i) == i) &&
  (List.range w.heap.length).all (fun i => p.addr i == i)

theorem good_of_check {p : Placement} {w : World} (h : p.check w = true) : p.Good w := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨fun i hi => (h.1 i hi).1, fun i hi => (h.1 i hi).2, h.2⟩

theorem fixes_of_check {p : Placement} {E : Array Nat} (h : E.toList.all (fun i => p.addr i == i) = true) : p.Fixes E := by
  intro i hi
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (by simpa using hi))

end Placement

def Arg.move (f : Nat → Nat) : Arg → Arg
  | .lit v => .lit (v.move f)
  | a => a

def Rhs.move (f : Nat → Nat) : Rhs → Rhs
  | .arg a => .arg (a.move f)
  | .call a xs => .call (a.move f) (xs.map (Arg.move f))
  | .new_ a xs => .new_ (a.move f) (xs.map (Arg.move f))
  | .splatnew a b => .splatnew (a.move f) (b.move f)
  | .foreigncall name lib ret xs => .foreigncall name lib ret (xs.map (Arg.move f))
  | .gcPreserveBegin xs => .gcPreserveBegin (xs.map (Arg.move f))
  | .gcPreserveEnd a => .gcPreserveEnd (a.move f)
  | .copyast a => .copyast (a.move f)
  | r => r

def Stmt.move (f : Nat → Nat) : Stmt → Stmt
  | .eval r => .eval (r.move f)
  | .assign i r => .assign i (r.move f)
  | .gotoIfNot a i => .gotoIfNot (a.move f) i
  | .ret a => .ret (a.move f)
  | .enter i a => .enter i (a.map (Arg.move f))
  | .leave xs => .leave (xs.map (Arg.move f))
  | .popException a => .popException (a.move f)
  | s => s

def CodeInfo.move (f : Nat → Nat) (b : CodeInfo) : CodeInfo := { b with code := b.code.map (Stmt.move f) }

def FrameCode.move (f : Nat → Nat) : FrameCode → FrameCode
  | .splat i g pre x xs => .splat (i.move f) (g.move f) (pre.move f) (x.move f) (xs.map (Val.move f))
  | c => c

def Handler.move (f : Nat → Nat) (h : Handler) : Handler := { h with savedScope := h.savedScope.move f }

def Frame.move (f : Nat → Nat) (fr : Frame) : Frame :=
  { fr with body := fr.body.move f, code := fr.code.move f, ssa := fr.ssa.map (Val.move f),
            slots := fr.slots.map (Val.move f), staticParams := fr.staticParams.map (Val.move f),
            handlers := fr.handlers.map (Handler.move f) }

def Outcome.move (f : Nat → Nat) : Outcome → Outcome
  | .returned v => .returned (v.move f)
  | .threw e => .threw (e.move f)
  | o => o

def Control.move (f : Nat → Nat) : Control → Control
  | .call g vs => .call (g.move f) (vs.map (Val.move f))
  | .returning v => .returning (v.move f)
  | .unwinding e => .unwinding (e.move f)
  | .finished o => .finished (o.move f)
  | .running => .running

def moveBindings (f : Nat → Nat) (bs : List (Nat × Nat)) := bs.map fun (g, a) => (g, f a)

def State.place (s : State) (p : Placement) (rest : List Frame) : State :=
  { s with heap := p.heap s.heap, frames := s.frames.map (Frame.move p.addr) ++ rest,
           exceptions := s.exceptions.map (Val.move p.addr), scope := s.scope.move p.addr,
           control := s.control.move p.addr, bindings := moveBindings p.addr s.bindings }

def Result.move {α β : Type} (f : Nat → Nat) (g : α → β) : Result α → Result β
  | .ok x => .ok (g x)
  | .thrown e => .thrown (e.move f)
  | .gap m => .gap m
  | .ub m => .ub m

def BuiltinAction.heap : BuiltinAction → Heap
  | .value _ h | .call _ _ h | .foreign _ h _ => h

def BuiltinAction.place (p : Placement) : BuiltinAction → BuiltinAction
  | .value v h => .value (v.move p.addr) (p.heap h)
  | .call f xs h => .call (f.move p.addr) (xs.map (Val.move p.addr)) (p.heap h)
  | .foreign v h b => .foreign (v.move p.addr) (p.heap h) (moveBindings p.addr b)

structure Config.Plain (cfg : Config) : Prop where
  localOnly : cfg.localOnly = true
  addressChoice : cfg.addressChoice = none
  addressEquality : cfg.addressEquality = none
  uninitializedByte : cfg.uninitializedByte = none
  fuse : ∀ n site, cfg.fusedMuladd.map (· n site) = cfg.fusedMuladd.map (· n [])

theorem Config.Plain.forCall {cfg : Config} (h : cfg.Plain) (op : Builtin) (n : Nat) : (cfg.forCall op n).Plain := by
  unfold Config.forCall
  split
  · exact { h with }
  · exact h

/-- Existing exceptions move with the state. A caller with a separate exception
stack must first return to the exception depth at which the call started. -/
def State.Plain (s : State) : Prop := s.config.Plain

/-- The resource limit is an observable outcome of a method summary. -/
def State.IsGap (s : State) : Prop := ∃ msg, s.control = .finished (.gap msg) ∧ msg ≠ outOfMemoryGap

def State.Active (s : State) : Prop :=
  s.frames ≠ [] ∨ (∃ f xs, s.control = .call f xs) ∨ ∃ o, s.control = .finished o

end J2L
