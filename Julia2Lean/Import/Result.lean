import Julia2Lean.Import.Data
import Julia2Lean.Import.PlaceData
import Julia2Lean.Import.PlaceLocalMemory
import Julia2Lean.Import.Does
import Julia2Lean.Import.WhileLoop

/-!
# What `f.agrees` says

An imported function returns a plain value (`JuliaType`), `Except JuliaError α` when the Julia method can
throw or a result is undefined, and `Option` of either when it may never return. `Agrees` ties each
defined result to the interpreter.
-/

/-- An exception by its Julia type, or an undefined result. -/
inductive JuliaError where
  | ArgumentError | AssertionError | BoundsError | DimensionMismatch | DivideError | DomainError
  | ErrorException | InexactError | KeyError | MethodError | OverflowError | TypeError
  | UndefRefError | UndefVarError
  /-- Any other exception type, by its full name, such as `"Main.MyError"`. -/
  | other (name : String)
  /-- The agreement theorem makes no claim about this input. -/
  | undefined
  deriving DecidableEq, Repr, Inhabited

/-! `refute` and `decide` compare results. -/
deriving instance DecidableEq for Except

/-- The full name of the Julia exception type, or `"undefined"` for an undefined result. -/
def JuliaError.typeName : JuliaError → String
  | .ArgumentError => "Core.ArgumentError"
  | .AssertionError => "Core.AssertionError"
  | .BoundsError => "Core.BoundsError"
  | .DimensionMismatch => "Base.DimensionMismatch"
  | .DivideError => "Core.DivideError"
  | .DomainError => "Core.DomainError"
  | .ErrorException => "Core.ErrorException"
  | .InexactError => "Core.InexactError"
  | .KeyError => "Base.KeyError"
  | .MethodError => "Core.MethodError"
  | .OverflowError => "Core.OverflowError"
  | .TypeError => "Core.TypeError"
  | .UndefRefError => "Core.UndefRefError"
  | .UndefVarError => "Core.UndefVarError"
  | .other name => name
  | .undefined => "undefined"

namespace J2L

/-- The full name of an immutable value's type. -/
def typeNameOf (w : World) : Val → Option String
  | .bits (.dt n _) _ _ | .struct_ (.dt n _) _ => (w.typenames[n]?).map (·.name)
  | _ => none

/-- A run threw the exception that `r` names, or, for `r = .ok x`, returned a value `v` such that
`means x v heap`. For `.error .undefined` there is no condition on the outcome or heap. -/
def EndsIn {R : Type} (w : World) (means : R → Val → Heap → Prop) (r : Except JuliaError R) (outcome : Outcome) (heap : Heap) : Prop :=
  match r with
  | .ok x => match outcome with
    | .returned v => means x v heap
    | _ => False
  | .error .undefined => True
  | .error error => ∃ x, outcome = .threw x ∧ typeNameOf w x = some error.typeName

theorem EndsIn.threw {R : Type} {w : World} {means : R → Val → Heap → Prop} {e : JuliaError} {v : Val} {heap : Heap}
    (h : typeNameOf w v = some e.typeName) : EndsIn w means (.error e) (.threw v) heap := by
  cases e <;> first | exact True.intro | exact ⟨v, rfl, h⟩

/-- What `f.agrees` says about a run of a function that returned `x`. -/
theorem EndsIn.returned {R : Type} {w : World} {means : R → Val → Heap → Prop} {x : R} {outcome : Outcome} {heap : Heap}
    (h : EndsIn w means (.ok x) outcome heap) : ∃ v, outcome = .returned v ∧ means x v heap := by
  cases outcome <;> first | exact ⟨_, rfl, h⟩ | cases h

/-- If `r` is defined, the interpreter ended with the value or the exception that `r` names. -/
def Ends {R : Type} (w : World) [JuliaType w R] (r : Except JuliaError R) (e : Import.End) : Prop :=
  EndsIn w (fun x v heap => JuliaType.represents w heap x v) r e.outcome e.heap

/-- Imports assume that Julia has enough memory. If the interpreter asks for more
than 2 TiB in one allocation, the agreement theorem makes no claim about the call.
Otherwise `some r` describes the outcome once enough steps have run, unless `r`
is `.error .undefined`. For `none`, no number of steps is enough. -/
def AgreesOn {R : Type} (w : World) (means : R → Val → Heap → Prop) (run : Nat → Outcome) (heap : Nat → Heap)
    (r : Option (Except JuliaError R)) : Prop :=
  match r with
  | some r => ∃ enough, ∀ fuel, enough ≤ fuel → EndsIn w means r (run fuel) (heap fuel)
  | none => ∀ fuel, run fuel = .outOfFuel

def Config.forImport (cfg : Config) : Config := { cfg with assumeMemory := true }

def Config.ordinary (cfg : Config) : Config := { cfg with assumeMemory := false }

/-- The call asks for more memory at once than the interpreter has, 2 TiB. -/
def RunsOutOfMemory (w : World) (cfg : Config) (f : Val) (args : List Val) : Prop :=
  ∃ fuel, callInWith w cfg.forImport fuel f args = .gap outOfMemoryGap

def AgreesFor {R : Type} (w : World) [JuliaType w R] (cfg : Config) (f : Val) (args : List Val)
    (r : Option (Except JuliaError R)) : Prop :=
  ¬RunsOutOfMemory w cfg f args →
    AgreesOn w (fun x v heap => JuliaType.represents w heap x v)
      (fun fuel => callInWith w cfg fuel f args) (fun fuel => (runCall w cfg fuel f args).heap) r

/-- Agreement holds for every magnitude the C library may return on each `memcmp` call. -/
def AgreesWith {R : Type} (w : World) [JuliaType w R] (cfg : Config) (f : Val) (args : List Val)
    (r : Option (Except JuliaError R)) : Prop :=
  ∀ sizes : MemcmpSizes, AgreesFor w { cfg with memcmpSizes := sizes } f args r

def Agrees {R : Type} (w : World) [JuliaType w R] (f : Val) (args : List Val) (r : Option (Except JuliaError R)) : Prop :=
  AgreesWith w (Config.forWorld w) f args r

/-- The result of the interpreter with the choices used for replay. -/
theorem Agrees.callIn {R : Type} {w : World} [JuliaType w R] {f : Val} {args : List Val} {r : Option (Except JuliaError R)}
    (h : Agrees w f args r) (enough : ¬RunsOutOfMemory w (Config.forWorld w) f args) :
    AgreesOn w (fun x v heap => JuliaType.represents w heap x v)
      (fun fuel => J2L.callIn w fuel f args) (fun fuel => (runCall w (Config.forWorld w) fuel f args).heap) r :=
  h none enough

/-! ### Calls whose arguments have objects

`f.agrees` then starts with the memory of the session and, right behind it, the objects of the arguments in their order
(`JuliaType.placed`). It says what the memory holds after the call. -/

/-- The objects of the session. -/
def sessionHeap (w : World) : Heap := match initialHeap w with
  | .ok heap => heap
  | _ => #[]

/-- The start of a call with `heap` in memory. -/
def startIn (w : World) (cfg : Config) (heap : Heap) (f : Val) (args : List Val) : State :=
  { startState w cfg f args with heap }

/-- The same start with `heap` in memory, without the function that builds the objects of the session. -/
def startWith (w : World) (cfg : Config) (heap : Heap) (f : Val) (args : List Val) : State :=
  { world := w, config := cfg, heap, scope := nothingVal w, control := .call f args, nextTVar := w.nextTVar, bindings := w.literalBindings }

theorem startState_session {w : World} {heap : Heap} (h : initialHeap w = .ok heap) (cfg : Config) (f : Val) (args : List Val) :
    run 0 (startState w cfg f args) = startWith w cfg heap f args := by
  simp [run, startState, h, startWith]

theorem startIn_session {w : World} {heap : Heap} (h : initialHeap w = .ok heap) (cfg : Config) (f : Val) (args : List Val)
    (change : Heap → Heap) : run 0 (startIn w cfg (change (sessionHeap w)) f args) = startWith w cfg (change heap) f args := by
  have session : sessionHeap w = heap := by simp [sessionHeap, h]
  simp [run, startIn, startState, h, session, startWith]

/-- The call starting with these objects asks for more than 2 TiB in a single allocation. -/
def RunsOutOfMemoryIn (w : World) (cfg : Config) (heap : Heap) (f : Val) (args : List Val) : Prop :=
  ∃ fuel, (run fuel (startIn w cfg.forImport heap f args)).outcome = .gap outOfMemoryGap

/-- For `some r` with `r` defined, the call `f args` with `heap` in memory ends as `r` says once the interpreter has enough fuel: it throws
that exception, or returns a value `v` and leaves a memory `after` such that `means x v after`, where `r = .ok x`.
For `none`, no amount of fuel is enough. -/
def AgreesInFor {R : Type} (w : World) (cfg : Config) (heap : Heap) (f : Val) (args : List Val)
    (r : Option (Except JuliaError R)) (means : R → Val → Heap → Prop) : Prop :=
  let last (fuel : Nat) := run fuel (startIn w cfg heap f args)
  ¬RunsOutOfMemoryIn w cfg heap f args →
    AgreesOn w means (fun fuel => (last fuel).outcome) (fun fuel => (last fuel).heap) r

/-- `AgreesInFor` for every magnitude of every `memcmp` result. -/
def AgreesIn {R : Type} (w : World) (cfg : Config) (heap : Heap) (f : Val) (args : List Val)
    (r : Option (Except JuliaError R)) (means : R → Val → Heap → Prop) : Prop :=
  ∀ sizes : MemcmpSizes, AgreesInFor w { cfg with memcmpSizes := sizes } heap f args r means

/-- The result and heap with the choices used for replay, starting with the objects of the arguments. -/
theorem AgreesIn.startIn {R : Type} {w : World} {heap : Heap} {f : Val} {args : List Val}
    {r : Option (Except JuliaError R)} {means : R → Val → Heap → Prop}
    (h : AgreesIn w (Config.forWorld w) heap f args r means)
    (enough : ¬RunsOutOfMemoryIn w (Config.forWorld w) heap f args) :
    let last (fuel : Nat) := run fuel (J2L.startIn w (Config.forWorld w) heap f args)
    AgreesOn w means (fun fuel => (last fuel).outcome) (fun fuel => (last fuel).heap) r :=
  h none enough

/-- A `muladd` at choice number `n` rounds once if `fused n`, and otherwise twice. -/
def Config.fusing (w : World) (fused : Nat → Bool) : Config :=
  { Config.forWorld w with fusedMuladd := some fun n _ => fused n }

/-- `cfg`, where pointers into two different allocations are equal if `same` says so. Julia may reuse the memory of an
object that is no longer needed. -/
def Config.sharing (cfg : Config) (same : Location → Location → Bool) : Config :=
  { cfg with addressEquality := some same }

/-- `cfg`, where Base's `string` returns the bytes `text method args` for numbers, `Bool`s, `Char`s, `String`s, `Symbol`s and
`nothing`. The text of an error message is such a string. -/
def Config.printing (cfg : Config) (text : Nat → List Val → List UInt8) : Config :=
  { cfg with text := some text }

namespace Import

abbrev NaNChoice := Option (Nat → Bool × Nat)

def withNaNs (w : World) (choice : NaNChoice) (negative : Bool) : Config :=
  { Config.forWorld w with nanChoice := choice, negativeDefaultNaN := negative }

/-- `withNaNs`, where `fused` and `sizes` use the same call counter and `same` compares pointers into
different allocations. Without `same`, a run stops at such a comparison. Without `text`, it runs the code that turns values
into text. -/
def withChoices (w : World) (choice : NaNChoice) (negative : Bool) (fused : Nat → Bool)
    (same : Option (Location → Location → Bool)) (text : Option (Nat → List Val → List UInt8)) (sizes : MemcmpSizes) : Config :=
  { withNaNs w choice negative with
    fusedMuladd := some fun n _ => fused n
    memcmpSizes := sizes
    addressEquality := same
    text, assumeMemory := true }

def neverSame (_ _ : Location) : Bool := false

def emptyText (_ : Nat) (_ : List Val) : List UInt8 := []

/-- Choices for the `muladd`s of a run: number `n`, counted from 0, rounds twice if `twice` has the bit `n`, or the bit
`n % period` for a pattern that repeats. The others round once. -/
def fusedBy (period twice n : Nat) : Bool := !twice.testBit (if period = 0 then n else n % period)

/-- The interpreter's own choice for each `muladd`. -/
def defaultFused (w : World) (n : Nat) : Bool := match (Config.forWorld w).fusedMuladd with
  | some fuse => fuse n []
  | none => false

/-- Every Julia bit pattern is an input, including every encoding of a NaN. -/
theorem allFloat64 (w : World) (P : Float → Val → Prop)
    (h : ∀ b : BitVec 64, P (read64 b) (.bits (.dt w.wk.float64 []) 64 b)) :
    ∀ x v, JuliaPrim.represents w x v → P x v := by
  intro x v hv
  change represents64 w x v at hv
  unfold represents64 at hv
  split at hv
  · rcases hv with ⟨rfl, rfl⟩; exact h _
  · contradiction

theorem allFloat32 (w : World) (P : Float32 → Val → Prop)
    (h : ∀ b : BitVec 32, P (read32 b) (.bits (.dt w.wk.float32 []) 32 b)) :
    ∀ x v, JuliaPrim.represents w x v → P x v := by
  intro x v hv
  change represents32 w x v at hv
  unfold represents32 at hv
  split at hv
  · rcases hv with ⟨rfl, rfl⟩; exact h _
  · contradiction

/-! ## Relating the machine's result to a readable one

`Same rel m v` compares what a run does, `m`, with a readable value `v`: both are `none`
(the run never ends), or `rel` relates what they hold. -/

def Same {Z T : Type} (rel : Z → T → Prop) (m : Option T) : Option Z → Prop
  | none => m = none
  | some z => ∃ t, m = some t ∧ rel z t

/-- Outside every loop, a readable result is compared with the outcome by `E`, which can use what the run found out. -/
def AtEnd {Z : Type} (E : Z → End → Prop) (z : Z) : Empty ⊕ End → Prop
  | .inr o => o.claim → E z o

/-- Inside a loop: `.inl` goes on with the next pass, where `π` forgets the variables the
readable loop does not need; `.inr` leaves the loop, and `rel` says what that means. -/
def InLoop {X Y Z T : Type} (π : X → Y) (rel : Z → T ⊕ End → Prop) : Y ⊕ Z → (X ⊕ T) ⊕ End → Prop
  | .inl y, .inl (.inl x) => π x = y
  | .inr z, .inl (.inr t) => rel z (.inl t)
  | .inr z, .inr o => rel z (.inr o)
  | _, _ => False

namespace Same
variable {Z T : Type} {rel : Z → T → Prop}

theorem of {z : Z} {t : T} (h : rel z t) : Same rel (some t) (some z) := ⟨t, rfl, h⟩

theorem ite {q q' : Prop} [Decidable q] [Decidable q'] {a b : Option T} {x y : Option Z} (hq : q ↔ q')
    (h₁ : q → Same rel a x) (h₂ : ¬q → Same rel b y) : Same rel (if q then a else b) (if q' then x else y) := by
  by_cases h : q
  · rw [ite_eq_left h, ite_eq_left (hq.mp h)]; exact h₁ h
  · rw [ite_eq_right h, ite_eq_right ((not_congr hq).mp h)]; exact h₂ h

/-- Both sides give the same result, so `q` does not matter. -/
theorem either {q : Prop} [Decidable q] {a b : Option T} {x : Option Z} (h₁ : Same rel a x) (h₂ : Same rel b x) :
    Same rel (if q then a else b) x := by
  split <;> assumption

/-- `ite` when both sides end. -/
theorem ite_some {q q' : Prop} [Decidable q] [Decidable q'] {a b : Option T} {x y : Z} (hq : q ↔ q')
    (h₁ : q → Same rel a (some x)) (h₂ : ¬q → Same rel b (some y)) :
    Same rel (if q then a else b) (some (if q' then x else y)) := by
  by_cases h : q
  · rw [ite_eq_left h, ite_eq_left (hq.mp h)]; exact h₁ h
  · rw [ite_eq_right h, ite_eq_right ((not_congr hq).mp h)]; exact h₂ h

theorem loop {X Y Z T : Type} {rel : Z → T ⊕ End → Prop} (π : X → Y) (body : X → Option ((X ⊕ T) ⊕ End))
    (step : Y → Y ⊕ Z) (h : ∀ x, Same (InLoop π rel) (body x) (some (step (π x)))) (x : X) {y : Y} (hy : π x = y) :
    Same rel (Import.loop body x) (whileLoop step y) := by
  subst hy
  have to : ∀ x r, Import.loop body x = some r → ∃ z, whileLoop step (π x) = some z ∧ rel z r := by
    apply Import.loop.partial_correctness
    intro rec ih x r hr
    obtain ⟨t, hb, ht⟩ := h x
    rw [whileLoop]
    rw [hb] at hr
    match hs : step (π x), t, ht with
    | .inl y, .inl (.inl x'), ht => cases ht; exact ih x' r hr
    | .inr z, .inl (.inr t), ht => cases hr; exact ⟨z, rfl, ht⟩
    | .inr z, .inr o, ht => cases hr; exact ⟨z, rfl, ht⟩
  have back : ∀ y z, whileLoop step y = some z → ∀ x, π x = y → ∃ r, Import.loop body x = some r := by
    apply whileLoop.partial_correctness
    intro rec ih y z hz x hπ
    subst hπ
    obtain ⟨t, hb, ht⟩ := h x
    rw [Import.loop, hb]
    match hs : step (π x), t, ht with
    | .inl y, .inl (.inl x'), ht => rw [hs] at hz; exact ih y z hz x' ht
    | .inr z, .inl (.inr t), ht => exact ⟨_, rfl⟩
    | .inr z, .inr o, ht => exact ⟨_, rfl⟩
  cases hl : Import.loop body x with
  | some r =>
    obtain ⟨z, hz, hr⟩ := to x r hl
    rw [hz]; exact ⟨r, rfl, hr⟩
  | none =>
    cases hw : whileLoop step (π x) with
    | none => rfl
    | some z => obtain ⟨r, hr⟩ := back _ z hw x rfl; rw [hl] at hr; cases hr

/-- `loop` for a loop that contains loops. -/
theorem loop? {X Y Z T : Type} {rel : Z → T ⊕ End → Prop} (π : X → Y) (body : X → Option ((X ⊕ T) ⊕ End))
    (step : Y → Option (Y ⊕ Z)) (h : ∀ x, Same (InLoop π rel) (body x) (step (π x))) (x : X) {y : Y} (hy : π x = y) :
    Same rel (Import.loop body x) (whileLoop? step y) := by
  subst hy
  have to : ∀ x r, Import.loop body x = some r → ∃ z, whileLoop? step (π x) = some z ∧ rel z r := by
    apply Import.loop.partial_correctness
    intro rec ih x r hr
    have hx := h x
    rw [whileLoop?]
    match hs : step (π x) with
    | none => rw [hs] at hx; rw [show body x = none from hx] at hr; cases hr
    | some s =>
      rw [hs] at hx
      obtain ⟨t, hb, ht⟩ := hx
      rw [hb] at hr
      match s, t, ht with
      | .inl y, .inl (.inl x'), ht => cases ht; exact ih x' r hr
      | .inr z, .inl (.inr t), ht => cases hr; exact ⟨z, rfl, ht⟩
      | .inr z, .inr o, ht => cases hr; exact ⟨z, rfl, ht⟩
  have back : ∀ y z, whileLoop? step y = some z → ∀ x, π x = y → ∃ r, Import.loop body x = some r := by
    apply whileLoop?.partial_correctness
    intro rec ih y z hz x hπ
    subst hπ
    have hx := h x
    match hs : step (π x) with
    | none => rw [hs] at hz; cases hz
    | some s =>
      rw [hs] at hx hz
      obtain ⟨t, hb, ht⟩ := hx
      rw [Import.loop, hb]
      match s, t, ht with
      | .inl y, .inl (.inl x'), ht => exact ih y z hz x' ht
      | .inr z, .inl (.inr t), ht => exact ⟨_, rfl⟩
      | .inr z, .inr o, ht => exact ⟨_, rfl⟩
  cases hl : Import.loop body x with
  | some r =>
    obtain ⟨z, hz, hr⟩ := to x r hl
    rw [hz]; exact ⟨r, rfl, hr⟩
  | none =>
    cases hw : whileLoop? step (π x) with
    | none => rfl
    | some z => obtain ⟨r, hr⟩ := back _ z hw x rfl; rw [hl] at hr; cases hr

end Same

/-- A loop's first pass, done separately, is part of the loop. -/
theorem whileLoop_first {X R : Type} (step : X → X ⊕ R) (x : X) {r : Option R}
    (h : (match step x with | .inl x' => whileLoop step x' | .inr r => some r) = r) : r = whileLoop step x := by
  rw [whileLoop]; exact h.symm

/-! ## From the machine to `Agrees` -/

theorem outcome_finished {s : State} {o : Outcome} (h : s.control = .finished o) : s.outcome = o := by
  simp [State.outcome, h]

theorem outcome_running {s : State} (h : ∀ o, s.control ≠ .finished o) : s.outcome = .outOfFuel := by
  unfold State.outcome; split
  · rename_i o ho; exact absurd ho (h o)
  · rfl

/-- A plain value is compared with an outcome as one that cannot be an exception. -/
def Returns {R : Type} (w : World) [JuliaType w R] (v : R) : End → Prop := Ends w (.ok v)

/-- `EndsIn` for the end of a run. -/
def LeavesIn {R : Type} (w : World) (means : R → Val → Heap → Prop) (r : Except JuliaError R) (e : End) : Prop :=
  EndsIn w means r e.outcome e.heap

/-- `LeavesIn` for a call that cannot throw. -/
def ReturnsIn {R : Type} (w : World) (means : R → Val → Heap → Prop) (x : R) : End → Prop := LeavesIn w means (.ok x)

/-- Moving a final heap may change addresses. Its values must still say the same
thing about the readable result and the arguments the caller can recognize. -/
def Preserved (w : World) (E : Array Nat) (P : Val → Heap → Prop) : Prop :=
  ∀ {p : Placement} {h : Heap} {v : Val}, p.Good w → p.Fixes E → p.n ≤ h.size →
    P v h → P (v.move p.addr) (p.heap h)

namespace Preserved
variable {w : World} {E : Array Nat}

theorem both {P Q : Val → Heap → Prop} (a : Preserved w E P) (b : Preserved w E Q) :
    Preserved w E (fun v h => P v h ∧ Q v h) :=
  fun hp hf hn h => ⟨a hp hf hn h.1, b hp hf hn h.2⟩

theorem same {v : Val} (fix : ∀ p : Placement, p.Fixes E → v.move p.addr = v) :
    Preserved w E (fun u _ => u = v) := by
  intro p h u _ hf _ he
  subst u
  exact fix p hf

theorem result {α : Type} [JuliaType w α] [Movable w α] (x : α) :
    Preserved w E (fun v h => JuliaType.represents w h x v) :=
  fun hp _ hn hv => Movable.represents hp hn hv

theorem contents {α : Type} [JuliaType w α] [Movable w α] (x : α) {v : Val}
    (fix : ∀ p : Placement, p.Fixes E → v.move p.addr = v) :
    Preserved w E (fun _ h => JuliaType.represents w h x v) := by
  intro p h _ hp hf hn hv
  simpa only [fix p hf] using Movable.represents hp hn hv

end Preserved

private theorem start_world (w : World) (cfg : Config) (f : Val) (args : List Val) : (startState w cfg f args).world = w := by
  unfold startState
  cases initialHeap w <;> rfl

section
variable {R : Type} {w : World} {f : Val} {args : List Val} {r : Option (Empty ⊕ End)} {cfg : Config}
  {means : R → Val → Heap → Prop} {heap : Heap} {E : Array Nat}

private theorem move_end {p : Placement} {o : Outcome} {v : Except JuliaError R}
    (stable : ∀ x, Preserved w E (means x)) (hp : p.Good w) (hf : p.Fixes E) (hn : p.n ≤ heap.size)
    (h : EndsIn w means v o heap) : EndsIn w means v (o.move p.addr) (p.heap heap) := by
  cases v with
  | ok x =>
    obtain ⟨v, rfl, hv⟩ := EndsIn.returned h
    exact stable x hp hf hn hv
  | error e =>
    have name (v : Val) : typeNameOf w (v.move p.addr) = typeNameOf w v := by
      cases v <;> try rfl
      rename_i ty _
      cases ty <;> rfl
    cases e <;> first | exact True.intro | (obtain ⟨v, rfl, hv⟩ := h; exact ⟨v.move p.addr, rfl, (name v).trans hv⟩)

theorem ends_undef {v : Except JuliaError R} (h : EndsIn w means v (.gap undef) heap) : v = .error .undefined := by
  cases v with
  | ok _ => cases h
  | error e => cases e <;> first | rfl | (obtain ⟨_, ho, _⟩ := h; cases ho)

/-- A run from `s` that never ends. -/
theorem never_ends {s : State} (h : Runs E noHeads s none)
    (enough : ∀ k, (run k s).outcome ≠ .gap outOfMemoryGap) (fuel : Nat) : (run fuel s).outcome = .outOfFuel :=
  outcome_running (h.never (fun k he => enough k (outcome_finished he)) fuel)

/-- A run from `s` ends as `v` says whenever `v` is defined. -/
theorem ends_in {s : State} {v : Except JuliaError R} (hw : s.world = w) (stable : ∀ x, Preserved w E (means x))
    (h : Runs E noHeads s r) (hr : Same (AtEnd (LeavesIn w means)) r (some v))
    (enough : ∀ k, (run k s).outcome ≠ .gap outOfMemoryGap) :
    ∃ enough, ∀ fuel, enough ≤ fuel → EndsIn w means v (run fuel s).outcome (run fuel s).heap := by
  obtain ⟨_ | o, rfl, he⟩ := hr
  · contradiction
  rcases h.finished (fun k he => enough k (outcome_finished he)) with ⟨gap, hc⟩ | ⟨n, p, hp, hf, hn, hh, h, hc⟩
  · have result : EndsIn w means v o.outcome o.heap := he hc
    rw [gap] at result
    cases ends_undef result
    exact ⟨0, fun _ _ => True.intro⟩
  · refine ⟨n, fun fuel enough => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.le.dest enough
    have ends : run (n + k) s = run n s := by rw [run_add]; exact run_finished k _ _ h
    rw [ends, outcome_finished h, hh]
    exact move_end stable (hw ▸ hp) hf hn (he hc)

private theorem memory_start (w : World) (cfg : Config) (f : Val) (args : List Val) :
    startState w cfg.forImport f args =
      { startState w cfg f args with config := (startState w cfg f args).config.forImport } := by
  unfold startState
  cases initialHeap w <;> rfl

private theorem agreement {v : Option (Except JuliaError R)} {s t : State} (hw : t.world = w)
    (ht : t = { s with config := s.config.forImport }) (stable : ∀ x, Preserved w E (means x))
    (h : Runs E noHeads t r) (hr : Same (AtEnd (LeavesIn w means)) r v)
    (fits : ¬∃ k, (run k t).outcome = .gap outOfMemoryGap) :
    AgreesOn w means (fun k => (run k s).outcome) (fun k => (run k s).heap) v := by
  have enough (k) : (run k t).outcome ≠ .gap outOfMemoryGap := fun he => fits ⟨k, he⟩
  have same (k) : run k s = { run k t with config := s.config } := by
    rw [ht]
    rcases run_memory k s with ⟨j, _, hj⟩ | hj
    · apply False.elim
      apply enough j
      rw [ht]
      exact outcome_finished hj
    · exact hj
  have outcome (k) : (run k s).outcome = (run k t).outcome := by rw [same]; rfl
  have heap (k) : (run k s).heap = (run k t).heap := by rw [same]
  rw [funext outcome, funext heap]
  match v, r, hr with
  | none, _, rfl => exact never_ends h enough
  | some v, _, hr => exact ends_in hw stable h hr enough

/-- A call that may never end and may throw. -/
theorem agreesIn {v : Option (Except JuliaError R)} (stable : ∀ x, Preserved w E (means x)) (h : Runs E noHeads (startIn w cfg.forImport heap f args) r)
    (hr : Same (AtEnd (LeavesIn w means)) r v) : AgreesInFor w cfg heap f args v means := by
  refine agreement (s := startIn w cfg heap f args) (t := startIn w cfg.forImport heap f args)
    (start_world w cfg.forImport f args) ?_ stable h hr
  unfold startIn
  rw [memory_start]

/-- A call that may never end and never throws. -/
theorem agreesIn_ok {v : Option R} (stable : ∀ x, Preserved w E (means x)) (h : Runs E noHeads (startIn w cfg.forImport heap f args) r)
    (hr : Same (AtEnd (ReturnsIn w means)) r v) : AgreesInFor w cfg heap f args (v.map .ok) means :=
  agreesIn stable h (by cases v <;> exact hr)

end

section
variable {R : Type} {w : World} [JuliaType w R] [Movable w R] {f : Val} {args : List Val} {r : Option (Empty ⊕ End)} {E : Array Nat}

/-- A call that may never end and may throw. -/
theorem agrees {cfg : Config} {v : Option (Except JuliaError R)} (h : Runs E noHeads (startState w cfg.forImport f args) r)
    (hr : Same (AtEnd (Ends w)) r v) : AgreesFor w cfg f args v := by
  exact agreement (s := startState w cfg f args) (start_world w cfg.forImport f args) (memory_start w cfg f args)
    (means := fun x v heap => JuliaType.represents w heap x v) Preserved.result h hr

/-- A call that may never end and never throws. -/
theorem agrees_ok {cfg : Config} {v : Option R} (h : Runs E noHeads (startState w cfg.forImport f args) r)
    (hr : Same (AtEnd (Returns w)) r v) : AgreesFor w cfg f args (v.map .ok) :=
  agrees h (by cases v <;> exact hr)

end

end Import
end J2L
