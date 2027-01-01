import Julia2Lean.Import.Data
import Julia2Lean.Import.Does
import Julia2Lean.Import.WhileLoop

/-!
# What `f.agrees` says

An imported function returns a plain value (`JuliaType`), `Except JuliaError α` when the Julia method can
throw, and `Option` of either when it may never return. `Agrees` ties such a result to the
interpreter.
-/

/-- An exception, by its Julia type. -/
inductive JuliaError where
  | ArgumentError | AssertionError | BoundsError | DimensionMismatch | DivideError | DomainError
  | ErrorException | InexactError | KeyError | MethodError | OverflowError | TypeError
  | UndefRefError | UndefVarError
  /-- Any other exception type, by its full name, such as `"Main.MyError"`. -/
  | other (name : String)
  deriving DecidableEq, Repr, Inhabited

/-! `refute` and `decide` compare results. -/
deriving instance DecidableEq for Except

/-- The full name of the Julia type. -/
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

namespace J2L

/-- The full name of an immutable value's type. -/
def typeNameOf (w : World) : Val → Option String
  | .bits (.dt n _) _ _ | .struct_ (.dt n _) _ => (w.typenames[n]?).map (·.name)
  | _ => none

/-- A run with this outcome, which leaves `heap` in memory, threw the exception that `r` names, or, for `r = .ok x`, returned a
value `v` such that `means x v heap`. -/
def EndsIn {R : Type} (w : World) (means : R → Val → Heap → Prop) (r : Except JuliaError R) (outcome : Outcome) (heap : Heap) : Prop :=
  match r with
  | .ok x => match outcome with
    | .returned v => means x v heap
    | _ => False
  | .error error => ∃ x, outcome = .threw x ∧ typeNameOf w x = some error.typeName

/-- What `f.agrees` says about a run of a function that returned `x`. -/
theorem EndsIn.returned {R : Type} {w : World} {means : R → Val → Heap → Prop} {x : R} {outcome : Outcome} {heap : Heap}
    (h : EndsIn w means (.ok x) outcome heap) : ∃ v, outcome = .returned v ∧ means x v heap := by
  cases outcome <;> first | exact ⟨_, rfl, h⟩ | cases h

/-- The interpreter ended with the value or the exception that `r` names. -/
def Ends {R : Type} (w : World) [JuliaType w R] (r : Except JuliaError R) (e : Import.End) : Prop :=
  EndsIn w (fun x v heap => JuliaType.represents w heap x v) r e.outcome e.heap

/-- For `some r`, the interpreter ends with `r` once it has enough fuel. `heap` has the objects in memory then.
For `none`, no amount of fuel is enough. -/
def AgreesOn {R : Type} (w : World) [JuliaType w R] (run : Nat → Outcome) (heap : Nat → Heap)
    (r : Option (Except JuliaError R)) : Prop :=
  match r with
  | some r => ∃ enough, ∀ fuel, enough ≤ fuel → EndsIn w (fun x v heap => JuliaType.represents w heap x v) r (run fuel) (heap fuel)
  | none => ∀ fuel, run fuel = .outOfFuel

def Agrees {R : Type} (w : World) [JuliaType w R] (f : Val) (args : List Val) (r : Option (Except JuliaError R)) : Prop :=
  AgreesOn w (fun fuel => callIn w fuel f args) (fun fuel => (runCall w (Config.forWorld w) fuel f args).heap) r

def AgreesWith {R : Type} (w : World) [JuliaType w R] (cfg : Config) (f : Val) (args : List Val)
    (r : Option (Except JuliaError R)) : Prop :=
  AgreesOn w (fun fuel => callInWith w cfg fuel f args) (fun fuel => (runCall w cfg fuel f args).heap) r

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

/-- For `some r`, the call `f args` with `heap` in memory ends as `r` says once the interpreter has enough fuel: it throws
that exception, or returns a value `v` and leaves a memory `after` such that `means x v after`, where `r = .ok x`.
For `none`, no amount of fuel is enough. -/
def AgreesIn {R : Type} (w : World) (cfg : Config) (heap : Heap) (f : Val) (args : List Val)
    (r : Option (Except JuliaError R)) (means : R → Val → Heap → Prop) : Prop :=
  let last (fuel : Nat) := run fuel (startIn w cfg heap f args)
  match r with
  | some r => ∃ enough, ∀ fuel, enough ≤ fuel → EndsIn w means r (last fuel).outcome (last fuel).heap
  | none => ∀ fuel, (last fuel).outcome = .outOfFuel

/-- The interpreter, where the `n`-th `muladd` of a run rounds once if `fused n`, and otherwise twice. -/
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

abbrev NaNChoice := Option (Builtin → Nat → Nat → Bool × Nat)

def withNaNs (w : World) (choice : NaNChoice) (negative : Bool) : Config :=
  { Config.forWorld w with nanChoice := choice, negativeDefaultNaN := negative }

/-- `withNaNs`, where the `n`-th `muladd` of a run rounds once if `fused n`, and `same` compares pointers into
different allocations. Without `same`, a run stops at such a comparison. Without `text`, it runs the code that turns values
into text. -/
def withChoices (w : World) (choice : NaNChoice) (negative : Bool) (fused : Nat → Bool)
    (same : Option (Location → Location → Bool)) (text : Option (Nat → List Val → List UInt8)) : Config :=
  { withNaNs w choice negative with fusedMuladd := some fun n _ => fused n, addressEquality := same, text }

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

section
variable {R : Type} {w : World} {f : Val} {args : List Val} {r : Option (Empty ⊕ End)} {cfg : Config}
  {means : R → Val → Heap → Prop} {heap : Heap}

theorem not_ends_undef {v : Except JuliaError R} {heap : Heap} : ¬EndsIn w means v (.gap undef) heap := by
  cases v with
  | ok v => exact nofun
  | error e => rintro ⟨_, h, _⟩; cases h

/-- A run from `s` that never ends. -/
theorem never_ends {s : State} (h : Runs noHeads s none) (fuel : Nat) : (run fuel s).outcome = .outOfFuel := by
  rcases h (some fuel) with ⟨_, _, _, h⟩ | h
  · cases h
  · exact outcome_running (h fuel rfl)

/-- A run from `s` that ends as `v` says. -/
theorem ends_in {s : State} {v : Except JuliaError R} (h : Runs noHeads s r) (hr : Same (AtEnd (LeavesIn w means)) r (some v)) :
    ∃ enough, ∀ fuel, enough ≤ fuel → EndsIn w means v (run fuel s).outcome (run fuel s).heap := by
  obtain ⟨_ | o, rfl, he⟩ := hr
  · contradiction
  rcases h none with ⟨heap, _, hc, h⟩ | ⟨n, h, hh, hc⟩
  · cases h; exact (not_ends_undef (means := means) (heap := heap) (he hc)).elim
  · refine ⟨n, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.le.dest hf
    have ends : run (n + k) s = run n s := by rw [run_add]; exact run_finished k _ _ h
    rw [ends, outcome_finished h, hh]; exact he hc

/-- A call that may never end and may throw. -/
theorem agreesIn {v : Option (Except JuliaError R)} (h : Runs noHeads (startIn w cfg heap f args) r)
    (hr : Same (AtEnd (LeavesIn w means)) r v) : AgreesIn w cfg heap f args v means := by
  match v, r, hr with
  | none, _, rfl => exact never_ends h
  | some v, _, hr => exact ends_in h hr

/-- A call that may never end and never throws. -/
theorem agreesIn_ok {v : Option R} (h : Runs noHeads (startIn w cfg heap f args) r)
    (hr : Same (AtEnd (ReturnsIn w means)) r v) : AgreesIn w cfg heap f args (v.map .ok) means :=
  agreesIn h (by cases v <;> exact hr)

end

section
variable {R : Type} {w : World} [JuliaType w R] {f : Val} {args : List Val} {r : Option (Empty ⊕ End)}

/-- A call that may never end and may throw. -/
theorem agrees {cfg : Config} {v : Option (Except JuliaError R)} (h : Runs noHeads (startState w cfg f args) r)
    (hr : Same (AtEnd (Ends w)) r v) : AgreesWith w cfg f args v := by
  match v, r, hr with
  | none, _, rfl => exact never_ends h
  | some v, _, hr => exact ends_in h hr

/-- A call that may never end and never throws. -/
theorem agrees_ok {cfg : Config} {v : Option R} (h : Runs noHeads (startState w cfg f args) r)
    (hr : Same (AtEnd (Returns w)) r v) : AgreesWith w cfg f args (v.map .ok) :=
  agrees h (by cases v <;> exact hr)

end

end Import
end J2L
