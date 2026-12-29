import Julia2Lean.Import.Does
import Julia2Lean.Import.WhileLoop
import Julia2Lean.Import.FloatOps

/-!
# What `f.agrees` says

An imported function returns a plain value, `Except JuliaError α` when the Julia method can
throw, and `Option` of either when it may never return. `Agrees` ties such a result to the
interpreter.
-/

namespace J2L

/-- Lean types that stand for Julia's primitive types. -/
class JuliaPrim (α : Type) where
  /-- The interpreter's value for a number or a Boolean. -/
  val : World → α → Val
  /-- What a returned value represents. Lean's floats identify all NaN encodings. -/
  represents : World → α → Val → Prop := fun w x v => v = val w x

instance : JuliaPrim Int8 where val w x := .bits (.dt w.wk.int8 []) 8 x.toBitVec
instance : JuliaPrim Int16 where val w x := .bits (.dt w.wk.int16 []) 16 x.toBitVec
instance : JuliaPrim Int32 where val w x := .bits (.dt w.wk.int32 []) 32 x.toBitVec
instance : JuliaPrim Int64 where val w x := .bits (.dt w.wk.int64 []) 64 x.toBitVec
instance : JuliaPrim UInt8 where val w x := .bits (.dt w.wk.uint8 []) 8 x.toBitVec
instance : JuliaPrim UInt16 where val w x := .bits (.dt w.wk.uint16 []) 16 x.toBitVec
instance : JuliaPrim UInt32 where val w x := .bits (.dt w.wk.uint32 []) 32 x.toBitVec
instance : JuliaPrim UInt64 where val w x := .bits (.dt w.wk.uint64 []) 64 x.toBitVec
instance : JuliaPrim Bool where val := boolVal

def represents64 (w : World) (x : Float) : Val → Prop
  | .bits t 64 b => t = .dt w.wk.float64 [] ∧ Import.read64 b = x
  | _ => False
def represents32 (w : World) (x : Float32) : Val → Prop
  | .bits t 32 b => t = .dt w.wk.float32 [] ∧ Import.read32 b = x
  | _ => False

instance : JuliaPrim Float where
  val w x := .bits (.dt w.wk.float64 []) 64 x.toBits.toBitVec
  represents := represents64
instance : JuliaPrim Float32 where
  val w x := .bits (.dt w.wk.float32 []) 32 x.toBits.toBitVec
  represents := represents32

end J2L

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

/-- The interpreter ended with the value or the exception that `r` names. -/
def Ends {R : Type} [JuliaPrim R] (w : World) (r : Except JuliaError R) (o : Outcome) : Prop :=
  match r with
  | .ok v => match o with
    | .returned x => JuliaPrim.represents w v x
    | _ => False
  | .error e => ∃ x, o = .threw x ∧ typeNameOf w x = some e.typeName

/-- For `some r`, the interpreter ends with `r` once it has enough fuel.
For `none`, no amount of fuel is enough. -/
def AgreesOn {R : Type} [JuliaPrim R] (w : World) (run : Nat → Outcome) (r : Option (Except JuliaError R)) : Prop :=
  match r with
  | some r => ∃ enough, ∀ fuel, enough ≤ fuel → Ends w r (run fuel)
  | none => ∀ fuel, run fuel = .outOfFuel

def Agrees {R : Type} [JuliaPrim R] (w : World) (f : Val) (args : List Val) (r : Option (Except JuliaError R)) : Prop :=
  AgreesOn w (fun fuel => callIn w fuel f args) r

def AgreesWith {R : Type} [JuliaPrim R] (w : World) (cfg : Config) (f : Val) (args : List Val)
    (r : Option (Except JuliaError R)) : Prop :=
  AgreesOn w (fun fuel => callInWith w cfg fuel f args) r

namespace Import

abbrev NaNChoice := Option (Builtin → Nat → Nat → Bool × Nat)

def withNaNs (w : World) (choice : NaNChoice) (negative : Bool) : Config :=
  { Config.forWorld w with nanChoice := choice, negativeDefaultNaN := negative }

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

/-- Outside every loop, a readable result is compared with the outcome by `E`. -/
def AtEnd {Z : Type} (E : Z → Outcome → Prop) (z : Z) : Empty ⊕ Outcome → Prop
  | .inr o => E z o

/-- Inside a loop: `.inl` goes on with the next pass, where `π` forgets the variables the
readable loop does not need; `.inr` leaves the loop, and `rel` says what that means. -/
def InLoop {X Y Z T : Type} (π : X → Y) (rel : Z → T ⊕ Outcome → Prop) : Y ⊕ Z → (X ⊕ T) ⊕ Outcome → Prop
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

/-- `ite` when both sides end. -/
theorem ite_some {q q' : Prop} [Decidable q] [Decidable q'] {a b : Option T} {x y : Z} (hq : q ↔ q')
    (h₁ : q → Same rel a (some x)) (h₂ : ¬q → Same rel b (some y)) :
    Same rel (if q then a else b) (some (if q' then x else y)) := by
  by_cases h : q
  · rw [ite_eq_left h, ite_eq_left (hq.mp h)]; exact h₁ h
  · rw [ite_eq_right h, ite_eq_right ((not_congr hq).mp h)]; exact h₂ h

theorem loop {X Y Z T : Type} {rel : Z → T ⊕ Outcome → Prop} (π : X → Y) (body : X → Option ((X ⊕ T) ⊕ Outcome))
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
theorem loop? {X Y Z T : Type} {rel : Z → T ⊕ Outcome → Prop} (π : X → Y) (body : X → Option ((X ⊕ T) ⊕ Outcome))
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
def Returns {R : Type} [JuliaPrim R] (w : World) (v : R) : Outcome → Prop := Ends w (.ok v)

section
variable {R : Type} [JuliaPrim R] {w : World} {f : Val} {args : List Val} {r : Option (Empty ⊕ Outcome)}

theorem not_ends_undef {v : Except JuliaError R} : ¬Ends w v (.gap undef) := by
  cases v with
  | ok v => exact nofun
  | error e => rintro ⟨_, h, _⟩; cases h

/-- A call that may never end and may throw. -/
theorem agrees {cfg : Config} {v : Option (Except JuliaError R)} (h : Does noHeads (startState w cfg f args) r)
    (hr : Same (AtEnd (Ends w)) r v) : AgreesWith w cfg f args v := by
  match v, r, hr with
  | none, _, rfl =>
    rcases h with h | h
    · cases h
    · exact fun fuel => outcome_running (h fuel)
  | some v, _, ⟨.inr o, rfl, he⟩ =>
    rcases h with h | ⟨n, h⟩
    · cases h; exact absurd he not_ends_undef
    · refine ⟨n, fun fuel hf => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.le.dest hf
      have : callInWith w cfg (n + k) f args = o := outcome_finished (run_control n k _ o h)
      change Ends w v (callInWith w cfg (n + k) f args)
      rw [this]; exact he

/-- A call that may never end and never throws. -/
theorem agrees_ok {cfg : Config} {v : Option R} (h : Does noHeads (startState w cfg f args) r)
    (hr : Same (AtEnd (Returns w)) r v) : AgreesWith w cfg f args (v.map .ok) :=
  agrees h (by cases v <;> exact hr)

end

end Import
end J2L
