import Julia2Lean.Import.Result

/-!
# Readable results of calls

`Execute.lean` writes what follows a call as `after r next`, where `r` says how the call is over. These lemmas put
readable values in the place of both.
-/

namespace J2L.Import

/-- The call either resumes its caller with `read t`, or ends the whole run with `bad`. -/
def AtReturn {T Z : Type} (read : T → Z) (bad : Option Z) (z : Z) : T ⊕ End → Prop
  | .inl t => read t = z
  | .inr _ => bad = some z

/-- When the call ends the whole run, no Julia exception handler gets to resume it. -/
def Propagates {U Z W : Type} (rel : W → U ⊕ End → Prop) (next : Z → Option W) : Option Z → Prop
  | none => True
  | some z => ∀ e, Same rel (some (.inr e)) (next z)

theorem elim_forall {A B : Type} {P : A ⊕ B → Prop} (h : ∀ a, P (.inl a)) (h' : ∀ b, P (.inr b)) : ∀ t, P t
  | .inl a => h a
  | .inr b => h' b

theorem empty_forall {P : Empty → Prop} : ∀ t, P t := nofun

namespace Same

section
variable {T U Z W : Type} {read : T → Z} {bad : Option Z} {rel : W → U ⊕ End → Prop} {r : Option (T ⊕ End)} {k : T → Option (U ⊕ End)}

/-- A call that may never end, and what follows. -/
theorem after {r' : Option Z} (next : Z → Option W) (h : Same (AtReturn read bad) r r') (hk : ∀ t, Same rel (k t) (next (read t)))
    (hu : Propagates rel next bad) :
    Same rel (Import.after r k) (r'.bind next) := by
  match r', h with
  | none, h => rw [show r = none from h]; rfl
  | some z, ⟨t, hr, ht⟩ =>
    match t, ht with
    | .inl t, ht => rw [hr, ← (show read t = z from ht)]; exact hk t
    | .inr e, ht =>
      rw [show bad = some z from ht] at hu
      rw [hr]
      exact hu e

/-- A call that ends, and what follows. -/
theorem after_some {z : Z} (next : Z → Option W) (h : Same (AtReturn read bad) r (some z)) (hk : ∀ t, Same rel (k t) (next (read t)))
    (hu : Propagates rel next bad) : Same rel (Import.after r k) (next z) := after next h hk hu

end

/-- A call whose result is the result. -/
theorem after_id {T U W : Type} {read : T → W} {bad : Option W} {rel : W → U ⊕ End → Prop} {r : Option (T ⊕ End)} {k : T → Option (U ⊕ End)}
    {r' : Option W} (h : Same (AtReturn read bad) r r') (hk : ∀ t, Same rel (k t) (some (read t)))
    (hu : Propagates rel some bad) : Same rel (Import.after r k) r' := by
  have := after (rel := rel) some h hk hu
  rwa [show r'.bind some = r' by cases r' <;> rfl] at this

theorem at_ {X Y Z T : Type} {rel : Z → T → Prop} {π : X → Y} {f : X → Option T} {f' : Y → Option Z} (h : ∀ x, Same rel (f x) (f' (π x)))
    (x : X) {y : Y} (hy : π x = y) : Same rel (f x) (f' y) := hy ▸ h x

/-- A recursive method and its readable version. -/
theorem recursion {X Y T Z : Type} {read : T → Z} {bad : Option Z} (π : X → Y) (body : (X → Option (T ⊕ End)) → X → Option (T ⊕ End))
    (mono : Lean.Order.monotone body) (body' : (Y → Option Z) → Y → Option Z) (mono' : Lean.Order.monotone body')
    (h : ∀ f f', (∀ x, Same (AtReturn read bad) (f x) (f' (π x))) → ∀ x, Same (AtReturn read bad) (body f x) (body' f' (π x))) (x : X) :
    Same (AtReturn read bad) (_root_.recursion body mono x) (_root_.recursion body' mono' (π x)) :=
  recursion_related body mono body' mono' π (Same (AtReturn read bad)) rfl (fun _ h => by cases (show some _ = none from h))
    (fun _ ⟨_, h, _⟩ => by cases h) h x

end Same

open Lean.Order in
theorem restricted_mono {X Y R : Type} (body : (X → Option R) → X → Option R) (mono : monotone body)
    (enter : Y → X) (project : X → Y) :
    monotone (fun (g : Y → Option R) y => body (fun x => g (project x)) (enter y)) :=
  fun _ _ h y => mono _ _ (fun x => h (project x)) (enter y)

/-- Arguments passed unchanged in every recursive call can stay outside the fixed point. -/
theorem recursion_restrict {X Y R : Type} (body : (X → Option R) → X → Option R) (mono : Lean.Order.monotone body)
    (small : (Y → Option R) → Y → Option R) (hs : Lean.Order.monotone small) (enter : Y → X)
    (step : ∀ f y, small (fun z => f (enter z)) y = body f (enter y)) (y : Y) :
    recursion body mono (enter y) = recursion small hs y := by
  symm
  refine recursion_related small hs body mono enter Eq rfl (fun _ h => by cases h) (fun _ h => by cases h) ?_ y
  intro g f h x
  rw [show g = fun z => f (enter z) from funext h]
  exact step f x

end J2L.Import
