import Julia2Lean.Import.Result

/-!
# Readable results of calls

`Execute.lean` writes what follows a call as `after r next`, where `r` says how the call is over. These lemmas put
readable values in the place of both.
-/

namespace J2L.Import

/-- A call that is over in the way `t` has the readable result `read t`. -/
def AtReturn {T Z : Type} (read : T → Z) (z : Z) : T ⊕ Outcome → Prop
  | .inl t => read t = z
  | .inr _ => False

theorem elim_forall {A B : Type} {P : A ⊕ B → Prop} (h : ∀ a, P (.inl a)) (h' : ∀ b, P (.inr b)) : ∀ t, P t
  | .inl a => h a
  | .inr b => h' b

theorem empty_forall {P : Empty → Prop} : ∀ t, P t := nofun

namespace Same

section
variable {T U Z W : Type} {read : T → Z} {rel : W → U ⊕ Outcome → Prop} {r : Option (T ⊕ Outcome)} {k : T → Option (U ⊕ Outcome)}

/-- A call that may never end, and what follows. -/
theorem after {r' : Option Z} (next : Z → Option W) (h : Same (AtReturn read) r r') (hk : ∀ t, Same rel (k t) (next (read t))) :
    Same rel (Import.after r k) (r'.bind next) := by
  match r', h with
  | none, h => rw [show r = none from h]; rfl
  | some z, ⟨t, hr, ht⟩ =>
    match t, ht with
    | .inl t, ht => rw [hr, ← (show read t = z from ht)]; exact hk t

/-- A call that ends, and what follows. -/
theorem after_some {z : Z} (next : Z → Option W) (h : Same (AtReturn read) r (some z)) (hk : ∀ t, Same rel (k t) (next (read t))) :
    Same rel (Import.after r k) (next z) := after next h hk

end

/-- A call whose result is the result. -/
theorem after_id {T U W : Type} {read : T → W} {rel : W → U ⊕ Outcome → Prop} {r : Option (T ⊕ Outcome)} {k : T → Option (U ⊕ Outcome)}
    {r' : Option W} (h : Same (AtReturn read) r r') (hk : ∀ t, Same rel (k t) (some (read t))) : Same rel (Import.after r k) r' := by
  have := after (rel := rel) some h hk
  rwa [show r'.bind some = r' by cases r' <;> rfl] at this

theorem at_ {X Y Z T : Type} {rel : Z → T → Prop} {π : X → Y} {f : X → Option T} {f' : Y → Option Z} (h : ∀ x, Same rel (f x) (f' (π x)))
    (x : X) {y : Y} (hy : π x = y) : Same rel (f x) (f' y) := hy ▸ h x

/-- A recursive method and its readable version. -/
theorem recursion {X Y T Z : Type} {read : T → Z} (π : X → Y) (body : (X → Option (T ⊕ Outcome)) → X → Option (T ⊕ Outcome))
    (mono : Lean.Order.monotone body) (body' : (Y → Option Z) → Y → Option Z) (mono' : Lean.Order.monotone body')
    (h : ∀ f f', (∀ x, Same (AtReturn read) (f x) (f' (π x))) → ∀ x, Same (AtReturn read) (body f x) (body' f' (π x))) (x : X) :
    Same (AtReturn read) (_root_.recursion body mono x) (_root_.recursion body' mono' (π x)) :=
  recursion_related body mono body' mono' π (Same (AtReturn read)) rfl (fun _ h => by cases (show some _ = none from h))
    (fun _ ⟨_, h, _⟩ => by cases h) h x

end Same

end J2L.Import
