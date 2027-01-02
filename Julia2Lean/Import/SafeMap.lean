import Julia2Lean.Import.Recursion

namespace J2L.Import.Safe

open Lean.Order

variable {X A B : Type}

theorem mapRec (k : A → B) (s : (X → Option B) → X → Option B) (t : (X → Option A) → X → Option A)
    (ms : monotone s) (mt : monotone t) (h : ∀ f x, s (fun y => (f y).map k) x = (t f x).map k) (x : X) :
    recursion s ms x = (recursion t mt x).map k := by
  refine recursion_related s ms t mt id (fun b a => b = a.map k) rfl (by simp) (by simp) ?_ x
  intro f g ih y
  rw [show f = fun z => (g z).map k from funext ih]
  exact h g y

theorem mapLoop (k : A → B) (s : X → X ⊕ B) (t : X → X ⊕ A)
    (h : ∀ x, s x = Sum.map id k (t x)) (x : X) : whileLoop s x = (whileLoop t x).map k := by
  with_unfolding_all apply mapRec k
  intro f y
  rw [h]
  cases t y <;> rfl

theorem mapLoop? (k : A → B) (s : X → Option (X ⊕ B)) (t : X → Option (X ⊕ A))
    (h : ∀ x, s x = (t x).map (Sum.map id k)) (x : X) : whileLoop? s x = (whileLoop? t x).map k := by
  with_unfolding_all apply mapRec k
  intro f y
  rw [h]
  cases t y with
  | none => rfl
  | some z => cases z <;> rfl

end J2L.Import.Safe
