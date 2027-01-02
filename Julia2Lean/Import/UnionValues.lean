import Julia2Lean.Import.VectorData

/-! The machine uses a sum of the two payloads. `nothing` is the empty payload.
The readable element uses Julia's `Maybe` or a sum of the two readable types. -/

namespace J2L.Import

variable {A B α β : Type} {w : World} {heap : Heap}

def choiceVal (f : A → Val) (g : B → Val) : A ⊕ B → Val
  | .inl a => f a
  | .inr b => g b

def choiceTag : A ⊕ B → Bool
  | .inl _ => true
  | .inr _ => false

def choiceLeft [Inhabited A] : A ⊕ B → A
  | .inl a => a
  | .inr _ => default

def choiceRight [Inhabited B] : A ⊕ B → B
  | .inl _ => default
  | .inr b => b

theorem choiceVal_left [Inhabited A] (f : A → Val) (g : B → Val) (x : A ⊕ B) (h : choiceTag x = true) :
    choiceVal f g x = f (choiceLeft x) := by cases x <;> first | rfl | contradiction

theorem choiceVal_right [Inhabited B] (f : A → Val) (g : B → Val) (x : A ⊕ B) (h : ¬choiceTag x = true) :
    choiceVal f g x = g (choiceRight x) := by cases x <;> first | rfl | exact absurd rfl h

theorem choice_fixed (v : A → Val) (v' : B → Val) (h : ∀ (f : Nat → Nat) a, (v a).move f = v a)
    (h' : ∀ (f : Nat → Nat) b, (v' b).move f = v' b) (f : Nat → Nat) (x : A ⊕ B) : (choiceVal v v' x).move f = choiceVal v v' x := by
  cases x with
  | inl a => exact h f a
  | inr b => exact h' f b

theorem choice_plain (f : A → Val) (g : B → Val) (hf : ∀ a, containsAddress (f a) = false)
    (hg : ∀ b, containsAddress (g b) = false) (x : A ⊕ B) : containsAddress (choiceVal f g x) = false := by
  cases x with
  | inl a => exact hf a
  | inr b => exact hg b

def readSum (f : A → α) (g : B → β) : A ⊕ B → α ⊕ β
  | .inl a => .inl (f a)
  | .inr b => .inr (g b)

def readMaybe (g : B → β) : Unit ⊕ B → Maybe β
  | .inl _ => .nothing
  | .inr b => .some (g b)

def maybeEmpty : Maybe β → Bool
  | .nothing => true
  | .some _ => false

def maybeValue (other : β) : Maybe β → β
  | .nothing => other
  | .some x => x

def leftValue (other : α) : α ⊕ β → α
  | .inl x => x
  | .inr _ => other

def rightValue (other : β) : α ⊕ β → β
  | .inl _ => other
  | .inr x => x

theorem readSum_tag (f : A → α) (g : B → β) (x : A ⊕ B) :
    choiceTag x = choiceTag (readSum f g x) := by cases x <;> rfl

theorem readSum_left [Inhabited A] (f : A → α) (g : B → β) (x : A ⊕ B) :
    f (choiceLeft x) = leftValue (f default) (readSum f g x) := by cases x <;> rfl

theorem readSum_right [Inhabited B] (f : A → α) (g : B → β) (x : A ⊕ B) :
    g (choiceRight x) = rightValue (g default) (readSum f g x) := by cases x <;> rfl

theorem readMaybe_tag (g : B → β) (x : Unit ⊕ B) : choiceTag x = maybeEmpty (readMaybe g x) := by cases x <;> rfl

theorem readMaybe_right [Inhabited B] (g : B → β) (x : Unit ⊕ B) :
    g (choiceRight x) = maybeValue (g default) (readMaybe g x) := by cases x <;> rfl

variable [JuliaType w α] [JuliaType w β] {f : A → Val} {g : B → Val} {u : A → α} {v : B → β}

abbrev Encodes (w : World) (heap : Heap) {α A : Type} [JuliaType w α] (f : A → Val) (u : A → α) (x : α) : Prop :=
  ∀ y, JuliaType.represents w heap x y → ∃ a, y = f a ∧ u a = x

theorem encodedSum (l : ∀ a, Encodes w heap f u a) (r : ∀ b, Encodes w heap g v b) (x : α ⊕ β) :
    Encodes w heap (choiceVal f g) (readSum u v) x := by
  intro y h
  cases x with
  | inl a =>
    obtain ⟨e, rfl, rfl⟩ := l a y h
    exact ⟨.inl e, rfl, rfl⟩
  | inr b =>
    obtain ⟨e, rfl, rfl⟩ := r b y h
    exact ⟨.inr e, rfl, rfl⟩

theorem encodedMaybe {f' : Unit → Val} (l : ∀ a : Unit, Encodes w heap f' (fun _ => ()) a) (r : ∀ b, Encodes w heap g v b) (x : Maybe β) :
    Encodes w heap (choiceVal f' g) (readMaybe v) x := by
  intro y h
  cases x with
  | nothing =>
    obtain ⟨e, rfl, _⟩ := l () y h
    exact ⟨.inl e, rfl, rfl⟩
  | some b =>
    obtain ⟨e, rfl, rfl⟩ := r b y h
    exact ⟨.inr e, rfl, rfl⟩

theorem loadedSum (l : ∀ a, JuliaType.represents w heap (u a) (f a)) (r : ∀ b, JuliaType.represents w heap (v b) (g b)) (x : A ⊕ B) :
    JuliaType.represents w heap (readSum u v x) (choiceVal f g x) := by
  cases x with
  | inl a => exact l a
  | inr b => exact r b

theorem loadedMaybe {f' : Unit → Val} (l : ∀ a, JuliaType.represents w heap () (f' a))
    (r : ∀ b, JuliaType.represents w heap (v b) (g b)) (x : Unit ⊕ B) :
    JuliaType.represents w heap (readMaybe v x) (choiceVal f' g x) := by
  cases x with
  | inl a => exact l a
  | inr b => exact r b

end J2L.Import
