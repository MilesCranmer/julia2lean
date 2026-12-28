import Julia2Lean.Import.Run

/-!
# One machine step

Everything here is an ordinary theorem about `J2L.step` and `J2L.run`; nothing changes
the interpreter.
-/

namespace J2L.Import

/-! ## One step, by kind of step -/

def notBuiltin : Val → Bool | .builtin _ => false | _ => true

/-- A call of a Julia function, given its dispatch result. -/
theorem step_call {w cfg heap frames exceptions scope f args sites nextTVar bindings id params fr}
    (hb : notBuiltin f = true) (hd : dispatch w heap f args = .ok (id, params))
    (hr : (w.returnTypeMethod == some id) = false) (hf : makeFrame w heap id f args params = .ok fr) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope, .call f args, sites, nextTVar, bindings⟩ =
      ⟨w, cfg, heap, fr :: frames, exceptions, scope, .running, sites, nextTVar, bindings⟩ := by
  cases f <;> simp_all [run, step, notBuiltin]

/-- The builtins `step` passes straight to `builtin`. -/
def plain : Builtin → Bool
  | .current_scope | .invokelatest | ._call_latest | .invoke_in_world | .applicable | ._apply_iterate
  | ._typevar | .invoke | .muladd_float => false
  | _ => true

theorem step_plain {w cfg heap frames exceptions scope op args sites nextTVar bindings} (hp : plain op = true) :
    let s : State := ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, sites, nextTVar, bindings⟩
    run 1 s = match builtin w heap cfg op args [] with
      | .ok a => completeAction s a
      | .thrown e => s.throw e
      | .gap m => { s with control := .finished (.gap m) }
      | .ub m => { s with control := .finished (.ub m) } := by
  have hm : (op == .muladd_float) = false := by cases op <;> first | rfl | simp [plain] at hp
  have hs : step ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, sites, nextTVar, bindings⟩ =
      match builtin w heap cfg op args [] with
      | .ok a => completeAction ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, sites, nextTVar, bindings⟩ a
      | r => State.failure ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, sites, nextTVar, bindings⟩ r := by
    unfold step
    split <;> try (simp_all [plain, bne]; done)
    · rename_i heq; cases heq; simp only [hm, bne, Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
      cases builtin w heap cfg op args [] <;> rfl
    · rename_i heq; cases heq; exact (‹∀ op' : Builtin, Val.builtin op = Val.builtin op' → False› op rfl).elim
  simp only [run, hs]
  cases builtin w heap cfg op args [] <;> rfl

theorem step_value {w cfg heap frames exceptions scope op args sites nextTVar bindings v heap'} (hp : plain op = true)
    (h : builtin w heap cfg op args [] = .ok (.value v heap')) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, sites, nextTVar, bindings⟩ =
      ⟨w, cfg, heap', frames, exceptions, scope, .returning v, sites, nextTVar, bindings⟩ := by
  rw [step_plain hp, h]; rfl

theorem step_thrown {w cfg heap frames exceptions scope op args sites nextTVar bindings e} (hp : plain op = true)
    (h : builtin w heap cfg op args [] = .thrown e) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, sites, nextTVar, bindings⟩ =
      ⟨w, cfg, heap, frames, e :: exceptions, scope, .unwinding e, sites, nextTVar, bindings⟩ := by
  rw [step_plain hp, h]; rfl

theorem step_ub {w cfg heap frames exceptions scope op args sites nextTVar bindings m} (hp : plain op = true)
    (h : builtin w heap cfg op args [] = .ub m) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, sites, nextTVar, bindings⟩ =
      ⟨w, cfg, heap, frames, exceptions, scope, .finished (.ub m), sites, nextTVar, bindings⟩ := by
  rw [step_plain hp, h]

theorem step_gap {w cfg heap frames exceptions scope op args sites nextTVar bindings m} (hp : plain op = true)
    (h : builtin w heap cfg op args [] = .gap m) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, sites, nextTVar, bindings⟩ =
      ⟨w, cfg, heap, frames, exceptions, scope, .finished (.gap m), sites, nextTVar, bindings⟩ := by
  rw [step_plain hp, h]

/-! ## Deciding a comparison -/

theorem decided_true {α : Type} {p q : Prop} (d : Decidable p) (F : Decidable p → α) (h : p = q) (hq : q) :
    F d = F (.isTrue (h ▸ hq)) := by congr; exact Subsingleton.elim ..
theorem decided_false {α : Type} {p q : Prop} (d : Decidable p) (F : Decidable p → α) (h : p = q) (hq : ¬q) :
    F d = F (.isFalse (h ▸ hq)) := by congr; exact Subsingleton.elim ..

theorem join {α : Type} {q : Prop} {a b : α} (h₁ : q → a = b) (h₂ : ¬q → a = b) : a = b :=
  (Classical.em q).elim h₁ h₂

end J2L.Import
