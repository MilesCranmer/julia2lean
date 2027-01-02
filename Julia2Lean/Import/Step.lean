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
theorem step_call {w cfg heap frames exceptions scope f args muladds nextTVar bindings id params fr}
    (hb : notBuiltin f = true) (hd : dispatch w heap f args = .ok (id, params))
    (hr : (w.returnTypeMethod == some id) = false) (ht : chosenText w cfg id args = none) (hf : makeFrame w heap id f args params = .ok fr) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope, .call f args, muladds, nextTVar, bindings⟩ =
      ⟨w, cfg, heap, fr :: frames, exceptions, scope, .running, muladds, nextTVar, bindings⟩ := by
  cases f <;> simp_all [run, step, notBuiltin]

/-- A call that turns values into a text, which `cfg` chooses. -/
theorem step_text {w cfg heap frames exceptions scope f args muladds nextTVar bindings id params v}
    (hb : notBuiltin f = true) (hd : dispatch w heap f args = .ok (id, params))
    (hr : (w.returnTypeMethod == some id) = false) (ht : chosenText w cfg id args = some v) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope, .call f args, muladds, nextTVar, bindings⟩ =
      ⟨w, cfg, heap, frames, exceptions, scope, .returning v, muladds, nextTVar, bindings⟩ := by
  cases f <;> simp_all [run, step, notBuiltin]

/-- The builtins `step` passes straight to `builtin`. -/
def plain : Builtin → Bool
  | .current_scope | .invokelatest | ._call_latest | .invoke_in_world | ._call_in_world
  | ._call_in_world_total | .applicable | ._apply_iterate | ._typevar | .invoke | .muladd_float
  | .«modifyfield!» | .«memoryrefmodify!» | .«modifyglobal!» | .atomic_pointermodify
  | .«setglobal!» | .«swapglobal!» | .«replaceglobal!» | .«setglobalonce!» => false
  | _ => true

theorem step_plain {w cfg heap frames exceptions scope op args muladds nextTVar bindings} (hp : plain op = true) :
    let s : State := ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, muladds, nextTVar, bindings⟩
    let t := { s with choiceCount := muladds.next op }
    run 1 s = match builtin w heap (cfg.forCall op muladds.nans) op args none bindings with
      | .ok a => completeAction t a
      | .thrown e => t.throw e
      | .gap m => { t with control := .finished (.gap m) }
      | .ub m => { t with control := .finished (.ub m) } := by
  have hm : (op == .muladd_float) = false := by cases op <;> first | rfl | simp [plain] at hp
  have hs : step ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, muladds, nextTVar, bindings⟩ =
      match builtin w heap (cfg.forCall op muladds.nans) op args none bindings with
      | .ok a => completeAction ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, muladds.next op, nextTVar, bindings⟩ a
      | r => State.failure ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, muladds.next op, nextTVar, bindings⟩ r := by
    unfold step
    split <;> try (simp_all [plain]; done)
    · rename_i heq; cases heq; simp only [hm, ↓reduceIte, Bool.false_eq_true]
      cases builtin w heap (cfg.forCall op muladds.nans) op args none bindings <;> rfl
    · rename_i heq; cases heq; exact (‹∀ op' : Builtin, Val.builtin op = Val.builtin op' → False› op rfl).elim
  simp only [run, hs]
  cases builtin w heap (cfg.forCall op muladds.nans) op args none bindings <;> rfl

theorem step_value {w cfg heap frames exceptions scope op args muladds nextTVar bindings v heap'} (hp : plain op = true)
    (h : builtin w heap (cfg.forCall op muladds.nans) op args none bindings = .ok (.value v heap')) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, muladds, nextTVar, bindings⟩ =
      ⟨w, cfg, heap', frames, exceptions, scope, .returning v, muladds.next op, nextTVar, bindings⟩ := by
  rw [step_plain hp, h]; rfl

theorem step_foreign {w cfg heap frames exceptions scope op args muladds nextTVar bindings v heap' bindings'} (hp : plain op = true)
    (h : builtin w heap (cfg.forCall op muladds.nans) op args none bindings = .ok (.foreign v heap' bindings')) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, muladds, nextTVar, bindings⟩ =
      ⟨w, cfg, heap', frames, exceptions, scope, .returning v, muladds.next op, nextTVar, bindings'⟩ := by
  rw [step_plain hp, h]; rfl

theorem step_thrown {w cfg heap frames exceptions scope op args muladds nextTVar bindings e} (hp : plain op = true)
    (h : builtin w heap (cfg.forCall op muladds.nans) op args none bindings = .thrown e) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, muladds, nextTVar, bindings⟩ =
      ⟨w, cfg, heap, frames, e :: exceptions, scope, .unwinding e, muladds.next op, nextTVar, bindings⟩ := by
  rw [step_plain hp, h]; rfl

theorem step_ub {w cfg heap frames exceptions scope op args muladds nextTVar bindings m} (hp : plain op = true)
    (h : builtin w heap (cfg.forCall op muladds.nans) op args none bindings = .ub m) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, muladds, nextTVar, bindings⟩ =
      ⟨w, cfg, heap, frames, exceptions, scope, .finished (.ub m), muladds.next op, nextTVar, bindings⟩ := by
  rw [step_plain hp, h]

theorem step_gap {w cfg heap frames exceptions scope op args muladds nextTVar bindings m} (hp : plain op = true)
    (h : builtin w heap (cfg.forCall op muladds.nans) op args none bindings = .gap m) :
    run 1 ⟨w, cfg, heap, frames, exceptions, scope, .call (.builtin op) args, muladds, nextTVar, bindings⟩ =
      ⟨w, cfg, heap, frames, exceptions, scope, .finished (.gap m), muladds.next op, nextTVar, bindings⟩ := by
  rw [step_plain hp, h]

/-! ## Deciding a comparison -/

theorem decided_true {α : Type} {p q : Prop} (d : Decidable p) (F : Decidable p → α) (h : p = q) (hq : q) :
    F d = F (.isTrue (h ▸ hq)) := by congr; exact Subsingleton.elim ..
theorem decided_false {α : Type} {p q : Prop} (d : Decidable p) (F : Decidable p → α) (h : p = q) (hq : ¬q) :
    F d = F (.isFalse (h ▸ hq)) := by congr; exact Subsingleton.elim ..

theorem join {α : Type} {q : Prop} {a b : α} (h₁ : q → a = b) (h₂ : ¬q → a = b) : a = b :=
  (Classical.em q).elim h₁ h₂

private theorem failure_world {α : Type} (s : State) (r : Result α) : (s.failure r).world = s.world := by
  cases r <;> rfl

private theorem action_world (s : State) (a : BuiltinAction) : (completeAction s a).world = s.world := by
  cases a <;> rfl

private theorem complete_world (s : State) (r : Result BuiltinAction) : (s.complete r).world = s.world := by
  cases r <;> first | rfl | apply action_world

private theorem statement_world (s : State) (fr : Frame) (fs : List Frame) (stmt : Stmt) :
    (stepStatement s fr fs stmt).world = s.world := by
  cases stmt <;> simp only [stepStatement, complete_world] <;> repeat' first | rfl | apply failure_world | split

private theorem invoke_world (s : State) (world f : Val) (args : List Val) :
    (stepWorldCall s world f args).world = s.world := by
  unfold stepWorldCall
  repeat' first | rfl | apply failure_world | split

private theorem modify_world (s : State) (op : Builtin) (args : List Val) : (stepModify s op args).world = s.world := by
  unfold stepModify
  dsimp only
  split <;> first | rfl | apply failure_world

private theorem global_world (s : State) (op : Builtin) (args : List Val) : (stepGlobal s op args).world = s.world := by
  unfold stepGlobal
  dsimp only
  split <;> first | rfl | apply failure_world | rw [action_world]

private theorem step_world (s : State) : (step s).world = s.world := by
  unfold step
  split <;> (try dsimp only) <;>
    repeat' first | rfl | apply failure_world | apply invoke_world | apply modify_world | apply global_world |
      apply statement_world | rw [action_world] | rw [failure_world] | split

theorem run_world (n : Nat) (s : State) : (run n s).world = s.world := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [run]; split <;> first | rfl | rw [ih, step_world]
end J2L.Import
