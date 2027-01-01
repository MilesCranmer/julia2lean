import Lean.Elab.Tactic
import Julia2Lean.Import.Readable

/-!
# Readable functions at the empty vector

Julia keeps one empty `Memory` for each type, and `Int[]` uses it. The run of a method on such a vector is not the run on a
vector with a memory of its own. `sameAtEmpty?` proves that both give the same readable function: it evaluates the function at
`#[]`, with a loop that ends at once replaced by its result. `grind` rules out what no number can satisfy, such as
`1 ≤ i ∧ i ≤ 0`.
-/

namespace J2L.Import

open Lean Meta

theorem whileLoop_once {X R : Type} {step : X → X ⊕ R} {x : X} {s : X ⊕ R} (h : step x = s) :
    whileLoop step x = Sum.elim (whileLoop step) some s := by
  rw [whileLoop, h]; cases s <;> rfl

theorem whileLoop?_once {X R : Type} {step : X → Option (X ⊕ R)} {x : X} {s : Option (X ⊕ R)} (h : step x = s) :
    whileLoop? step x = s.bind (Sum.elim (whileLoop? step) some) := by
  rw [whileLoop?, h]; rcases s with _ | (_ | _) <;> rfl

/-- A run that gives the readable result `b` gives `a` if they are equal. -/
theorem Same.at_empty {Z T : Type} {rel : Z → T → Prop} {m : Option T} {a b : Option Z} (h : a = b) (hr : Same rel m b) : Same rel m a :=
  h ▸ hr

def sharedMemoryGap : String :=
  "it looks at the memory behind a vector, which the vector's elements do not determine: all empty vectors made with `Int[]` or the \
    like share one. Use only the elements and the length"

/-- The machine integer `e` as a literal, if nothing in it is unknown. -/
def evaluateInteger (e : Expr) : Simp.SimpM Simp.Step := do
  if e.hasFVar || e.hasMVar || !e.isApp || e.isAppOf ``OfNat.ofNat || e.isAppOf ``Neg.neg then return .continue
  let type ← inferType e
  let some p := prims.find? fun p => type.isConstOf p.type | return .continue
  let some n := (← kw (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit p.width) (p.toBV e))).rawNatLit? | return .continue
  let value ← if p.signed && n ≥ 2 ^ (p.width - 1) then mkAppM ``Neg.neg #[← mkNumeral type (2 ^ p.width - n)] else mkNumeral type n
  return .visit { expr := value, proof? := asProof (← mkEq e value) (← mkEqRefl e) }

/-- Does every way through the result `s` of a loop's step leave the loop? -/
partial def leavesLoop (s : Expr) : Bool := match s.getAppFnArgs with
  | (``ite, #[_, _, _, a, b]) => leavesLoop a && leavesLoop b
  | (``Option.some, #[_, s]) => leavesLoop s
  | (``Option.none, _) | (``Sum.inr, _) => true
  | _ => false

/-- A loop that is over after its first pass. -/
def leaveLoop (e : Expr) : Simp.SimpM Simp.Step := do
  let (lemma_, X, R, step, x) ← match e.getAppFnArgs with
    | (``whileLoop, #[X, R, step, x]) => pure (``whileLoop_once, X, R, step, x)
    | (``whileLoop?, #[X, R, step, x]) => pure (``whileLoop?_once, X, R, step, x)
    | _ => return .continue
  let r ← Simp.simp (step.beta #[x])
  unless leavesLoop r.expr do return .continue
  let h := mkAppN (mkConst lemma_) #[X, R, step, x, r.expr, ← r.getProof' (step.beta #[x])]
  let some (_, _, e') := (← inferType h).eq? | return .continue
  return .visit { expr := e', proof? := h }

/-- `if q then f a else f b` for `f (if q then a else b)`, where `f` is a constructor or goes on with the result of a loop. So
two results that are equal look the same. -/
def moveIfOut (e : Expr) : Simp.SimpM Simp.Step := do
  let some head := e.getAppFn.constName? | return .continue
  unless (← isConstructorApp? e).isSome || head == ``Sum.elim || head == ``Option.bind do return .continue
  let args := e.getAppArgs
  let some i := args.findIdx? (·.isAppOfArity ``ite 5) | return .continue
  let #[α, q, inst, a, b] := args[i]!.getAppArgs | return .continue
  let f ← withLocalDeclD `x α fun x => do mkLambdaFVars #[x] (mkAppN e.getAppFn (args.set! i x))
  let β ← inferType e
  let e' := mkAppN (mkConst ``ite [1]) #[β, q, inst, f.beta #[a], f.beta #[b]]
  return .visit { expr := e', proof? := ← mkAppOptM ``apply_ite #[some α, some β, some f, some q, some inst, some a, some b] }

/-- A proof of `a = b`, two readable results without the names of imported functions. If there is none: both sides as far as they
can be evaluated. -/
def sameAtEmpty? (a b : Expr) : MetaM (Except (Expr × Expr) Expr) := do
  let mut thms ← getSimpTheorems
  for n in [``Array.getAt, ``Array.setAt] do thms ← thms.addDeclToUnfold n
  let ctx ← Simp.mkContext { decide := true } (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let methods := Simp.mkDefaultMethodsCore #[← Simp.getSimprocs]
  let methods := { methods with post := fun e => do
    for rule in [leaveLoop, moveIfOut, evaluateInteger] do
      let step ← rule e
      unless step matches .continue none do return step
    methods.post e }
  let evaluate (e : Expr) : MetaM Simp.Result := return (← Simp.main e ctx (methods := methods)).1
  let (x, y) := (← evaluate a, ← evaluate b)
  let same ← if ← withReducible (isDefEq x.expr y.expr) then mkEqRefl x.expr else
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq x.expr y.expr)
    try
      let ([], _) ← Lean.Elab.runTactic goal.mvarId! (← `(tactic| grind)) | return .error (x.expr, y.expr)
      instantiateMVars goal
    catch e => if e.isRuntime then throw e else return .error (x.expr, y.expr)
  return .ok (← mkEqTrans (← mkEqTrans (← x.getProof' a) same) (← mkEqSymm (← y.getProof' b)))

end J2L.Import
