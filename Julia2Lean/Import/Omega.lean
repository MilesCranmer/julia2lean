import Lean.Elab.Tactic.Omega

/-!
# `omega` with a bound

`omega` eliminates a number by combining each of its lower bounds with each of its upper bounds. With many facts the
combinations can multiply for hours and fill the memory, and none of Lean's limits applies inside its loops. This is the
procedure of Lean 4.34.1 (`Lean/Elab/Tactic/Omega/Core.lean` and `Frontend.lean`, Apache-2.0), except that it gives up before
such a step.
-/

namespace J2L.Import
open Lean Meta Lean.Elab.Tactic.Omega

/-- How many combinations of a lower with an upper bound one elimination may make. The proofs about `maximum` and nested loops need
up to 420. -/
def mostCombinations : Nat := 4000

mutual

private partial def eliminate (p : Problem) : OmegaM Problem := do
  if !p.possible || p.isEmpty then return p
  checkSystem "omega"
  let ⟨_, _, lower, upper, _, _⟩ ← Problem.fourierMotzkinSelect p.fourierMotzkinData
  if lower.length * upper.length > mostCombinations then throwError "too many inequalities for omega"
  solve (← p.fourierMotzkin)

private partial def solve (p : Problem) : OmegaM Problem := do
  if p.possible then eliminate (← p.solveEqualities) else return p

end

mutual

private partial def splitCases (m : MetaProblem) : OmegaM Expr := do
  let h :: rest := m.disjunctions | throwError "omega could not prove the goal"
  let_expr Or p q := ← whnfD (← inferType h) | throwError "not a disjunction"
  let left? ← Lean.Elab.Tactic.Omega.withoutModifyingState do withLocalDeclD `h₁ p fun h₁ => do
    let (m, new) ← { m with facts := [h₁], disjunctions := rest }.processFacts
    if new = 0 then return none
    return some (← mkLambdaFVars #[h₁] (← refuteFacts m))
  let some left := left? | splitCases { m with disjunctions := rest }
  withLocalDeclD `h₂ q fun h₂ => do
    let right ← mkLambdaFVars #[h₂] (← refuteFacts { m with facts := [h₂], disjunctions := rest })
    return mkApp6 (mkConst ``Or.elim) p q (mkConst ``False) h left right

/-- A proof of `False` from the facts of `m`. -/
partial def refuteFacts (m : MetaProblem) : OmegaM Expr := do
  let (m, _) ← m.processFacts
  guard m.facts.isEmpty
  let p ← eliminate m.problem
  match h₁ : p.possible, h₂ : p.proveFalse?, p.proveFalse?_spec with
  | true, _, _ => splitCases m
  | false, some proof, _ => instantiateMVars (← proof)
  | false, none, h₃ => by simp [h₁, h₂] at h₃

end

/-- From the tenth number on, `omega` leaves it to the kernel that `a` is entry `i` of its list of numbers. Then the kernel may
evaluate `a` before the list, and for an `a` such as `(n + 2 ^ 63) / 2 ^ 64` it counts to `2 ^ 63`. Prove it for a variable in
the place of `a`, which has nothing to evaluate. -/
def lookupsOfVariables (proof : Expr) : Expr :=
  proof.replace fun e => do
    let (``id, #[claim, _]) := e.getAppFnArgs | none
    let (``Eq, #[_, a, entry]) := claim.getAppFnArgs | none
    let (``Lean.Omega.Coeffs.get, #[numbers, i]) := entry.getAppFnArgs | none
    let list ← put (numbers.appArg!.liftLooseBVars 0 1) (← i.nat?)
    let x := mkBVar 0
    let claim := mkIntEq x (mkApp2 entry.getAppFn (mkApp numbers.appFn! list) i)
    return mkApp (.lam `x (mkConst ``Int) (mkApp2 (mkConst ``id [0]) claim (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Int) x)) .default) a
where
  /-- `list` with the variable as entry `i`. -/
  put (list : Expr) (i : Nat) : Option Expr := do
    let (``List.cons, #[_, a, rest]) := list.getAppFnArgs | none
    match i with
    | 0 => return mkApp2 list.appFn!.appFn! (mkBVar 0) rest
    | i + 1 => return mkApp2 list.appFn!.appFn! a (← put rest i)

/-- Close the goal `g`, which is `False`, with a contradiction in `facts`. -/
def omegaWithin (facts : List Expr) (g : MVarId) : MetaM Unit :=
  g.withContext do g.assign (lookupsOfVariables (← OmegaM.run (refuteFacts { facts }) {}))

end J2L.Import
