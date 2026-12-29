import Lean.Elab.Tactic.Basic
import Julia2Lean.Runtime.Machine

namespace J2L.Import

open Lean Meta

/-- Only a method with code can enter a frame. This is a hint for finding an answer;
the proof checks the answer against the complete table, including untranslated methods. -/
def withCode (w : World) (ids : List Nat) : List Nat :=
  ids.filter fun id => match w.methods[id]? with
    | some m => m.body.isSome || !m.staged.isEmpty
    | none => false

/-- The same search with its recursion limit supplied separately. Computing the limit
traverses the entire type table, even for a call with just one candidate. -/
def mostSpecificAt (w : World) (ids : List Nat) (ts : List JType) (fuel : Nat) :
    Result (Option (Nat × List Val)) := by
  run_tac
    let #[w, ids, ts, fuel] ← (← getLCtx).getFVarIds.filterMapM fun id => do
      let d ← id.getDecl
      return if d.isImplementationDetail then none else some d.toExpr
      | throwError "unexpected dispatch parameters"
    let body := (← getConstInfo ``mostSpecific).value?.get!.beta #[w, ids, ts]
    let chain := (← getConstInfo ``headChain).value?.get!.beta #[w]
    let matchSig := (← getConstInfo ``matchSignatureTypes).value?.get!.beta #[w]
    let body := body.replace fun e =>
      if e.isAppOfArity ``headChain 1 then some chain
      else if e.isAppOfArity ``matchSignatureTypes 1 then some matchSig
      else none
    (← Elab.Tactic.getMainGoal).assign (body.replace fun e =>
      if e.isAppOfArity ``relationFuel 1 then some fuel else none)

theorem mostSpecific_of {w : World} {ids : List Nat} {ts : List JType} {fuel : Nat} {r : Nat × List Val}
    (hf : relationFuel w = fuel) (h : mostSpecificAt w ids ts fuel = .ok (some r)) :
    mostSpecific w ids ts = .ok (some r) := by
  subst fuel
  exact h

end J2L.Import
