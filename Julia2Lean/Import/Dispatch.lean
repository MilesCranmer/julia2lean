import Lean.Elab.Tactic.Basic
import Julia2Lean.Runtime.Machine

namespace J2L.Import

open Lean Meta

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

/-! ## Ruling methods out by the names of their parameters' types

Few of the 300 methods of `iterate` fit a call. `mayMatch` rules out most of the others by comparing type names, for which it
has to read their signatures. The proofs about calls read them once, and then filter a list of names. -/

/-- What `mayMatch` reads in a signature: `paramNames` of each parameter, and whether any number of arguments can follow.
`none` if the signature is no plain tuple type. -/
abbrev Heads := Option (List (Option (List Nat)) × Bool)

def headsOf (w : World) (sig : JType) : Heads :=
  match (outerVars sig).2 with
  | .dt n ps => if n != w.wk.tuple then none else some (go (outerVars sig).1 ps)
  | _ => none
where
  go (vs : List TVar) : List TParam → List (Option (List Nat)) × Bool
    | [] => ([], false)
    | .ty (.vararg ..) :: _ => ([], true)
    | p :: ps => (paramNames w vs p :: (go vs ps).1, (go vs ps).2)

/-- `mayMatch` for these names. -/
def headsMatch : List (Option (List Nat)) → Bool → List (Option (List Nat)) → Bool
  | [], _, [] => true
  | [], more, _ :: _ => more
  | _ :: _, _, [] => false
  | h :: hs, more, c :: cs => namesFit h c && headsMatch hs more cs

def mayMatchRow (chains : List (Option (List Nat))) : Nat × Heads → Bool
  | (_, none) => true
  | (_, some (hs, more)) => headsMatch hs more chains

def headTable (w : World) (ids : List Nat) : List (Nat × Heads) :=
  ids.map fun id => (id, (w.methods[id]?).bind fun m => headsOf w m.sig)

/-- `headChain` with its recursion limit supplied separately. -/
def headChainAt (w : World) (fuel : Nat) (a : JType) : Option (List Nat) :=
  (match a with | .dt .. => some a | _ => none).bind (headChain.go w fuel)

private theorem go_eq (w : World) (vs : List TVar) (ps : List TParam) :
    ∀ cs, mayMatch.go w vs ps cs = headsMatch (headsOf.go w vs ps).1 (headsOf.go w vs ps).2 cs := by
  induction ps with
  | nil => intro cs; cases cs <;> rfl
  | cons p ps ih =>
    intro cs
    cases p with
    | val v => cases cs <;> simp [mayMatch.go, headsOf.go, headsMatch, ih]
    | ty t => cases t <;> cases cs <;> simp [mayMatch.go, headsOf.go, headsMatch, ih]

private theorem mayMatch_eq (w : World) (id : Nat) (sig : JType) (chains : List (Option (List Nat))) :
    mayMatch w sig chains = mayMatchRow chains (id, headsOf w sig) := by
  unfold mayMatch headsOf
  generalize (outerVars sig).2 = t
  cases t with
  | dt n ps => cases h : n != w.wk.tuple <;> simp [h, mayMatchRow, go_eq]
  | _ => rfl

private theorem foldlM_filter {α β : Type} (f : β → α → Result β) (p : α → Bool) (h : ∀ a, p a = false → ∀ b, f b a = .ok b) :
    ∀ (l : List α) (b : β), l.foldlM f b = (l.filter p).foldlM f b
  | [], _ => rfl
  | a :: l, b => by
    cases hp : p a with
    | true =>
      rw [List.filter_cons_of_pos hp, List.foldlM_cons, List.foldlM_cons]
      exact congrArg (f b a >>= ·) (funext fun b => foldlM_filter f p h l b)
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp]), List.foldlM_cons, h a hp b]
      exact foldlM_filter f p h l b

private theorem mostSpecific_filter (w : World) (ids : List Nat) (ts : List JType) :
    mostSpecific w ids ts =
      mostSpecific w (((headTable w ids).filter (mayMatchRow (ts.map (headChain w)))).map Prod.fst) ts := by
  have rows : ((headTable w ids).filter (mayMatchRow (ts.map (headChain w)))).map Prod.fst =
      ids.filter fun id => mayMatchRow (ts.map (headChain w)) (id, (w.methods[id]?).bind fun m => headsOf w m.sig) := by
    unfold headTable
    rw [List.filter_map, List.map_map]
    exact List.map_id _
  rw [rows]
  unfold mostSpecific
  dsimp only
  rw [foldlM_filter _ (fun id => mayMatchRow (ts.map (headChain w)) (id, (w.methods[id]?).bind fun m => headsOf w m.sig)) ?_ ids]
  intro id hid acc
  cases hm : w.methods[id]? with
  | none => simp [hm, mayMatchRow] at hid
  | some m =>
    have no : mayMatch w m.sig (ts.map (headChain w)) = false := by
      rw [mayMatch_eq w id]; simpa [hm] using hid
    simp [no, bind, Result.bind, pure]

/-- The proof reads the signatures of the methods `ids` in `table`, which other calls share, and tests only `few` of them. -/
theorem mostSpecific_of {w : World} {ids few : List Nat} {ts : List JType} {fuel : Nat} {table : List (Nat × Heads)}
    {chains : List (Option (List Nat))} {r : Nat × List Val} (hf : relationFuel w = fuel) (ht : headTable w ids = table)
    (hc : ts.map (headChainAt w fuel) = chains) (hi : (table.filter (mayMatchRow chains)).map Prod.fst = few)
    (h : mostSpecificAt w few ts fuel = .ok (some r)) : mostSpecific w ids ts = .ok (some r) := by
  subst hf ht hi
  have hc' : ts.map (headChain w) = chains := hc
  subst hc'
  rw [mostSpecific_filter]
  exact h

theorem dispatch_of {w : World} {heap : Heap} {f : Val} {args : List Val} {ts : List JType} {ids : List Nat} {r : Nat × List Val}
    (ht : (f :: args).mapM (dispatchType w heap) = .ok ts) (hc : candidateMethods w heap f = .ok ids)
    (hm : mostSpecific w ids ts = .ok (some r)) : dispatch w heap f args = .ok r := by
  unfold dispatch; rw [ht]; simp only [bind, Result.bind]; rw [hc]; simp only [hm]; rfl

end J2L.Import
