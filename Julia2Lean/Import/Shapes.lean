import Julia2Lean.Import.Execute

/-!
# Loop heads with more than one shape

The machine has a sum of tuples. The readable loop keeps the fields common to all
shapes outside the sum, so a counter shared by the shapes is still one variable.
-/

namespace J2L.Import

open Lean Meta

/-- The functions in a right-nested `Sum.elim`. Calls end with `Empty.elim`, loops
with the function for their last shape. -/
partial def sumBranches (body : Expr) : List Expr :=
  let body := body.consumeMData
  match body.getAppFnArgs with
  | (``Sum.elim, #[_, _, _, k, rest]) => k :: sumBranches rest
  | _ => if body.isLambda then [body] else []

/-- The shape and tuple at a loop head. The last alternative needs no injection. -/
def loopPayload (n : Nat) (x : Expr) : MetaM (Nat × Expr) := do
  let mut x := x
  for i in [0:n-1] do
    match x.getAppFnArgs with
    | (``Sum.inl, #[_, _, t]) => return (i, t)
    | (``Sum.inr, #[_, _, t]) => x := t
    | _ => throwError "unexpected loop state:{indentExpr x}"
  return (n-1, x)

/-- Choose the branch before reducing projections in a pass with known inputs. -/
def applyLoopBody (body x : Expr) : MetaM Expr := do
  let body := body.consumeMData
  if body.isLambda then return body.beta #[x]
  let arms := (sumBranches body).toArray
  let (i, x) ← loopPayload arms.size x
  return arms[i]!.beta #[x]

structure LoopLayout where
  /-- The fields of the readable state. For several shapes the first is the choice. -/
  types : List Expr
  names : Array (Option Name)
  /-- The fields in each alternative of the choice. -/
  varying : Array (List Expr) := #[]
  nothingAt : Option Nat := none

/-- Match common fields by slot name and type, using each occurrence once. Return
also the permutation of each tuple that puts its own fields before the common ones. -/
def alignShapes (rows : Array (Array (Option Name × Expr))) : LoopLayout × Array (Array Nat) := Id.run do
  let mut left := rows.map fun row => Array.range row.size
  let mut shared := rows.map fun _ => #[]
  for field in rows[0]! do
    if let some hits := (rows.zip left).mapM fun (row, ids) => ids.find? (row[·]! == field) then
      left := (left.zip hits).map fun (ids, i) => ids.erase i
      shared := (shared.zip hits).map fun (ids, i) => ids.push i
  let common := shared[0]!.map (rows[0]![·]!)
  let varying := (rows.zip left).map fun (row, ids) => ids.toList.map fun i => row[i]!.2
  let nothingAt := match varying with
    | #[[], [_]] => some 0
    | #[[_], []] => some 1
    | _ => none
  let tag := match nothingAt with
    | some i => mkApp (mkConst ``Maybe) varying[1-i]!.head!
    | none => (varying.pop.map prodTy).foldr sumE (prodTy varying.back!)
  let name := (rows.zip left).findSome? fun (row, ids) => ids[0]?.bind (row[·]!.1)
  let names := #[name] ++ common.map (·.1)
  let layout : LoopLayout := { types := tag :: common.toList.map (·.2), names, varying, nothingAt }
  return (layout, (left.zip shared).map fun (own, rest) => own ++ rest)

/-- Put a readable tuple into shape `i` of the readable loop. -/
def LoopLayout.pack (l : LoopLayout) (i : Nat) : MetaM Expr := do
  let own := l.varying[i]!
  let tag := l.types.head!
  let types := own ++ l.types.tail!
  withLocalDeclD `y (prodTy types) fun y => do
    let parts := types.zip (projections types y)
    let x := tupleE (parts.take own.length)
    let b := match l.nothingAt with
      | some j => if i == j then mkApp (mkConst ``Maybe.nothing) tag.appArg! else mkApp2 (mkConst ``Maybe.some) tag.appArg! x
      | none => injectShape tag l.varying.size i x
    mkLambdaFVars #[y] (tupleE ((tag, b) :: parts.drop own.length))

/-- One pass, taking cases on the varying field alone. -/
def LoopLayout.cases (l : LoopLayout) (R : Expr) (ys : Array Expr) (branch : Nat → Array Expr → Expr) : MetaM Expr := do
  let tag := l.types.head!
  let common := ys.extract 1 ys.size
  let arm (i : Nat) (x : Expr) := branch i ((projections l.varying[i]! x).toArray ++ common)
  if let some i := l.nothingAt then
    let α := tag.appArg!
    let k ← withLocalDeclD `x α fun x => mkLambdaFVars #[x] (arm (1-i) x)
    return mkApp5 (mkConst ``Maybe.casesOn [1]) α (.lam `_ tag R .default) ys[0]! (branch i common) k
  let cases ← l.varying.mapIdxM fun i types => withLocalDeclD `x (prodTy types) fun x => mkLambdaFVars #[x] (arm i x)
  return mkApp (onShapes tag R cases) ys[0]!

end J2L.Import
