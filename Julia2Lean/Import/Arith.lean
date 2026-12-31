import Lean.Elab.Tactic.Omega
import Julia2Lean.Runtime.Machine

/-!
# Deciding comparisons of machine numbers

The conditions on a path are about bytes: sums modulo `2 ^ 64`, offsets into memory, numbers read as signed or as
unsigned. `arithmetic?` puts them all in terms of natural numbers and integers, and calls `omega`.
-/

namespace J2L.Import

open Lean Meta

def kw (e : Expr) : MetaM Expr := do
  ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)

/-- The subterms of `e` with the property `p`, except those inside a term with the property `sealed`. -/
def subterms (e : Expr) (p : Expr → Bool) (sealed : Expr → Bool := fun _ => false) : MetaM (Array Expr) := do
  let found ← IO.mkRef #[]
  e.forEach' fun e => do
    if p e then found.modify fun es => if es.contains e then es else es.push e
    return !sealed e
  found.get

/-! ## Named numbers

The run goes on after a computed number for every number in its place. A hypothesis says what the name stands for. -/

def standsFor : Name := `stands_for

/-- The named numbers: the variable, its value and a proof that they are equal, oldest first. -/
def namedNumbers : MetaM (Array (Expr × Expr × Expr)) := do
  return (← getLCtx).foldl (init := #[]) fun found d =>
    if d.userName != standsFor then found else match d.type.eq? with
      | some (_, x, value) => found.push (x, value, d.toExpr)
      | none => found

/-! ## In terms of `Nat` and `Int` -/

theorem toInt_ofInt_cond (n : Nat) (i : Int) : (BitVec.ofInt n i).toInt =
    if 2 * (i % (2 ^ n : Nat)).toNat < 2 ^ n then ((i % (2 ^ n : Nat)).toNat : Int) else ((i % (2 ^ n : Nat)).toNat : Int) - (2 ^ n : Nat) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]

theorem toNat_and_le (a b : BitVec n) : (a &&& b).toNat ≤ a.toNat ∧ (a &&& b).toNat ≤ b.toNat := by
  rw [BitVec.toNat_and]
  exact ⟨Nat.and_le_left, Nat.and_le_right⟩

def numberLemmas : List Name := [``toInt_ofInt_cond, ``BitVec.toNat_ofInt, ``BitVec.toNat_ofNat, ``BitVec.toNat_add, ``BitVec.toNat_sub,
  ``BitVec.toNat_mul, ``BitVec.toNat_neg, ``BitVec.toNat_setWidth, ``BitVec.toNat_shiftLeft, ``BitVec.toNat_ushiftRight,
  ``BitVec.toNat_udiv, ``BitVec.toNat_umod, ``BitVec.toNat_eq, ``BitVec.lt_def, ``BitVec.le_def, ``Nat.shiftLeft_eq, ``Nat.shiftRight_eq_div_pow,
  ``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.not_eq_true', ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``beq_iff_eq,
  ``Bool.not_eq_true, ``ge_iff_le, ``gt_iff_lt]

/-- `e` with the interpreter's own functions on numbers replaced by what they compute. -/
def unfoldNumbers (e : Expr) : MetaM Expr := do
  let left ← IO.mkRef 200
  Meta.transform e (pre := fun e => do
    let .const n _ := e.getAppFn | return .continue
    unless (`J2L).isPrefixOf n && !e.hasLooseBVars do return .continue
    let ty ← whnfR (← inferType e)
    unless ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isAppOf ``BitVec do return .continue
    if !e.hasFVar then return .done (← literal ty e)
    if (← left.get) == 0 || (← isRecursiveDefinition n) then return .continue
    left.modify (· - 1)
    let some e' ← unfoldDefinition? e | return .continue
    return .visit (← whnfCore e'))
where
  literal (ty e : Expr) : MetaM Expr := do
    if ty.isConstOf ``Nat then if let some n := (← kw e).rawNatLit? then return mkNatLit n
    return e

/-- `h` as a fact that `omega` understands. -/
def numberFact (ctx : Simp.Context) (simprocs : Simp.SimprocsArray) (h : Expr) : MetaM Expr := do
  let p ← unfoldNumbers (← instantiateMVars (← inferType h))
  let (r, _) ← simp p ctx (simprocs := simprocs)
  let h := mkApp2 (mkConst ``id [0]) p h
  match r.proof? with
  | some eq => mkEqMP eq h
  | none => return mkApp2 (mkConst ``id [0]) r.expr h

initialize registerTraceClass `julia.arithmetic

/-- `k`, or `none` if it fails or takes too long. -/
def attempt? (k : MetaM (Option α)) : MetaM (Option α) := do
  let saved ← Meta.saveState
  let r ← tryCatchRuntimeEx (withTheReader Core.Context ({ · with maxHeartbeats := 40000000 }) (withCurrHeartbeats k)) fun e => do
    trace[julia.arithmetic] "failed: {e.toMessageData}"
    return none
  if r.isNone then saved.restore
  return r

/-- Try to prove `goal` from the facts `known` and the values of the named numbers.
Without `products`, a product is an unknown number. With them, `omega` can need as many rounds as the modulus,
for example to find that `3 * n % 2 ^ 64 = 0` says nothing new, and no limit stops it. -/
def arithmetic? (known : List Expr) (goal : Expr) (products := true) : MetaM (Option Expr) := attempt? do
  -- Only what shares variables with the goal, or with a fact that does.
  let mut todo := known.toArray ++ (← namedNumbers).map (·.2.2)
  let mut facts := #[]
  if goal.isConstOf ``False then facts := todo else
    let mut used := collectFVars {} goal
    let mut more := true
    while more do
      more := false
      for h in todo do
        let p ← inferType h
        if p.hasAnyFVar used.fvarSet.contains then
          facts := facts.push h
          used := collectFVars used p
          todo := todo.erase h
          more := true
  let g ← mkFreshExprSyntheticOpaqueMVar goal
  let before ← getLCtx
  let some g' ← g.mvarId!.falseOrByContra | return ← instantiateMVars g
  g'.withContext do
    let negated := (← getLCtx).foldl (init := #[]) fun hs d => if before.contains d.fvarId || d.isImplementationDetail then hs else hs.push d.toExpr
    let mut lemmas : SimpTheorems := {}
    for n in numberLemmas do if products || n != ``BitVec.toNat_mul then lemmas ← lemmas.addConst n
    let ctx ← Simp.mkContext (simpTheorems := #[lemmas]) (congrTheorems := ← getSimpCongrTheorems)
    let simprocs := #[← Simp.getSimprocs]
    let facts ← (facts ++ negated).filterMapM fun h => do
      unless ← isProp (← inferType h) do return none
      some <$> numberFact ctx simprocs h
    -- A number read as signed, from the same one read as unsigned, and the bounds of a masked number.
    let mut terms : Array Expr := #[]
    for h in facts do
      for t in ← subterms (← inferType h) fun e => !e.hasLooseBVars &&
          (e.isAppOfArity ``BitVec.toInt 2 || e.isAppOfArity ``HAnd.hAnd 6 && (e.getArg! 0).isAppOf ``BitVec) do
        unless terms.contains t do terms := terms.push t
    let links ← terms.mapM fun t => numberFact ctx simprocs <| if t.isAppOf ``HAnd.hAnd
      then mkApp3 (mkConst ``toNat_and_le) (t.getArg! 0).appArg! (t.getArg! 4) (t.getArg! 5)
      else mkApp2 (mkConst ``BitVec.toInt_eq_toNat_cond) (t.getArg! 0) (t.getArg! 1)
    trace[julia.arithmetic] "{goal}\nfrom {← (facts ++ links).mapM (inferType ·)}"
    if let some h ← (facts ++ links).findM? fun h => return (← inferType h).isConstOf ``False then
      g'.assign h
    else
      Lean.Elab.Tactic.Omega.omega (facts ++ links).toList g' {}
    return some (← instantiateMVars g)

/-! ## Small ranges -/

/-- The largest range that is worth a path for each number. -/
def smallRange : Nat := 64

/-- If the known facts leave at most `smallRange` values for the machine number `x`, read as signed: the least and the greatest. -/
def range? (known : List Expr) (x : Expr) : MetaM (Option (Int × Int)) := do
  let value ← mkAppM ``BitVec.toInt #[x]
  let atMost (n : Int) : MetaM Bool := return (← arithmetic? known (← mkAppM ``LE.le #[value, toExpr n])).isSome
  let atLeast (n : Int) : MetaM Bool := return (← arithmetic? known (← mkAppM ``LE.le #[toExpr n, value])).isSome
  let far : Int := 4096
  unless (← atMost far) && (← atLeast (-far)) do return none
  -- The bound is somewhere in `[no, yes]`.
  let rec search (yes no : Int) (holds : Int → MetaM Bool) : Nat → MetaM Int
    | 0 => return yes
    | n+1 => do
      if (yes - no).natAbs ≤ 1 then return yes
      let middle := (yes + no) / 2
      if ← holds middle then search middle no holds n else search yes middle holds n
  let high ← search far (-far - 1) atMost 20
  let lowest := high - smallRange + 1
  unless ← atLeast lowest do return none
  return some (← search lowest (high + 1) atLeast 20, high)

end J2L.Import
