import Julia2Lean.Import.Omega
import Julia2Lean.Runtime.Machine

/-!
# Deciding comparisons of machine numbers

The conditions on a path are about bytes: sums modulo `2 ^ 64`, offsets into memory, numbers read as signed or as
unsigned. `arithmetic?` puts them all in terms of natural numbers and integers, and calls `omega`.
-/

namespace J2L.Import

open Lean Meta

/-- While a run is explored: the environment without the theorems about it. The kernel checks those in the background, and
evaluation in the environment itself would wait for it. -/
initialize settledEnv : EnvExtension (Option Environment) ← registerEnvExtension (pure none) (asyncMode := .local)

def evaluationEnv : MetaM Environment := do
  let env ← getEnv
  return (settledEnv.getState env).getD env

def kw (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← evaluationEnv) (← getLCtx) e with
  -- A proof in `e` mentions one of the theorems.
  | .error (.unknownConstant ..) => ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  | r => ofExceptKernelException r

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

/-- A size as a machine number is at most the size: it is smaller if it does not fit. -/
theorem size_toInt_le (n : Nat) : (BitVec.ofNat 64 n).toInt ≤ n := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
theorem size_toNat_le (n : Nat) : (BitVec.ofNat 64 n).toNat ≤ n := Nat.mod_le _ _

theorem toInt_range (x : BitVec n) : -((2 ^ n : Nat) : Int) ≤ 2 * x.toInt ∧ 2 * x.toInt < (2 ^ n : Nat) := by
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

/-! A number of 64 bits that is not negative, read as signed, is a natural number without a remainder. -/

theorem negative_of_not_small (b : BitVec 64) (h : ¬b.toNat < 2 ^ 63) : b.toInt < 0 := by
  have := b.isLt
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

theorem natural_atom {b : BitVec 64} (h : b.toNat < 2 ^ 63) : b.toInt = b.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
theorem natural_int {b : BitVec 64} {n : Nat} (h : b.toNat = n) (hn : n < 2 ^ 63) : b.toInt = n := by
  subst h; exact natural_atom hn
theorem natural_named {a b : BitVec 64} {n : Nat} (hx : a = b) (h : b.toNat = n) : a.toNat = n := hx ▸ h
theorem natural_ofNat {n : Nat} (hn : n < 2 ^ 63) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; omega
theorem natural_ofInt {n : Nat} (hn : n < 2 ^ 63) : (BitVec.ofInt 64 (n : Int)).toNat = n := by
  rw [BitVec.ofInt_natCast]; exact natural_ofNat hn
theorem natural_add {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (h : m + n < 2 ^ 63) : (a + b).toNat = m + n := by
  rw [BitVec.toNat_add]; omega
theorem natural_sub {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (h : n ≤ m) : (a - b).toNat = m - n := by
  rw [BitVec.toNat_sub]; omega
theorem natural_mul {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (h : m * n < 2 ^ 63) : (a * b).toNat = m * n := by
  rw [BitVec.toNat_mul, ha, hb]; exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

theorem natural_shiftRight {a : BitVec 64} {m k K : Nat} (ha : a.toNat = m) (hk : 2 ^ k = K) : (a >>> k).toNat = m / K := by
  rw [BitVec.toNat_ushiftRight, ha, Nat.shiftRight_eq_div_pow, hk]
theorem natural_sdiv {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) :
    (a.sdiv b).toNat = m / n := by
  have h₁ : a.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  have h₂ : b.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  rw [BitVec.sdiv_eq, h₁, h₂]
  show (a.udiv b).toNat = m / n
  rw [← ha, ← hb]; exact BitVec.toNat_udiv
theorem natural_ite {c : Prop} [Decidable c] {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) :
    (if c then a else b).toNat = if c then m else n := by split <;> assumption
theorem toNat_clz_le (b : BitVec 64) : (BitVec.clz b).toNat ≤ 64 := BitVec.le_def.mp BitVec.clz_le

/-! Bounds that `omega` cannot find, because they are about powers of two. -/

theorem clz_ge {b : BitVec 64} {m k : Nat} (hm : b.toNat = m) (h : m < 2 ^ k) (hk : k ≤ 64) : 64 - k ≤ (BitVec.clz b).toNat := by
  subst hm
  have hc := toNat_clz_le b
  if hb : b = 0#64 then
    subst hb
    have : (BitVec.clz 0#64).toNat = 64 := by decide
    omega
  else
    have h' := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hb
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt h' h)
    omega
theorem natural_sign {b : BitVec 64} {n : Nat} (hb : b.toNat = n) (h : n < 2 ^ 63) : (b >>> 63).toNat = 0 := by
  rw [BitVec.toNat_ushiftRight, hb, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt h
theorem natural_shiftLeft {y n : Nat} (hy : y = n) (h : n ≤ 62) : (1#64 <<< y).toNat = 2 ^ n := by
  subst hy
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (by decide))
theorem twoPow_le {n k : Nat} (h : n ≤ k) : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h

theorem toNat_ite {n : Nat} {c : Prop} [Decidable c] (a b : BitVec n) : (if c then a else b).toNat = if c then a.toNat else b.toNat := by
  split <;> rfl
theorem toInt_ite {n : Nat} {c : Prop} [Decidable c] (a b : BitVec n) : (if c then a else b).toInt = if c then a.toInt else b.toInt := by
  split <;> rfl

def numberLemmas : List Name := [``toNat_ite, ``toInt_ite, ``toInt_ofInt_cond, ``BitVec.toNat_ofInt, ``BitVec.toNat_ofNat, ``BitVec.toNat_add, ``BitVec.toNat_sub,
  ``BitVec.toNat_mul, ``BitVec.toNat_neg, ``BitVec.toNat_setWidth, ``BitVec.toNat_shiftLeft, ``BitVec.toNat_ushiftRight,
  ``BitVec.toNat_udiv, ``BitVec.toNat_umod, ``BitVec.toNat_eq, ``BitVec.lt_def, ``BitVec.le_def, ``Nat.shiftLeft_eq, ``Nat.shiftRight_eq_div_pow,
  ``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.not_eq_true', ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``beq_iff_eq,
  ``Bool.not_eq_true, ``not_true_eq_false, ``not_false_eq_true, ``true_and, ``and_true, ``false_and, ``and_false, ``ge_iff_le, ``gt_iff_lt,
  ``Array.size_push, ``Array.size_pop, ``Array.size_extract, ``Array.size_append, ``Array.size_setIfInBounds, ``Array.size_map, ``List.size_toArray, ``List.length_map, ``List.length_nil, ``List.length_cons]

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

/-- The numbers of 64 bits that `p` reads or compares, except literals. -/
def machineNumbers (p : Expr) : MetaM (Array Expr) := do
  let is64 (n : Expr) : Bool := n.nat? == some 64
  let found ← subterms p fun e => match e.getAppFnArgs with
    | (``BitVec.toNat, #[n, _]) | (``BitVec.toInt, #[n, _]) => is64 n && !e.hasLooseBVars
    | (``Eq, #[α, _, _]) => α.isAppOfArity ``BitVec 1 && is64 α.appArg! && !e.hasLooseBVars
    | _ => false
  let numbers := found.flatMap fun e => if e.isAppOf ``Eq then #[e.appFn!.appArg!, e.appArg!] else #[e.appArg!]
  return (numbers.foldl (init := #[]) fun ns b => if ns.contains b then ns else ns.push b).filter (·.hasFVar)

initialize registerTraceClass `julia.arithmetic

/-- `k`, or `none` if it fails or takes too long. -/
def attempt? (k : MetaM (Option α)) : MetaM (Option α) := do
  let saved ← Meta.saveState
  let r ← tryCatchRuntimeEx (withTheReader Core.Context ({ · with maxHeartbeats := 40000000 }) (withCurrHeartbeats k)) fun e => do
    trace[julia.arithmetic] "failed: {e.toMessageData}"
    return none
  if r.isNone then saved.restore
  return r

/-- A proof of `False` for the numbers and hypotheses actually used by `omega`. -/
structure ArithmeticLemma where
  proof : Expr
  numbers : Array (Nat × Expr)
  premises : Array Expr

/-- The numerical facts of one path, indexed by the unknown numbers in them. -/
private structure NumberPath where
  facts : Array Expr := #[]
  byAtom : Std.HashMap Expr (Array Nat) := {}
  seen : Std.HashSet Expr := {}
  terms : Array Expr := #[]
  unsigned : Std.HashSet Expr := {}
  canonical : Lean.Meta.Canonicalizer.State := {}
  absurd : Option Expr := none
  deriving Inhabited

/-- What `simp` needs, and what it gave for the facts of a run so far. The rules have theorems of their own, so a run makes
them once and outside `attempt?`. -/
structure NumberRules where
  lemmas : SimpTheorems
  congr : SimpCongrTheorems
  simprocs : Simp.SimprocsArray
  unfolded : IO.Ref (Std.HashMap Expr (Expr × Std.HashSet Expr))
  facts : IO.Ref (Std.HashMap Expr Simp.Result)
  readings : IO.Ref (Std.HashMap Expr (Array Expr))
  atoms : IO.Ref (Std.HashMap Expr (Array Expr))
  forms : IO.Ref (Std.HashMap Expr Expr)
  paths : IO.Ref (Std.HashMap (Array Expr × Array (Expr × Array Expr)) NumberPath)
  proved : IO.Ref (Std.HashMap (Array Expr) (Array ArithmeticLemma))
  failed : IO.Ref (Std.HashSet (Array Expr))

def NumberRules.make (products : Bool) : MetaM NumberRules := do
  let mut lemmas : SimpTheorems := {}
  for n in numberLemmas do if products || n != ``BitVec.toNat_mul then lemmas ← lemmas.addConst n
  return {
    lemmas, congr := ← getSimpCongrTheorems, simprocs := #[← Simp.getSimprocs]
    unfolded := ← IO.mkRef {}, facts := ← IO.mkRef {}, atoms := ← IO.mkRef {}, readings := ← IO.mkRef {}
    forms := ← IO.mkRef {}, paths := ← IO.mkRef {}, proved := ← IO.mkRef {}, failed := ← IO.mkRef {} }

/-- `h` as a fact that `omega` understands. `equations` are values of machine numbers. -/
def NumberRules.fact (rules : NumberRules) (equations : Array (Expr × Array Expr)) (h : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType h)
  let (p, parts) ← match (← rules.unfolded.get)[ty]? with
    | some p => pure p
    | none => do
      let p ← unfoldNumbers ty
      let parts ← IO.mkRef ({} : Std.HashSet Expr)
      p.forEach' fun e => do
        if !e.hasFVar then return false
        parts.modify (·.insert e)
        return true
      let entry := (p, ← parts.get)
      rules.unfolded.modify (·.insert ty entry)
      pure entry
  let used := (equations.filter fun (b, _) => parts.contains b).flatMap (·.2)
  let key := mkAppN p used
  let r ← match (← rules.facts.get)[key]? with
    | some r => pure r
    | none => do
      let mut lemmas := rules.lemmas
      for e in used do
        lemmas ← lemmas.add (.other `value) #[] e (prio := 10000)
      -- Otherwise the kernel can unfold a word operation next to a large literal one successor at a time.
      let ctx ← Simp.mkContext (config := { implicitDefEqProofs := false }) (simpTheorems := #[lemmas]) (congrTheorems := rules.congr)
      let (r, _) ← simp p ctx (simprocs := rules.simprocs)
      rules.facts.modify (·.insert key r)
      pure r
  -- The proof of the proposition itself is local to the current path.
  match r.proof? with
  | some eq => return mkApp4 (mkConst ``Eq.mp [0]) p r.expr eq h
  | none => return mkApp2 (mkConst ``id [0]) r.expr h

/-- The unknown numbers left after `simp`. Keep the operations that `omega` looks through.
In particular, an array's length and an element read from it are two different numbers. -/
private partial def NumberRules.numberAtoms (rules : NumberRules) (p : Expr) : MetaM (Array Expr) := do
  if let some xs := (← rules.atoms.get)[p]? then return xs
  let found ← IO.mkRef #[]
  visit found p
  let xs ← found.get
  rules.atoms.modify (·.insert p xs)
  return xs
where
  visit (found : IO.Ref (Array Expr)) (e : Expr) : MetaM Unit := do
    unless e.hasFVar do return
    match e with
    | .mdata _ e => visit found e
    | .forallE _ a b _ => visit found a; unless b.hasLooseBVars do visit found b
    | _ =>
      match e.getAppFnArgs with
      | (``ite, #[_, c, _, a, b]) => visit found c; visit found a; visit found b
      | (``Not, #[a]) | (``Nat.succ, #[a]) | (``Int.negSucc, #[a]) | (``Int.toNat, #[a]) | (``Fin.val, #[_, a])
      | (``Int.natAbs, #[a]) | (``Neg.neg, #[_, _, a]) | (``Nat.cast, #[_, _, a]) => visit found a
      | (``And, #[a, b]) | (``Or, #[a, b]) | (``Iff, #[a, b]) | (``Eq, #[_, a, b]) | (``Ne, #[_, a, b])
      | (``LT.lt, #[_, _, a, b]) | (``LE.le, #[_, _, a, b]) | (``GT.gt, #[_, _, a, b]) | (``GE.ge, #[_, _, a, b])
      | (``Min.min, #[_, _, a, b]) | (``Max.max, #[_, _, a, b]) | (``Dvd.dvd, #[_, _, a, b])
      | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b])
      | (``HMul.hMul, #[_, _, _, _, a, b]) | (``HDiv.hDiv, #[_, _, _, _, a, b])
      | (``HMod.hMod, #[_, _, _, _, a, b]) | (``HPow.hPow, #[_, _, _, _, a, b])
      | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, b]) | (``HShiftRight.hShiftRight, #[_, _, _, _, a, b]) =>
        visit found a; visit found b
      | _ =>
        let ty ← inferType e
        if ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isAppOf ``Fin then
          found.modify fun xs => if xs.contains e then xs else xs.push e

/-- Bound variable `i` in this template stands for the `i`th atom of `p`. -/
private def NumberRules.form (rules : NumberRules) (p : Expr) : MetaM Expr := do
  if let some form := (← rules.forms.get)[p]? then return form
  let atoms ← rules.numberAtoms p
  let xs ← atoms.mapM fun _ => do return mkFVar (← mkFreshFVarId)
  let subst := Std.HashMap.ofList (atoms.zip xs).toList
  let form := (p.replace fun e => subst[e]?).abstract xs.reverse
  rules.forms.modify (·.insert p form)
  return form

/-- Two occurrences of `v[i]` with different proofs of the index bound still denote the same number.
Use the same notion of equality as `omega`, before selecting facts or generalizing their atoms. -/
private def NumberRules.canonical (rules : NumberRules) (facts : Array Expr) : Lean.Meta.Canonicalizer.CanonM (Array Expr) := do
  let mut names : Std.HashMap Expr Expr := {}
  let mut out := #[]
  for h in facts do
    let p ← inferType h
    let mut changed := false
    for x in ← rules.numberAtoms p do
      if x.isFVar then continue
      let y ← match names[x]? with
        | some y => pure y
        | none => canon x
      names := names.insert x y
      if x != y then changed := true
    if changed then
      out := out.push (mkApp2 (mkConst ``id [0]) (p.replace fun e => names[e]?) h)
    else out := out.push h
  return out

/-- Add a path's comparisons, or just the links needed for the negated goal. A signed
reading needs a range, and also its relation to the unsigned reading if both occur. -/
private def NumberRules.extendPath (rules : NumberRules) (path : NumberPath) (facts : Array Expr) (goal := false) :
    MetaM (NumberPath × Array Expr) := do
  let mut terms := path.terms
  let mut unsigned := path.unsigned
  for h in facts do
    let p ← inferType h
    let readings ← match (← rules.readings.get)[p]? with
      | some ts => pure ts
      | none => do
        let ts ← subterms p fun e => !e.hasLooseBVars &&
          (e.isAppOfArity ``BitVec.toInt 2 || e.isAppOfArity ``BitVec.toNat 2 ||
           e.isAppOfArity ``HAnd.hAnd 6 && (e.getArg! 0).isAppOf ``BitVec)
        rules.readings.modify (·.insert p ts)
        pure ts
    for t in readings do
      if t.isAppOf ``BitVec.toNat then unsigned := unsigned.insert t.appArg!
      else unless terms.contains t do terms := terms.push t
  let mut links := #[]
  for t in terms do
    let b := t.appArg!
    if path.terms.contains t && (t.isAppOf ``HAnd.hAnd || path.unsigned.contains b || !unsigned.contains b) then continue
    let link ← if t.isAppOf ``HAnd.hAnd then
        rules.fact #[] (mkApp3 (mkConst ``toNat_and_le) (t.getArg! 0).appArg! (t.getArg! 4) (t.getArg! 5))
      else
        -- `simp` can put the unsigned value of these in other terms.
        let both := unsigned.contains b ||
          [``BitVec.ofNat, ``BitVec.ofInt, ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``Neg.neg, ``BitVec.setWidth, ``HShiftLeft.hShiftLeft,
           ``HShiftRight.hShiftRight, ``HDiv.hDiv, ``HMod.hMod, ``ite].any b.isAppOf
        rules.fact #[] (mkApp2 (mkConst (if both then ``BitVec.toInt_eq_toNat_cond else ``toInt_range)) (t.getArg! 0) b)
    links := links.push link
    if let some size := size? b then
      links := links.push (mkApp2 (mkConst ``id [0]) (mkIntLE t (mkIntNatCast size)) (mkApp (mkConst ``size_toInt_le) size))
  for b in unsigned do
    if path.unsigned.contains b then continue
    if let some size := size? b then
      links := links.push (mkApp2 (mkConst ``id [0]) (mkNatLE (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) b) size) (mkApp (mkConst ``size_toNat_le) size))
  let (hs, canonical) ← Lean.Meta.Canonicalizer.CanonM.run (rules.canonical (facts ++ links)) (s := path.canonical)
  let mut path := { path with terms, unsigned, canonical }
  let mut negated := #[]
  for h in hs, i in [:hs.size] do
    let p ← inferType h
    if p.isConstOf ``False then return ({ path with absurd := some h }, #[])
    if goal && i < facts.size then
      negated := negated.push h
      continue
    if path.seen.contains p then continue
    if let some (_, x, y) := p.eq? then if x == y then continue
    let mut index := path.byAtom
    for x in ← rules.numberAtoms p do
      index := index.insert x ((index[x]?.getD #[]).push path.facts.size)
    path := { path with byAtom := index, seen := path.seen.insert p, facts := path.facts.push h }
  return (path, negated)
where
  size? (b : Expr) : Option Expr :=
    if b.isAppOfArity `J2L.Import.sizeBits 2 then some (mkApp2 (mkConst ``Array.size [0]) b.appFn!.appArg! b.appArg!) else none

/-- Follow an atom from the goal to facts about it, then to the other atoms in those facts. -/
private def NumberRules.connected (rules : NumberRules) (path : NumberPath) (negated : Array Expr) (all : Bool) :
    MetaM (Array Expr × Array Expr) := do
  let mut used := #[]
  for h in if all then path.facts else negated do
    for x in ← rules.numberAtoms (← inferType h) do unless used.contains x do used := used.push x
  if all then return (used, path.facts)
  let mut keep := #[]
  let mut seen : Std.HashSet Nat := {}
  let mut i := 0
  while hi : i < used.size do
    for j in path.byAtom[used[i]]?.getD #[] do
      if seen.contains j then continue
      seen := seen.insert j
      let h := path.facts[j]!
      keep := keep.push h
      for x in ← rules.numberAtoms (← inferType h) do unless used.contains x do used := used.push x
    i := i + 1
  return (used, keep)

open Lean.Elab.Tactic.Omega in
/-- A constraint can occur many times in the derivation of a contradiction. Its proof
uses the current list of atoms, which can grow differently in each case. -/
private def proveContradiction (facts : List Expr) : MetaM Expr := do
  OmegaM.run (cfg := {}) do
    let (m, _) ← ({facts} : MetaProblem).processFacts
    let assumptions ← m.problem.assumptions.mapM fun prove => do
      let last ← IO.mkRef (none : Option (Array Expr × Expr))
      let memo : OmegaM Expr := do
        let xs ← atoms
        if let some (prev, h) ← last.get then
          if xs == prev then return h
        let h ← prove
        last.set (some (xs, h))
        return h
      pure memo
    -- `connected` visits the goal's neighbours first. Omega prepends each new
    -- disjunction, so restore that order before it starts splitting cases.
    return lookupsOfVariables (← refuteFacts {m with problem := {m.problem with assumptions}, disjunctions := m.disjunctions.reverse})

/-- Generalize the numbers in the negated goal first, then those connected to them.
In a key, bound variable `i` stands for the `i`th number, even when more facts bring more numbers. -/
private def NumberRules.contradiction? (rules : NumberRules) (numbers negated known : Array Expr) : MetaM (Option Expr) := do
  let mut facts := negated ++ known
  -- On seeing `x.toNat`, `omega` adds this bound itself. On seeing a variable it cannot.
  for x in numbers do
    if let (``BitVec.toNat, #[w, b]) := x.getAppFnArgs then
      facts := facts.push (mkApp2 (mkConst ``BitVec.isLt) w b)
  let slots := Std.HashMap.ofList (numbers.zipIdx.map fun (x, i) => (x, mkBVar i)).toList
  let keys ← facts.mapM fun h => do
    let p ← inferType h
    let args := (← rules.numberAtoms p).map (slots[·]!)
    return (← rules.form p).instantiate args
  let goal := keys.extract 0 negated.size
  for answer in (← rules.proved.get)[goal]?.getD #[] do
    let args := answer.premises.filterMap fun p => facts[keys.idxOf p]?
    if args.size != answer.premises.size then continue
    if ← answer.numbers.anyM fun (i, ty) => do
        if i ≥ numbers.size then return true
        return (← inferType numbers[i]!) != ty then continue
    if (← getEnv).contains answer.proof.constName! then
      return some (mkAppN (mkAppN answer.proof (answer.numbers.map fun (i, _) => numbers[i]!)) args)
  if (← rules.failed.get).contains keys then return none
  let decls ← numbers.mapM fun x => do return (`n, ← inferType x)
  withLocalDeclsDND decls fun xs => do
    let props := keys.map (·.instantiate xs)
    withLocalDeclsDND (props.map (`h, ·)) fun hs => do
      let proof ← try proveContradiction hs.toList
        catch e =>
          rules.failed.modify (·.insert keys)
          throw e
      let proof := ShareCommon.shareCommon' (← instantiateMVars proof)
      let used := collectFVars {} proof
      let premises := (Array.range hs.size).filter fun i => used.fvarSet.contains hs[i]!.fvarId!
      let needed := premises.foldl (fun acc i => collectFVars acc props[i]!) {}
      let mut args := #[]
      let mut unused := #[]
      let mut zeros := #[]
      -- Omega's proof can mention numbers in its list of atoms even if no hypothesis uses them.
      for i in [:xs.size] do
        let id := xs[i]!.fvarId!
        if needed.fvarSet.contains id then args := args.push i
        else if used.fvarSet.contains id then
          let type := decls[i]!.2
          if type.isConstOf ``Nat || type.isConstOf ``Int then
            unused := unused.push xs[i]!
            zeros := zeros.push (if type.isConstOf ``Nat then mkNatLit 0 else toExpr (0 : Int))
          else args := args.push i
      let proof := if unused.isEmpty then proof else proof.replaceFVars unused zeros
      let binders := args.map (xs[·]!) ++ premises.map (hs[·]!)
      let type ← mkForallFVars binders (mkConst ``False)
      let value ← mkLambdaFVars binders proof
      let async := (settledEnv.getState (← getEnv)).isSome
      let lemma ← withOptions (Elab.async.set · async) do
        if type.hasFVar || value.hasFVar then
          mkAuxTheorem type value (kind? := some `_arithmetic)
        else
          let name ← mkAuxDeclName `_arithmetic
          addDecl (.thmDecl { name, levelParams := [], type, value })
          pure (mkConst name)
      if lemma.isConst then
        let answer : ArithmeticLemma := {
          proof := lemma
          numbers := args.map fun i => (i, decls[i]!.2)
          premises := premises.map (keys[·]!) }
        rules.proved.modify fun cache => cache.insert goal ((cache[goal]?.getD #[]).push answer)
      return some (mkAppN (mkAppN lemma (args.map (numbers[·]!))) (premises.map (facts[·]!)))

/-- Prove that `negated` contradicts the `facts`, all of them already in terms of integers and natural numbers.
Abstract the numbers before asking Omega, so the kernel never evaluates their definitions. -/
def NumberRules.contradicts? (rules : NumberRules) (facts : Array Expr) (negated : Expr) : MetaM (Option Expr) := do
  let (path, _) ← rules.extendPath {} facts
  let (path, negated) ← rules.extendPath path #[negated] (goal := true)
  if let some h := path.absurd then return some h
  -- A goal without numbers, such as `false = true`, asks whether the path is possible at all.
  let impossible ← negated.allM fun h => return (← rules.numberAtoms (← inferType h)).isEmpty
  let (numbers, facts) ← rules.connected path negated impossible
  trace[julia.arithmetic] "contradiction from {← (negated ++ facts).mapM (inferType ·)}"
  rules.contradiction? numbers negated facts

/-- A proposed strict upper bound on an unsigned word. -/
private def unsignedBound? (p : Expr) : Option (Expr × Expr × Nat) := do
  let (``Not, #[q]) := p.getAppFnArgs | none
  let (``LT.lt, #[_, _, x, k]) := q.getAppFnArgs | none
  let (``BitVec.toNat, #[w, b]) := x.getAppFnArgs | none
  return (w, b, ← k.nat?)

/-- Try to prove `goal` from the facts `known` and the values of the named numbers.
Without `products`, a product is an unknown number. With them, `omega` can need as many rounds as the modulus,
for example to find that `3 * n % 2 ^ 64 = 0` says nothing new, and no limit stops it. `rules` are for the same choice.
Each of the `equations` is a machine number and theorems about its value. -/
def arithmetic? (known : List Expr) (goal : Expr) (products := true) (rules : Option NumberRules := none)
    (equations : Array (Expr × Array Expr) := #[]) : MetaM (Option Expr) := withoutModifyingMCtx <| attempt? do
  let raw := known.toArray ++ (← namedNumbers).map (·.2.2)
  let g ← mkFreshExprSyntheticOpaqueMVar goal
  let before ← getLCtx
  let some g' ← g.mvarId!.falseOrByContra | return ← instantiateMVars g
  g'.withContext do
    let negated := (← getLCtx).foldl (init := #[]) fun hs d => if before.contains d.fvarId || d.isImplementationDetail then hs else hs.push d.toExpr
    let rules ← match rules with
      | some rules => pure rules
      | none => NumberRules.make products
    let isFact (h : Expr) : MetaM Bool := do isProp (← inferType h)
    let key := (raw, equations)
    let path ← match (← rules.paths.get)[key]? with
      | some path => pure path
      | none => do
        let facts ← (← raw.filterM isFact).mapM (rules.fact equations)
        let (path, _) ← rules.extendPath {} facts
        rules.paths.modify (·.insert key path)
        pure path
    let negated ← (← negated.filterM isFact).mapM fun h => do
      let h ← rules.fact equations h
      -- Ask about the sign in the same notation as the path, without introducing a conditional.
      let some (w, b, k) := unsignedBound? (← inferType h) | return h
      unless w.nat? == some 64 && k == 2 ^ 63 do return h
      let signed := mkApp2 (mkConst ``BitVec.toInt) w b
      unless path.byAtom.contains signed do return h
      return mkApp2 (mkConst ``negative_of_not_small) b h
    let (path, negated) ← rules.extendPath path negated (goal := true)
    if let some h := path.absurd then
      g'.assign h
    else
      let (numbers, relevant) ← rules.connected path negated (goal.isConstOf ``False)
      -- A free unsigned word can attain any value below its modulus.
      if relevant.isEmpty then
        if let #[h] := negated then
          if let some (w, b, k) := unsignedBound? (← inferType h) then
            if b.hasFVar && w.nat?.any (k < 2 ^ ·) then return none
      trace[julia.arithmetic] "{goal}\nfrom {← (relevant ++ negated).mapM (inferType ·)}"
      let some proof ← rules.contradiction? numbers negated relevant | return none
      g'.assign proof
    -- Omega repeats subproofs across cases. Keep one copy and release the tactic's metavariables.
    return some (ShareCommon.shareCommon' (← instantiateMVars g))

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
