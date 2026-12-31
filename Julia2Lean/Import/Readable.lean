import Julia2Lean.Import.Execute
import Julia2Lean.Import.Result

/-!
# Readable functions

`Execute.lean` says what a call does in terms of the machine's bytes. This file turns that
into a Lean function on `Int64`, `Bool` and the like, and proves that both say the same.
The function is a guess; the kernel checks the proof.
-/

namespace J2L.Import

open Lean Meta

/-! ## Julia's integer types and Lean's -/

structure Prim where
  type : Name
  width : Nat
  signed : Bool
  field : Name
  deriving Inhabited, BEq

def prims : List Prim := [
  ⟨``Int8, 8, true, ``WellKnown.int8⟩, ⟨``Int16, 16, true, ``WellKnown.int16⟩, ⟨``Int32, 32, true, ``WellKnown.int32⟩,
  ⟨``Int64, 64, true, ``WellKnown.int64⟩, ⟨``UInt8, 8, false, ``WellKnown.uint8⟩, ⟨``UInt16, 16, false, ``WellKnown.uint16⟩,
  ⟨``UInt32, 32, false, ``WellKnown.uint32⟩, ⟨``UInt64, 64, false, ``WellKnown.uint64⟩]

def prim (width : Nat) (signed : Bool) : Option Prim := prims.find? fun p => p.width == width && p.signed == signed

def Prim.E (p : Prim) : Expr := mkConst p.type
def Prim.toBV (p : Prim) (x : Expr) : Expr := mkApp (mkConst (p.type ++ `toBitVec)) x
def Prim.ofBV (p : Prim) (x : Expr) : Expr := mkApp (mkConst (p.type ++ `ofBitVec)) x
def Prim.name (p : Prim) : String := p.type.toString

/-- The Lean conversion from `p` to `q`; the identity if they are the same. -/
def Prim.to (p q : Prim) (x : Expr) : Expr :=
  if p == q then x else mkApp (mkConst (p.type ++ Name.mkSimple s!"to{q.name}")) x

/-- A number type or `Bool`. -/
inductive Ty where
  | int (p : Prim)
  | float64
  | float32
  | bool
  /-- The number of `muladd`s so far. -/
  | count

def Ty.E : Ty → Expr
  | .int p => p.E
  | .float64 => mkConst ``Float
  | .float32 => mkConst ``Float32
  | .bool => mkConst ``Bool
  | .count => mkConst ``Nat

/-- The byte or bytes that store `x`. -/
def Ty.stored (t : Ty) (x : Expr) : Expr :=
  match t with
  | .int p => p.toBV x
  | .float64 => mkApp (mkConst ``UInt64.toBitVec) (mkApp (mkConst ``Float.toBits) x)
  | .float32 => mkApp (mkConst ``UInt32.toBitVec) (mkApp (mkConst ``Float32.toBits) x)
  | .bool => storedBool x
  | .count => x

/-- The Lean type for a Julia type `JType.dt k []`, or for the number of `muladd`s, whose tag is `Nat`. -/
def tyFor? (w tag : Expr) : MetaM (Option Ty) := do
  if tag.isConstOf ``Nat then return some .count
  let (``JType.dt, #[k, _]) := tag.getAppFnArgs | return none
  let is (field : Name) : MetaM Bool := do
    return (Kernel.isDefEq (← getEnv) (← getLCtx) k (mkApp (mkConst field) (mkApp (mkConst ``World.wk) w))) matches .ok true
  if ← is ``WellKnown.bool then return some .bool
  if ← is ``WellKnown.float64 then return some .float64
  if ← is ``WellKnown.float32 then return some .float32
  return (← prims.findM? fun p => is p.field).map .int

def numeral (p : Prim) (k : Int) : MetaM Expr := do
  if p.signed && k == 2 ^ (p.width - 1) - 1 && p.width > 8 then return mkConst (p.type ++ `maxValue)
  if p.signed && k == -2 ^ (p.width - 1) && p.width > 8 then return mkConst (p.type ++ `minValue)
  if k < 0 then mkAppM ``Neg.neg #[← mkNumeral p.E k.natAbs] else mkNumeral p.E k.natAbs

/-- Candidate decimal notation. The kernel checks it against the original bits. -/
def floatLiteral (wide : Bool) (k : Nat) (original : Expr) : MetaM Expr := do
  let ty := if wide then ``Float else ``Float32
  let u := if wide then ``UInt64 else ``UInt32
  let x := if wide then Float.ofBits (UInt64.ofNat k) else (Float32.ofBits (UInt32.ofNat k)).toFloat
  if x.isNaN then return mkConst (ty ++ `nan)
  let neg := k ≥ 2 ^ (if wide then 63 else 31)
  let value ← if x.isInf then pure (mkConst (ty ++ `inf)) else do
    let i := x.abs.toUInt64.toNat
    mkAppOptM ``OfScientific.ofScientific #[some (mkConst ty), none, some (mkRawNatLit (10*i)),
      some (toExpr true), some (mkRawNatLit 1)]
  let value ← if neg then mkAppM ``Neg.neg #[value] else pure value
  if (Kernel.isDefEq (← getEnv) (← getLCtx) original value) matches .ok true then return value
  return mkApp (mkConst (ty ++ `ofBits)) (← mkNumeral (mkConst u) k)

/-- `e` without the metadata that Lean's own definitions carry, such as `@&`. -/
partial def dropAnnotations (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ e => some (dropAnnotations e)
    | _ => none

/-! ## Shifts by a variable amount -/

theorem shiftLeft_eq {n : Nat} {a a' : BitVec n} {k k' : BitVec n} {j : Nat} (ha : a = a') (hk : k = k')
    (hj : k.toNat = j) (h : j < n) (hn : 2 * n < 2 ^ n) : a <<< j = a' <<< (k'.smod (BitVec.ofNat n n)) := by
  subst ha hk hj; rw [smod_width k h hn]; rfl
theorem sshiftRight_eq {n : Nat} {a a' : BitVec n} {k k' : BitVec n} {j : Nat} (ha : a = a') (hk : k = k')
    (hj : k.toNat = j) (h : j < n) (hn : 2 * n < 2 ^ n) : a.sshiftRight j = a'.sshiftRight' (k'.smod (BitVec.ofNat n n)) := by
  subst ha hk hj; rw [smod_width k h hn]; rfl
theorem shiftLeft_eq_unsigned {n : Nat} {a a' : BitVec n} {k k' : BitVec n} {j : Nat} (ha : a = a') (hk : k = k')
    (hj : k.toNat = j) (h : j < n) (hn : 2 * n < 2 ^ n) : a <<< j = a' <<< (k' % BitVec.ofNat n n) := by
  subst ha hk hj; rw [umod_width k h hn]; rfl
theorem ushiftRight_eq {n : Nat} {a a' : BitVec n} {k k' : BitVec n} {j : Nat} (ha : a = a') (hk : k = k')
    (hj : k.toNat = j) (h : j < n) (hn : 2 * n < 2 ^ n) : a >>> j = a' >>> (k' % BitVec.ofNat n n) := by
  subst ha hk hj; rw [umod_width k h hn]; rfl

theorem ite_congr' {α : Type} {q q' : Prop} [Decidable q] [Decidable q'] {a b a' b' : α}
    (hq : q ↔ q') (h₁ : a = a') (h₂ : b = b') : (if q then a else b) = if q' then a' else b' := by
  subst h₁ h₂; by_cases h : q
  · rw [ite_eq_left h, ite_eq_left (hq.mp h)]
  · rw [ite_eq_right h, ite_eq_right ((not_congr hq).mp h)]

theorem stored_ite {α β : Type} (f : α → β) {q : Prop} [Decidable q] {x y : α} :
    (if q then f x else f y) = f (if q then x else y) := by split <;> rfl

/-! ## Typed terms -/

/-- `h : e = e'`, seen as a proof of `a = b`, which is the same once evaluated. -/
def castEq (a b h : Expr) : MetaM Expr := return mkApp2 (mkConst ``id [0]) (← mkEq a b) h

def iffRefl (q : Expr) : Expr := mkApp (mkConst ``Iff.refl) q

def iteE (ty q a b : Expr) : MetaM Expr := do
  return mkAppN (mkConst ``ite [1]) #[ty, q, ← synthInstance (mkApp (mkConst ``Decidable) q), a, b]

/-- Facts of the current path, about payloads. -/
abbrev Facts := List Expr

/-- Prove `goal`, about natural numbers, from the facts of the path. -/
def byArith? (facts : Facts) (goal : Expr) : MetaM (Option Expr) := do
  let g ← mkFreshExprMVar goal
  try
    let some g' ← g.mvarId!.falseOrByContra | return ← instantiateMVars g
    g'.withContext do Lean.Elab.Tactic.Omega.omega (facts ++ (← getLocalHyps).toList) g' {}
    return some (← instantiateMVars g)
  catch _ => return none

mutual

/-- Render closed floating literals and conversions without exposing storage operations. -/
partial def floatTerms (e : Expr) : MetaM Expr := do
  Meta.transform e (post := fun t => do
    let (f, #[a]) := t.getAppFnArgs | return .continue
    if f == ``read64 || f == ``read32 then
      if let some ⟨_, v⟩ ← getBitVecValue? a then return .done (← floatLiteral (f == ``read64) v.toNat t)
    if f == ``Float.ofModel || f == ``Float32.ofModel then
      let (g, #[i]) := a.getAppFnArgs | return .continue
      unless g == ``Float.Model.ofInt || g == ``Float32.Model.ofInt do return .continue
      let signed := i.isAppOf ``BitVec.toInt
      let v := if i.isAppOf ``Int.ofNat || i.isAppOf ``Nat.cast then i.appArg! else i
      let (_, #[n,b]) := v.getAppFnArgs | return .continue
      unless signed || v.isAppOf ``BitVec.toNat do return .continue
      let some width ← getNatValue? n | return .continue
      let some p := prim width signed | return .continue
      let (x, _) ← liftInt p [] b
      let out := mkApp (mkConst (p.type ++ (if f == ``Float.ofModel then `toFloat else `toFloat32))) x
      if (Kernel.isDefEq (← getEnv) (← getLCtx) t out) matches .ok true then return .done out
    return .continue)

/-- The payload `e` as a number of type `p`: `x`, with a proof of `e = x.toBitVec`. -/
partial def liftInt (p : Prim) (facts : Facts) (e : Expr) : MetaM (Expr × Expr) := do
  let done (x h : Expr) : MetaM (Expr × Expr) := return (x, ← castEq e (p.toBV x) h)
  let rfl' (x : Expr) := do done x (← mkEqRefl e)
  if let some ⟨n, v⟩ ← getBitVecValue? e then
    if n == p.width then return ← rfl' (← numeral p (if p.signed then v.toInt else v.toNat))
  let other := (prims.find? fun q => q.width == p.width && q.signed != p.signed).get!
  -- `e` is a number of type `q`, of the same width.
  let via (q : Prim) : MetaM (Expr × Expr) := do
    let (x, h) ← liftInt q facts e
    done (q.to p x) h
  let signed := if p.signed then p else other
  let unsigned := if p.signed then other else p
  let bin (q : Prim) (op : Name) (a b : Expr) : MetaM (Expr × Expr) := do
    if q != p then return ← via q
    let (x, hx) ← liftInt p facts a
    let (y, hy) ← liftInt p facts b
    let h ← mkCongr (← mkCongrArg e.appFn!.appFn! hx) hy
    done (← mkAppM op #[x, y]) h
  let un (op : Name) (a : Expr) : MetaM (Expr × Expr) := do
    let (x, hx) ← liftInt p facts a
    done (← mkAppM op #[x]) (← mkCongrArg e.appFn! hx)
  -- `a` shifted by the natural number `k`.
  let shift (q : Prim) (op lem : Name) (a k : Expr) : MetaM (Expr × Expr) := do
    if q != p then return ← via q
    if let some k' ← getNatValue? k then
      let (x, hx) ← liftInt p facts a
      let h ← withLocalDeclD `a (← inferType a) fun v => do mkCongrArg (← mkLambdaFVars #[v] (e.replace fun s => if s == a then some v else none)) hx
      return ← done (← mkAppM op #[x, ← numeral p k']) h
    let (``BitVec.toNat, #[m, j]) := k.getAppFnArgs | return ← raw
    let some m ← getNatValue? m | return ← raw
    let n := mkNatLit p.width
    let some lt ← byArith? facts (← mkAppM ``LT.lt #[k, n]) | return ← raw
    let small ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit (2 * p.width), ← mkAppM ``HPow.hPow #[mkNatLit 2, n]])
    let (j', hj) ← if m == p.width then pure (j, ← mkEqRefl k)
      else if p.signed then do
        let small' ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit (2 * p.width), ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit m]])
        pure (mkApp3 (mkConst ``BitVec.signExtend) (mkNatLit m) n j, ← mkAppM ``signExtend_small #[j, lt, small, small'])
      else pure (mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit m) n j, ← mkAppM ``setWidth_small #[j, lt, small])
    let (x, hx) ← liftInt p facts a
    let (y, hy) ← liftInt p facts j'
    done (← mkAppM op #[x, y]) (← mkAppM lem #[hx, hy, hj, lt, small])
  match e.getAppFnArgs with
  | (``BitVec.ofInt, #[n, i]) =>
    let (``truncated, #[signed, widthOut, m, b, frozen]) := i.getAppFnArgs | raw
    let some width ← getNatValue? m | raw
    unless width == 64 || width == 32 do return ← raw
    let lem := mkConst (if width == 64 then ``truncated_read64 else ``truncated_read32)
    let matchesFrozen (f : Expr) : MetaM Bool := do
      return (Kernel.isDefEq (← getEnv) (← getLCtx) frozen f) matches .ok true
    for target in [``FloatIntTarget.x86_64, ``FloatIntTarget.aarch64] do
      let mut h := mkApp4 lem (mkConst target) signed widthOut b
      let some (_, lhs, rhs) := (← inferType h).eq? | throwError "not an equation"
      unless ← matchesFrozen lhs.appArg! do
        -- `lift` can simplify the sign and fraction tests in the AArch64 choice.
        let f ← unfoldDefinition lhs.appArg!
        let s ← simpWith [] f
        unless ← matchesFrozen s.expr do continue
        h ← mkEqTrans (← mkCongrArg lhs.appFn! (← mkEqSymm (← s.getProof' f))) h
      let r ← simpWith [] (dropAnnotations rhs)
      let j ← floatTerms r.expr
      let y := mkApp (mkConst (p.type ++ `ofInt)) j
      let proof ← mkCongrArg e.appFn! (← mkEqTrans h (← r.getProof' rhs))
      if p.signed then return ← done y proof
      return ← done y (← mkEqTrans proof (mkApp2 (mkConst ``unsigned_ofInt_bits) n j))
    raw
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin p ``HAdd.hAdd a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) => bin p ``HSub.hSub a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => bin p ``HMul.hMul a b
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) => bin p ``HAnd.hAnd a b
  | (``HOr.hOr, #[_, _, _, _, a, b]) => bin p ``HOr.hOr a b
  | (``HXor.hXor, #[_, _, _, _, a, b]) => bin p ``HXor.hXor a b
  | (``Neg.neg, #[_, _, a]) => un ``Neg.neg a
  | (``Complement.complement, #[_, _, a]) => un ``Complement.complement a
  | (``BitVec.cpop, #[_, a]) => un (p.type ++ `countOnes) a
  | (``BitVec.clz, #[_, a]) => un (p.type ++ `leadingZeros) a
  | (``BitVec.ctz, #[_, a]) => un (p.type ++ `trailingZeros) a
  | (``swap16, #[a]) | (``swap32, #[a]) | (``swap64, #[a]) => un (p.type ++ `byteSwap) a
  | (``BitVec.sdiv, #[_, a, b]) => bin signed ``HDiv.hDiv a b
  | (``BitVec.srem, #[_, a, b]) => bin signed ``HMod.hMod a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => bin unsigned ``HDiv.hDiv a b
  | (``HMod.hMod, #[_, _, _, _, a, b]) => bin unsigned ``HMod.hMod a b
  | (``HShiftLeft.hShiftLeft, #[_, .const ``Nat _, _, _, a, k]) =>
    shift p ``HShiftLeft.hShiftLeft (if p.signed then ``shiftLeft_eq else ``shiftLeft_eq_unsigned) a k
  | (``HShiftRight.hShiftRight, #[_, .const ``Nat _, _, _, a, k]) => shift unsigned ``HShiftRight.hShiftRight ``ushiftRight_eq a k
  | (``BitVec.sshiftRight, #[_, a, k]) => shift signed ``HShiftRight.hShiftRight ``sshiftRight_eq a k
  | (``BitVec.signExtend, #[n, _, a]) =>
    if !p.signed then return ← via signed
    let some n ← getNatValue? n | raw
    let some q := prim n true | raw
    let (x, h) ← liftInt q facts a
    done (q.to p x) (← mkCongrArg e.appFn! h)
  | (``BitVec.setWidth, #[n, _, a]) =>
    if p.signed then return ← via unsigned
    let some n ← getNatValue? n | raw
    let some q := prim n false | raw
    let (x, h) ← liftInt q facts a
    done (q.to p x) (← mkCongrArg e.appFn! h)
  | (``ite, #[_, q, inst, a, b]) =>
    let (q', hq) ← liftCond facts q
    let (x, hx) ← liftInt p facts a
    let (y, hy) ← liftInt p facts b
    let inst' ← synthInstance (mkApp (mkConst ``Decidable) q')
    let h ← mkAppOptM ``ite_congr' #[none, some q, some q', some inst, some inst', none, none, none, none, some hq, some hx, some hy]
    let f := mkConst (p.type ++ `toBitVec)
    let h' ← mkAppOptM ``stored_ite #[none, none, some f, some q', some inst', some x, some y]
    done (← iteE p.E q' x y) (← mkEqTrans h h')
  | (f, #[x]) => match prims.find? fun q => f == q.type ++ `toBitVec with
    | some q => rfl' (q.to p x)
    | none => raw
  | _ => raw
where
  raw : MetaM (Expr × Expr) := do
    let x := p.ofBV e
    return (x, ← castEq e (p.toBV x) (← mkEqRefl e))

/-- One side of a comparison of integers: a typed number `x` with a proof of `e = x.toInt`. -/
partial def liftToInt? (p : Prim) (facts : Facts) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let toInt (x : Expr) := mkApp (mkConst (p.type ++ `toInt)) x
  if let some k ← getIntValue? e then
    if k < -2 ^ (p.width - 1) || k ≥ 2 ^ (p.width - 1) then return none
    let x ← numeral p k
    return some (x, ← castEq e (toInt x) (← mkEqRefl e))
  match e.getAppFnArgs with
  | (``BitVec.toInt, #[n, b]) =>
    if (← getNatValue? n) != some p.width then return none
    let (x, h) ← liftInt p facts b
    return some (x, ← castEq e (toInt x) (← mkCongrArg e.appFn! h))
  | (f, #[x]) => if f == p.type ++ `toInt then return some (x, ← mkEqRefl e) else return none
  | _ => return none

/-- An integer expression over payloads, as one over typed numbers: `e'`, with a proof of `e = e'`. -/
partial def liftIntExpr (facts : Facts) (e : Expr) : MetaM (Expr × Expr) := do
  let some s := e.find? (·.isAppOfArity ``BitVec.toInt 2) | return (e, ← mkEqRefl e)
  let some n ← getNatValue? s.appFn!.appArg! | return (e, ← mkEqRefl e)
  let some p := prim n true | return (e, ← mkEqRefl e)
  let (x, h) ← liftInt p facts s.appArg!
  let f ← withLocalDeclD `i (mkConst ``Int) fun i => mkLambdaFVars #[i] (e.replace fun t => if t == s then some i else none)
  let t := mkApp (mkConst (p.type ++ `toInt)) x
  let h ← mkCongrArg f (← castEq s t (← mkCongrArg s.appFn! h))
  let (e', h') ← liftIntExpr facts (f.beta #[t])
  return (e', ← mkEqTrans h h')

/-- One side of a comparison of naturals: a payload `b` with a proof of `e = b.toNat`. -/
partial def payloadOfNat? (n : Nat) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let done (b : Expr) : MetaM (Option (Expr × Expr)) := do
    return some (b, ← castEq e (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit n) b) (← mkEqRefl e))
  if let some k ← getNatValue? e then
    if k ≥ 2 ^ n then return none
    return ← done (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit n) (mkNatLit k))
  let (``BitVec.toNat, #[m, b]) := e.getAppFnArgs | return none
  let some width ← getNatValue? m | return none
  if width == n then return some (b, ← mkEqRefl e)
  if width > n then return none
  done (mkApp3 (mkConst ``BitVec.setWidth) m (mkNatLit n) b)

/-- A comparison of typed numbers, and the proof that it is equivalent to `q`. -/
partial def liftProp (facts : Facts) (q : Expr) : MetaM (Expr × Expr) := do
  let same := (q, iffRefl q)
  -- `h : q = q₀` and `h' : q₀ ↔ q'`, up to evaluation.
  let result (h q' h' : Expr) : MetaM (Expr × Expr) := do
    let some (_, _, q₀) := (← inferType h).eq? | throwError "not an equation"
    return (q', mkApp2 (mkConst ``id [0]) (mkApp2 (mkConst ``Iff) q q')
      (← mkAppM ``Iff.trans #[← mkAppM ``Iff.of_eq #[h], mkApp2 (mkConst ``id [0]) (mkApp2 (mkConst ``Iff) q₀ q') h']))
  let ints (a b : Expr) (op lem : Name) : MetaM (Expr × Expr) := do
    let general : MetaM (Expr × Expr) := do
      let (a', ha) ← liftIntExpr facts a
      let (b', hb) ← liftIntExpr facts b
      let q' := mkApp2 q.appFn!.appFn! a' b'
      return (q', ← mkAppM ``Iff.of_eq #[← mkCongr (← mkCongrArg q.appFn!.appFn! ha) hb])
    let some n := (← intWidth? a) <|> (← intWidth? b) | general
    let some p := prim n true | return same
    let some (x, hx) ← liftToInt? p facts a | general
    let some (y, hy) ← liftToInt? p facts b | general
    let h ← mkCongr (← mkCongrArg q.appFn!.appFn! hx) hy
    let l ← mkAppOptM (p.type ++ lem) #[some x, some y]
    result h (← mkAppM op #[x, y]) (← if op == ``Eq then pure l else mkAppM ``Iff.symm #[l])
  let nats (a b : Expr) (op lem : Name) : MetaM (Expr × Expr) := do
    let some n := max (← natWidth? a) (← natWidth? b) | return same
    let some p := prim n false | return same
    let some (a', ha) ← payloadOfNat? n a | return same
    let some (b', hb) ← payloadOfNat? n b | return same
    let (x, hx) ← liftInt p facts a'
    let (y, hy) ← liftInt p facts b'
    let toNat := mkApp (mkConst ``BitVec.toNat) (mkNatLit n)
    let h ← mkCongr (← mkCongrArg q.appFn!.appFn! (← mkEqTrans ha (← mkCongrArg toNat hx))) (← mkEqTrans hb (← mkCongrArg toNat hy))
    result h (← mkAppM op #[x, y]) (← mkAppM ``Iff.symm #[← mkAppOptM (p.type ++ lem) #[some x, some y]])
  let payloads (n : Nat) (a b h : Expr) : MetaM (Expr × Expr) := do
    -- `h : q ↔ a = b`
    let some p := typeIn? n [a, b] | return same
    let (x, hx) ← liftInt p facts a
    let (y, hy) ← liftInt p facts b
    let eq := mkApp (mkConst ``Eq [1]) (← inferType a)
    let h' ← mkCongr (← mkCongrArg eq hx) hy
    let l ← mkAppOptM (p.type ++ `toBitVec_inj) #[some x, some y]
    return (← mkEq x y, ← mkAppM ``Iff.trans #[h, ← mkAppM ``Iff.trans #[← mkAppM ``Iff.of_eq #[h'], l]])
  match q.getAppFnArgs with
  | (``LT.lt, #[.const ``Int _, _, a, b]) => ints a b ``LT.lt `lt_iff_toInt_lt
  | (``LE.le, #[.const ``Int _, _, a, b]) => ints a b ``LE.le `le_iff_toInt_le
  | (``Eq, #[.const ``Int _, a, b]) => ints a b ``Eq `toInt_inj
  | (``LT.lt, #[.const ``Nat _, _, a, b]) => nats a b ``LT.lt `lt_iff_toNat_lt
  | (``LE.le, #[.const ``Nat _, _, a, b]) => nats a b ``LE.le `le_iff_toNat_le
  | (``Eq, #[.const ``Nat _, a, b]) =>
    let some n := max (← natWidth? a) (← natWidth? b) | return same
    let some (a', ha) ← payloadOfNat? n a | return same
    let some (b', hb) ← payloadOfNat? n b | return same
    let h ← mkAppM ``Iff.of_eq #[← mkCongr (← mkCongrArg q.appFn!.appFn! ha) hb]
    payloads n a' b' (← mkAppM ``Iff.trans #[h, ← mkAppOptM ``BitVec.toNat_inj #[some (mkNatLit n), some a', some b']])
  | (``Eq, #[ty, a, b]) =>
    let (``BitVec, #[n]) := ty.getAppFnArgs | return same
    let some n ← getNatValue? n | return same
    payloads n a b (iffRefl q)
  | (``Not, #[a]) =>
    let (a', h) ← liftProp facts a
    return (mkApp (mkConst ``Not) a', ← mkAppM ``not_congr #[h])
  | (``And, #[a, b]) => both ``and_congr ``And a b
  | (``Or, #[a, b]) => both ``or_congr ``Or a b
  | (``Iff, #[a, b]) => both ``iff_congr ``Iff a b
  | _ =>
    let .forallE _ a b _ := q | return same
    let (``Eq, #[_, d, .const ``Bool.false _]) := a.getAppFnArgs | return same
    let (``Decidable.decide, #[p, inst]) := d.getAppFnArgs | return same
    if b.hasLooseBVars then return same
    let (q', h) ← liftProp facts (mkApp2 (mkConst ``Or) p b)
    return (q', ← mkAppM ``Iff.trans #[← mkAppM ``Iff.of_eq #[mkApp3 (mkConst ``or_imp') p b inst], h])
where
  both (lem op : Name) (a b : Expr) : MetaM (Expr × Expr) := do
    let (a', h) ← liftProp facts a
    let (b', h') ← liftProp facts b
    return (mkApp2 (mkConst op) a' b', ← mkAppM lem #[h, h'])
  intWidth? (e : Expr) : MetaM (Option Nat) := do
    match e.getAppFnArgs with
    | (``BitVec.toInt, #[n, _]) => getNatValue? n
    | (f, #[_]) => return (prims.find? fun p => f == p.type ++ `toInt).map (·.width)
    | _ => return none
  natWidth? (e : Expr) : MetaM (Option Nat) := match e.getAppFnArgs with
    | (``BitVec.toNat, #[n, _]) => getNatValue? n
    | _ => return none
  /-- The type whose payloads occur in `es`; the signed one if there is none. -/
  typeIn? (n : Nat) (es : List Expr) : Option Prim :=
    (prims.find? fun p => p.width == n && es.any fun e => (e.find? (·.isConstOf (p.type ++ `toBitVec))).isSome) <|> prim n true

/-- `q` simplified and typed, with `q ↔ q'`. -/
partial def liftCond (facts : Facts) (q : Expr) : MetaM (Expr × Expr) := do
  let r ← simpWith [] (dropAnnotations q)
  let (q', h) ← liftProp facts (← floatTerms r.expr)
  return (q', ← mkAppM ``Iff.trans #[← mkAppM ``Iff.of_eq #[← r.getProof' q], h])

end

theorem stored_decide {q q' : Prop} [Decidable q] [Decidable q'] (h : q ↔ q') :
    (if q then 1#8 else 0#8) = if decide q' = true then 1#8 else 0#8 := bool_byte h

theorem stored_not {q q' : Prop} [Decidable q] [Decidable q'] (h : q ↔ q') :
    (if q then 0#8 else 1#8) = if decide (¬q') = true then 1#8 else 0#8 := by
  by_cases hq : q
  · simp [hq, h.mp hq]
  · simp [hq, (not_congr h).mp hq]

/-- The payload `e` as a Boolean, with a proof that `e` stores it. -/
partial def liftBool (facts : Facts) (e : Expr) : MetaM (Expr × Expr) := do
  let done (x h : Expr) : MetaM (Expr × Expr) := return (x, ← castEq e (storedBool x) h)
  if let some b := loadedBool? e then
    unless b.isAppOf ``Decidable.decide do return ← done b (← mkEqRefl e)
  match e.getAppFnArgs with
  | (``ite, #[_, q, inst, a, b]) =>
    let (q', hq) ← liftCond facts q
    let inst' ← synthInstance (mkApp (mkConst ``Decidable) q')
    if a == byte 1 && b == byte 0 then
      if let (``Eq, #[.const ``Bool _, x, .const ``Bool.true _]) := q'.getAppFnArgs then
        return ← done x (← mkAppOptM ``ite_congr' #[none, some q, some q', some inst, some inst', some a, some b, none, none, some hq, some (← mkEqRefl a), some (← mkEqRefl b)])
      return ← done (mkApp2 (mkConst ``Decidable.decide) q' inst') (← mkAppOptM ``stored_decide #[some q, some q', some inst, some inst', some hq])
    if a == byte 0 && b == byte 1 then
      let n := mkApp (mkConst ``Not) q'
      return ← done (mkApp2 (mkConst ``Decidable.decide) n (← synthInstance (mkApp (mkConst ``Decidable) n)))
        (← mkAppOptM ``stored_not #[some q, some q', some inst, some inst', some hq])
    let (x, hx) ← liftBool facts a
    let (y, hy) ← liftBool facts b
    let h ← mkAppOptM ``ite_congr' #[none, some q, some q', some inst, some inst', none, none, none, none, some hq, some hx, some hy]
    let f ← withLocalDeclD `b (mkConst ``Bool) fun b => mkLambdaFVars #[b] (storedBool b)
    done (← iteE (mkConst ``Bool) q' x y) (← mkEqTrans h (← mkAppOptM ``stored_ite #[none, none, some f, some q', some inst', some x, some y]))
  | _ => throwError "a Boolean result has no readable form:{indentExpr e}"

/-- Integers round-trip through storage. For floats we prove that decoding the
actual payload gives the readable result, even for a noncanonical NaN. -/
def lift (t : Ty) (facts : Facts) (e : Expr) : MetaM (Expr × Expr) := do
  let readFloat (f : Name) : MetaM (Expr × Expr) := do
    let decoded := mkApp (mkConst f) e
    let r ← simpWith [] (dropAnnotations decoded)
    let x ← floatTerms r.expr
    return (x, ← castEq decoded x (← r.getProof' decoded))
  let (x, h) ← match t with
    | .count => return (e, ← mkEqRefl e)
    | .float64 => return ← readFloat ``read64
    | .float32 => return ← readFloat ``read32
    | .int _ | .bool =>
      let r ← simpWith [] (dropAnnotations e)
      let (x, h) ← match t with
        | .int p => liftInt p facts r.expr
        | _ => liftBool facts (← floatTerms r.expr)
      pure (x, ← mkEqTrans (← r.getProof' e) h)
  return (x, ← castEq e (t.stored x) h)

end J2L.Import
