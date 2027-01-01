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

/-- What a readable value is, in terms of the machine's. -/
inductive Ty where
  | int (p : Prim)
  | float64
  | float32
  | bool
  /-- The number of `muladd`s so far. -/
  | count
  /-- The elements of a vector. -/
  | array (t : Ty)
  | string
  | symbol (world : Expr)
  | unit
  /-- A structure, or a flat tuple if it has no name. The names of the parts are those of the projections. -/
  | struct (name : Option Name) (parts : List (Name × Ty))
  deriving Inhabited

partial def Ty.E : Ty → Expr
  | .int p => p.E
  | .float64 => mkConst ``Float
  | .float32 => mkConst ``Float32
  | .bool => mkConst ``Bool
  | .count => mkConst ``Nat
  | .array t => mkApp (mkConst ``Array [0]) t.E
  | .string => mkConst ``String
  | .symbol _ => mkConst ``JuliaSymbol
  | .unit => mkConst ``Unit
  | .struct (some name) _ => mkConst name
  | .struct none parts => prodTy (parts.map (·.2.E))

mutual
/-- The machine's type for it. -/
partial def Ty.machine : Ty → Expr
  | .int p => mkApp (mkConst ``BitVec) (mkNatLit p.width)
  | .float64 => mkApp (mkConst ``BitVec) (mkNatLit 64)
  | .float32 => mkApp (mkConst ``BitVec) (mkNatLit 32)
  | .bool => mkConst ``Bool
  | .count => mkConst ``Nat
  | .array t => mkApp (mkConst ``Array [0]) t.element
  | .string => mkConst ``SomeString
  | .symbol world => mkApp (mkConst ``SomeSymbol) world
  | .unit => mkConst ``Unit
  | .struct _ parts => prodTy (parts.map (·.2.machine))

/-- The machine's type for an element of a vector. -/
partial def Ty.element (t : Ty) : Expr :=
  match t with
  | .int _ | .float64 | .float32 | .bool => t.machine
  | _ => mkApp2 (mkConst ``As) t.E t.machine
end

def mapE (α β f xs : Expr) : Expr := mkApp4 (mkConst ``Array.map [0,0]) α β f xs

/-- The parts of the tuple `x`, without projections of `Prod.mk`. -/
partial def partsOf (types : List Expr) (x : Expr) : List Expr :=
  match types, x.getAppFnArgs with
  | _ :: types@(_ :: _), (``Prod.mk, #[_, _, a, b]) => a :: partsOf types b
  | _, _ => projections types x

/-- The value with the parts `xs`. -/
def Ty.make (name : Option Name) (parts : List (Name × Ty)) (xs : List Expr) : Expr :=
  match name with
  | some name => mkAppN (mkConst (name ++ `mk)) xs.toArray
  | none => tupleE ((parts.map (·.2.E)).zip xs)

/-- The parts of the readable value `x`. -/
def Ty.parts (name : Option Name) (parts : List (Name × Ty)) (x : Expr) : List Expr :=
  if name.isSome then parts.map fun (field, _) => mkApp (mkConst field) x else projections (parts.map (·.2.E)) x

mutual
/-- The function from the machine's numbers to readable ones, if they differ. -/
partial def Ty.loader? (t : Ty) : Option Expr :=
  match t with
  | .int p => mkConst (p.type ++ `ofBitVec)
  | .float64 => mkConst ``read64
  | .float32 => mkConst ``read32
  | .string => mkConst ``SomeString.text
  | .symbol _ | .unit | .struct .. => some (.lam `x t.element (t.load (.bvar 0)) .default)
  | .bool | .count | .array _ => none

/-- What the variable `x` of the machine holds: a payload, a `Bool`, a text, the elements of a vector or one of them. -/
partial def Ty.load (t : Ty) (x : Expr) : Expr := match t with
  | .array e => match e.loader? with
    | some f => mapE e.element e.E f x
    | none => x
  | .string => if x.isAppOfArity ``SomeString.mk 3 then x.getArg! 1 else mkApp (mkConst ``SomeString.text) x
  | .symbol world => mkApp (mkConst ``JuliaSymbol.mk) (if x.isAppOfArity ``SomeSymbol.mk 4 then x.getArg! 2 else mkApp2 (mkConst ``SomeSymbol.name) world x)
  | .unit => mkConst ``Unit.unit
  | .struct name parts => Ty.make name parts ((parts.zip (partsOf (parts.map (·.2.machine)) x)).map fun ((_, t), x) => t.load x)
  | t => match t.loader? with
    | some f => mkApp f x
    | none => x
end

/-- Does the machine have several encodings of one value? -/
partial def Ty.encoded : Ty → Bool
  | .float64 | .float32 | .string | .symbol _ => true
  | .struct _ parts => parts.any (·.2.encoded)
  -- Reading each element and storing it again does not give the same term.
  | .array t => t.loader?.isSome
  | _ => false

mutual
/-- The function from readable elements to the machine's, if they differ and each has one encoding. -/
partial def Ty.storer? (t : Ty) : Option Expr :=
  match t with
  | .int p => mkConst (p.type ++ `toBitVec)
  | .unit | .struct .. => if t.encoded then none else some (.lam `x t.E (t.stored (.bvar 0)) .default)
  | _ => none

/-- The byte or bytes that store `x`. -/
partial def Ty.stored (t : Ty) (x : Expr) : Expr :=
  match t with
  | .int p => p.toBV x
  | .float64 => mkApp (mkConst ``UInt64.toBitVec) (mkApp (mkConst ``Float.toBits) x)
  | .float32 => mkApp (mkConst ``UInt32.toBitVec) (mkApp (mkConst ``Float32.toBits) x)
  | .bool => storedBool x
  | .array e => match e.storer? with
    | some f => mapE e.E e.element f x
    | none => x
  | .unit => mkConst ``Unit.unit
  | .struct name parts => tupleE ((parts.zip (Ty.parts name parts x)).map fun ((_, t), x) => (t.machine, if t matches .bool then x else t.stored x))
  | .count | .string | .symbol _ => x
end

/-- How the elements of a vector of the Lean type `type` are made, or `none` if they are not supported. -/
partial def Ty.of? (world type : Expr) : MetaM (Option Ty) := do
  if type.isConstOf ``Float then return some .float64
  if type.isConstOf ``Float32 then return some .float32
  if type.isConstOf ``Bool then return some .bool
  if let some p := prims.find? fun p => type.isConstOf p.type then return some (.int p)
  if type.isConstOf ``String then return some .string
  if type.isConstOf ``JuliaSymbol then return some (.symbol world)
  if type.isConstOf ``Unit then return some .unit
  match type.getAppFnArgs with
  | (``Prod, #[a, b]) =>
    let some a ← of? world a | return none
    let some b ← of? world b | return none
    return some (.struct none (match b with | .struct none parts => (.anonymous, a) :: parts | b => [(.anonymous, a), (.anonymous, b)]))
  | (name, #[]) =>
    let env ← getEnv
    unless isStructure env name do return none
    let parts ← (getStructureFields env name).toList.mapM fun field => do
      let some projection := getProjFnForField? env name field | return none
      let .forallE _ _ type _ := (← getConstInfo projection).type | return none
      return (← of? world type).map (projection, ·)
    return (parts.mapM id).map (.struct (some name))
  | _ => return none

/-- The Lean type for a Julia type `JType.dt k []`, for the number of `muladd`s, whose tag is `Nat`, or for the elements of a
vector, whose tag says how the memory stores them. -/
partial def tyFor? (w tag : Expr) : MetaM (Option Ty) := do
  if tag.isConstOf ``Nat then return some .count
  if tag.isConstOf ``SomeString then return some .string
  if tag.isConstOf ``SomeSymbol then return some (.symbol w)
  if let (``As, #[α, _]) := tag.getAppFnArgs then return (← Ty.of? w α).map .array
  if let (``ElementStorage.inline, #[_, layout]) := tag.getAppFnArgs then
    let (``Layout.bits, #[t, _]) := layout.getAppFnArgs | return none
    return (← tyFor? w t).map .array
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

/-- The fewest decimal digits that round to the float with the exact value `num / den`: `m` and `e` for `m * 10 ^ e`.
`rounds m e` says whether they do. -/
def shortestDecimal? (num den : Nat) (rounds : Nat → Int → Bool) : Option (Nat × Int) :=
  let digits (n : Nat) : Int := (toString n).length
  -- The first digit stands for at most this power of ten. At most 17 digits are necessary.
  let top := if den ≤ num then digits (num / den) else 1 - digits (den / num)
  (List.range 20).findSome? fun (i : Nat) =>
    let e := top - (i : Int)
    let num := num * 10 ^ (-e).toNat
    let den := den * 10 ^ e.toNat
    let m := (2 * num + den) / (2 * den)
    if m != 0 && rounds m e then some (m, e) else none

/-- The float with the bits `k` in decimal notation. The kernel checks it against the original bits. -/
def floatLiteral (wide : Bool) (k : Nat) (original : Expr) : MetaM Expr := do
  let ty := if wide then ``Float else ``Float32
  let u := if wide then ``UInt64 else ``UInt32
  let x := if wide then Float.ofBits (UInt64.ofNat k) else (Float32.ofBits (UInt32.ofNat k)).toFloat
  if x.isNaN then return mkConst (ty ++ `nan)
  let signBit := 2 ^ (if wide then 63 else 31)
  let size := k % signBit
  let value ← if x.isInf then pure (mkConst (ty ++ `inf)) else do
    let (p, bias) : Nat × Int := if wide then (52, 1075) else (23, 150)
    let (field, rest) : Nat × Nat := (size / 2 ^ p, size % 2 ^ p)
    let (sig, ex) : Nat × Int := if field == 0 then (rest, 1 - bias) else (rest + 2 ^ p, (field : Int) - bias)
    let (num, den) := (sig * 2 ^ ex.toNat, 2 ^ (-ex).toNat)
    let rounds (m : Nat) (e : Int) : Bool :=
      if wide then (Float.ofScientific m (e < 0) e.natAbs).toBits.toNat == size
      else (Float32.ofScientific m (e < 0) e.natAbs).toBits.toNat == size
    -- A whole number of at most 64 bits shows all of its digits.
    let (m, e) := if num % den == 0 && num / den ≤ 2 ^ 64 then (10 * (num / den), -1) else
      (shortestDecimal? num den rounds).getD (0, 0)
    mkAppOptM ``OfScientific.ofScientific #[some (mkConst ty), none, some (mkRawNatLit m),
      some (toExpr (decide (e < 0))), some (mkRawNatLit e.natAbs)]
  let value ← if k ≥ signBit then mkAppM ``Neg.neg #[value] else pure value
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

/-- `decide q` as a Boolean on typed numbers. -/
theorem decide_congr' {q q' : Prop} [Decidable q] [Decidable q'] (h : q ↔ q') : decide q = decide q' := decide_eq_decide.mpr h

/-! ## Integers in the machine's arithmetic -/

theorem ofInt_neg_of {n : Nat} {a : Int} {b : BitVec n} (h : BitVec.ofInt n a = b) : BitVec.ofInt n (-a) = -b := by
  rw [BitVec.ofInt_neg, h]
theorem ofInt_add_of {n : Nat} {a a' : Int} {b b' : BitVec n} (h : BitVec.ofInt n a = b) (h' : BitVec.ofInt n a' = b') :
    BitVec.ofInt n (a + a') = b + b' := by rw [BitVec.ofInt_add, h, h']
theorem ofInt_mul_of {n : Nat} {a a' : Int} {b b' : BitVec n} (h : BitVec.ofInt n a = b) (h' : BitVec.ofInt n a' = b') :
    BitVec.ofInt n (a * a') = b * b' := by rw [BitVec.ofInt_mul, h, h']
theorem ofInt_sub_of {n : Nat} {a a' : Int} {b b' : BitVec n} (h : BitVec.ofInt n a = b) (h' : BitVec.ofInt n a' = b') :
    BitVec.ofInt n (a - a') = b - b' := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, h, h', BitVec.sub_eq_add_neg]

/-- `BitVec.ofInt n i` for an integer `i` made from payloads: the same with wrapping operations on payloads, and a proof. -/
partial def ofIntRing? (n i : Expr) : MetaM (Option (Expr × Expr)) := do
  let done (h : Expr) : MetaM (Option (Expr × Expr)) := return some ((← inferType h).appArg!, h)
  let two (lem : Name) (a b : Expr) : MetaM (Option (Expr × Expr)) := do
    let some (_, ha) ← ofIntRing? n a | return none
    let some (_, hb) ← ofIntRing? n b | return none
    done (← mkAppM lem #[ha, hb])
  let evaluated (e : Expr) : MetaM (Option (Expr × Expr)) := do
    return some (e, mkApp2 (mkConst ``id [0]) (← mkEq (mkApp2 (mkConst ``BitVec.ofInt) n i) e) (← mkEqRefl e))
  if let (some k, some width) := (← getIntValue? i, ← getNatValue? n) then
    return ← evaluated (mkApp2 (mkConst ``BitVec.ofNat) n (mkNatLit (k % 2 ^ width).toNat))
  match i.getAppFnArgs with
  | (``Neg.neg, #[_, _, a]) =>
    let some (_, h) ← ofIntRing? n a | return none
    done (← mkAppM ``ofInt_neg_of #[h])
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => two ``ofInt_add_of a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) => two ``ofInt_sub_of a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => two ``ofInt_mul_of a b
  | (``BitVec.toInt, #[m, a]) =>
    if m == n then return some (a, mkApp2 (mkConst ``BitVec.ofInt_toInt) n a)
    evaluated (mkApp3 (mkConst ``BitVec.signExtend) m n a)
  | _ => return none

/-! ## Typed terms -/

/-- `h : e = e'`, seen as a proof of `a = b`, which is the same once evaluated. -/
def castEq (a b h : Expr) : MetaM Expr := return mkApp2 (mkConst ``id [0]) (← mkEq a b) h

def iffRefl (q : Expr) : Expr := mkApp (mkConst ``Iff.refl) q

def iteE (ty q a b : Expr) : MetaM Expr := do
  return mkAppN (mkConst ``ite [1]) #[ty, q, ← synthInstance (mkApp (mkConst ``Decidable) q), a, b]

/-- Facts of the current path, about payloads. -/
abbrev Facts := List Expr

/-- That each number of bits in `e` is not more than the width. -/
partial def bitCounts (e : Expr) : List Expr :=
  let inside := e.getAppArgs.toList.flatMap bitCounts
  match e.getAppFnArgs with
  | (``BitVec.clz, #[n, x]) => mkApp2 (mkConst ``clz_toNat_le) n x :: inside
  | (``BitVec.ctz, #[n, x]) => mkApp2 (mkConst ``ctz_toNat_le) n x :: inside
  | (``BitVec.cpop, #[n, x]) => mkApp2 (mkConst ``cpop_toNat_le) n x :: inside
  | _ => inside

/-- Prove `goal`, about natural numbers, from the facts of the path. -/
def byArith? (facts : Facts) (goal : Expr) : MetaM (Option Expr) := do
  let facts := bitCounts goal ++ facts
  let g ← mkFreshExprMVar goal
  try
    let some g' ← g.mvarId!.falseOrByContra | return ← instantiateMVars g
    g'.withContext do Lean.Elab.Tactic.Omega.omega (facts ++ (← getLocalHyps).toList) g' {}
    return some (← instantiateMVars g)
  catch _ => return none

/-- The unknown string or symbol whose machine side is `e`. -/
def unknown? (kind : Name) : Expr → Option Expr
  | .proj n 0 s => if n == kind then some s else none
  | e => if e.isAppOf (kind ++ (if kind == ``SomeSymbol then `id else `bytes)) then some e.appArg! else none

/-- If `e` is the number of bytes of an unknown string: this string. -/
def textSize? (e : Expr) : Option Expr := match e.getAppFnArgs with
  | (``List.length, #[_, bytes]) => unknown? ``SomeString bytes
  | _ => none

/-- The number `k` of bytes of an unknown string, if `e` is `k % 2 ^ 64`. -/
def sizeModulo? (e : Expr) : MetaM (Option Expr) := do
  let (``HMod.hMod, #[_, _, _, _, k, m]) := e.getAppFnArgs | return none
  return if (textSize? k).isSome && (← getNatValue? m) == some (2 ^ 64) then some k else none

/-- `a = b`, for the machine's side of a string or a symbol that is not known, as a comparison of texts or names, and a
proof that this is the same. -/
def unknownEq? (a b : Expr) : MetaM (Option (Expr × Expr)) := do
  let done (h : Expr) : MetaM (Option (Expr × Expr)) := return some ((← inferType h).appArg!, h)
  if let some s := unknown? ``SomeString a then
    if let some t := unknown? ``SomeString b then return ← done (mkApp2 (mkConst ``SomeString.eq_iff_text) s t)
    let some text := (← bytesOf? b).bind String.fromUTF8? | return none
    return ← done (mkApp4 (mkConst ``SomeString.eq_iff) s b (mkStrLit text) (← mkEqRefl b))
  let some s := unknown? ``SomeSymbol a | return none
  let some id ← getNatValue? b | return none
  let (``SomeSymbol, #[world]) := (← inferType s).getAppFnArgs | return none
  let symbols := mkApp (mkConst ``World.symbols) world
  let some name ← evalString? (← mkAppM ``GetElem?.getElem? #[symbols, mkNatLit id]) | return none
  let name := mkStrLit name
  let known ← mkEqRefl (← mkAppM ``Option.some #[name])
  let test ← withLocalDeclD `s (mkConst ``String) fun s => do mkLambdaFVars #[s] (← mkAppM ``BEq.beq #[s, name])
  let only ← mkEq (mkApp4 (mkConst ``IdMap.noneBut) (mkConst ``String) test symbols (← mkSome (mkConst ``Nat) (mkNatLit id))) (mkConst ``Bool.true)
  let only ← mkAuxLemma [] only (← mkEqRefl (mkConst ``Bool.true))
  done (mkAppN (mkConst ``SomeSymbol.eq_iff) #[world, s, mkNatLit id, name, known, mkConst only])

theorem imp_or {a b : Prop} : (a → b) ↔ (¬a ∨ b) :=
  ⟨fun h => (Classical.em a).elim (fun x => .inr (h x)) .inl, fun | .inl n, x => (n x).elim | .inr y, _ => y⟩


mutual

/-- Render closed floating literals and conversions without exposing storage operations. -/
partial def floatTerms (e : Expr) : MetaM Expr := do
  Meta.transform e (post := fun t => do
    if let (``elem, #[α, inst, v, i]) := t.getAppFnArgs then
      -- `liftInt` reads the elements that are integers, and `liftParts` those that are structs and texts.
      if α.isAppOf ``BitVec || α.isAppOf ``As then return .continue
      let (x, _) ← liftElement [] α inst v i
      if (Kernel.isDefEq (← getEnv) (← getLCtx) t x) matches .ok true then return .done x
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

/-- `a = b`, for the payload `a` of a float and a known payload `b` that is not a NaN, as an equation of floats, and a proof
that this is the same. -/
partial def knownFloatEq? (a b : Expr) : MetaM (Option (Expr × Expr)) := do
  let some ⟨n, v⟩ ← getBitVecValue? b | return none
  unless (n == 64 || n == 32) && !isNaNBits n v.toNat do return none
  let read := if n == 64 then ``read64 else ``read32
  -- A variable of the type `BitVec` holds a float: other numbers have typed variables.
  let isPayload (e : Expr) : Bool := e.isFVar
  unless (a.find? isPayload).isSome do return none
  let decoded := mkApp (mkConst read) a
  let r ← simpWith [] (dropAnnotations decoded)
  let x ← floatTerms r.expr
  if (x.find? fun e => e.isAppOfArity read 1 && !isPayload e.appArg!).isSome then return none
  let y ← floatLiteral (n == 64) v.toNat (mkApp (mkConst read) b)
  let hx ← castEq decoded x (← r.getProof' decoded)
  let hy ← castEq (mkApp (mkConst read) b) y (← mkEqRefl y)
  let h := mkAppN (mkConst (if n == 64 then ``eq_known64 else ``eq_known32)) #[a, b, x, y, ← mkEqRefl (mkConst ``Bool.false), hx, hy]
  return some (← mkEq x y, h)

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
  | (``elem, #[_, _, xs, i]) =>
    let (v, h) ← liftArray (.int p) facts xs
    let inst ← synthInstance (mkApp (mkConst ``Inhabited [1]) p.E)
    let back ← withLocalDeclD `e (Ty.int p).machine fun e => do
      mkLambdaFVars #[e] (← castEq (p.toBV (p.ofBV e)) e (← mkEqRefl e))
    let same ← castEq (p.ofBV (← mkAppOptM ``default #[some (Ty.int p).machine, none])) (← mkAppOptM ``default #[some p.E, some inst]) (← mkEqRefl (← mkAppOptM ``default #[some p.E, some inst]))
    let h ← mkAppOptM ``elem_stored #[none, none, none, none, none, none, some inst, some (mkConst (p.type ++ `toBitVec)), some back, some same, some h, some i]
    let (x, hx) ← liftElement facts p.E inst v i
    done x (← mkEqTrans h (← mkCongrArg (mkConst (p.type ++ `toBitVec)) hx))
  | (``sizeBits, #[_, xs]) =>
    if p.name != "Int64" then return ← via other
    let (v, h) ← sizeOf xs
    done (mkApp (mkConst ``Nat.toInt64) v) (← mkCongrArg (mkApp (mkConst ``BitVec.ofNat) (mkNatLit 64)) h)
  | (``BitVec.ofNat, #[_, k]) =>
    let some s := textSize? k | raw
    if p.width != 64 then return ← raw
    let (text, h) ← liftParts facts (mkApp (mkConst ``SomeString.text) s)
    let bits := Expr.lam `s (mkConst ``String) (mkApp e.appFn! (mkApp (mkConst ``String.utf8ByteSize) (.bvar 0))) .default
    done (mkApp (mkConst (if p.signed then ``Nat.toInt64 else ``Nat.toUInt64)) (mkApp (mkConst ``String.utf8ByteSize) text))
      (← mkEqTrans (← mkCongrArg e.appFn! (mkApp (mkConst ``SomeString.size) s)) (← mkCongrArg bits h))
  | (``BitVec.ofInt, #[n, i]) =>
    if let some (e', h) ← ofIntRing? n i then
      let (x, hx) ← liftInt p facts e'
      return ← done x (← mkEqTrans h hx)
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
  /-- `Array.size xs` without a map around the vector, with a proof. -/
  sizeOf (xs : Expr) : MetaM (Expr × Expr) := do
    let size ← mkAppM ``Array.size #[xs]
    -- A map that reads the machine's elements belongs to the readable vector.
    if let (``Array.map, #[_, β, f, v]) := xs.getAppFnArgs then if β.isAppOf ``BitVec then
      return (← mkAppM ``Array.size #[v], ← mkAppOptM ``Array.size_map #[none, none, some f, some v])
    return (size, ← mkEqRefl size)

/-- `e` with the parts of unknown elements as parts of readable elements, and a proof. Numbers in them become the bits of a
readable number. -/
partial def liftParts (facts : Facts) (e : Expr) : MetaM (Expr × Expr) := do
  if (e.find? (·.isAppOfArity ``As 2)).isNone then return (e, ← mkEqRefl e)
  let mut e' := e
  let mut pf ← mkEqRefl e
  repeat
    let some (x, t, element, leafTy, field) ← part? e' | break
    let (``elem, #[E, inst, xs, i]) := element.getAppFnArgs | break
    let (``As, #[α, _]) := E.getAppFnArgs | break
    let (y, hy) ← liftWhole t facts inst xs i element
    -- `x` in terms of the readable element.
    let ty ← inferType x
    let F ← withLocalDeclD `y α fun y => do
      let z := field y
      mkLambdaFVars #[y] (match leafTy with
        | .int p => p.toBV z
        | _ => z)
    let (now, next) := (F.beta #[t.load element], F.beta #[y])
    let hx ← mkEqTrans (← castEq x now (← mkEqRefl x)) (← castEq now next (← mkCongrArg F hy))
    let G ← withLocalDeclD `x ty fun z => mkLambdaFVars #[z] (e'.replace fun t => if t == x then some z else none)
    pf ← mkEqTrans pf (← mkCongrArg G hx)
    e' := G.beta #[next]
  return (e', pf)
where
  /-- A part of an element in `e` with what reads it, how the element is made, the element, how the part is made, and the
  function that gives the part of a readable element. -/
  part? (e : Expr) : MetaM (Option (Expr × Ty × Expr × Ty × (Expr → Expr))) := do
    let found ← IO.mkRef none
    e.forEach' fun e => do
      if (← found.get).isSome || e.isLambda || e.isForall then return false
      let (x, read) := match e.getAppFnArgs with
        | (``read64, #[x]) | (``read32, #[x]) | (``SomeString.text, #[x]) => (x, true)
        | (``JuliaSymbol.mk, #[name]) => match name.getAppFnArgs with
          | (``SomeSymbol.name, #[_, x]) => (x, true)
          | _ => (e, false)
        | _ => (e, false)
      let some (steps, element) := path x [] | return true
      let some t ← Ty.of? (← worldOf element) ((element.getArg! 0).getArg! 0) | return true
      let some (leaf, field) := select t steps | return true
      -- The bits of a float, a string or a symbol are readable only together with what reads them.
      if read || leaf matches .int _ | .bool then found.set (some (e, t, element, leaf, field))
      return false
    found.get
  /-- The projections around an element, from the inside to the outside. -/
  path (x : Expr) (steps : List Bool) : Option (List Bool × Expr) :=
    match x.getAppFnArgs with
    | (``Prod.fst, #[_, _, x]) => path x (false :: steps)
    | (``Prod.snd, #[_, _, x]) => path x (true :: steps)
    | (``elem, #[E, _, _, _]) => if E.isAppOf ``As then some (steps, x) else none
    | _ => none
  /-- The part at the end of these projections, and the function that gives it for a readable value. -/
  select (t : Ty) (steps : List Bool) : Option (Ty × (Expr → Expr)) :=
    match t with
    | .struct name parts =>
      let rec go (i : Nat) (left : List (Name × Ty)) (steps : List Bool) : Option (Ty × (Expr → Expr)) :=
        let here (t : Ty) (steps : List Bool) := (select t steps).map fun (leaf, field) => (leaf, fun y => field ((Ty.parts name parts y)[i]!))
        match left, steps with
        | [(_, t)], steps => here t steps
        | (_, t) :: _, false :: steps => here t steps
        | _ :: left, true :: steps => go (i + 1) left steps
        | _, _ => none
      go 0 parts steps
    | t => if steps.isEmpty then some (t, id) else none
  /-- The session of the symbols in an element. -/
  worldOf (element : Expr) : MetaM Expr := do
    return (((← instantiateMVars (← inferType element)).find? (·.isAppOfArity ``SomeSymbol 1)).map (·.appArg!)).getD default

/-- `e` simplified, with the parts of unknown elements as parts of readable elements, and a proof. -/
partial def simplified (facts : Facts) (e : Expr) : MetaM (Expr × Expr) := do
  let r ← simpWith [] (dropAnnotations e)
  let h ← r.getProof' e
  let (e₁, h₁) ← liftParts facts r.expr
  if e₁ == r.expr then return (r.expr, h)
  let r ← simpWith [] (dropAnnotations e₁)
  return (r.expr, ← mkEqTrans h (← mkEqTrans h₁ (← r.getProof' e₁)))

/-- The element `i` of `xs` as the element of a readable vector, with a proof of `t.load element = y`. -/
partial def liftWhole (t : Ty) (facts : Facts) (inst xs i element : Expr) : MetaM (Expr × Expr) := do
  let (v, h) ← liftArray t facts xs
  let inst' ← synthInstance (mkApp (mkConst ``Inhabited [1]) t.E)
  -- The element of the loaded vector.
  let h₁ ← match t.loader? with
    | none => mkEqRefl element
    | some load => do
      let none_ := mkApp2 (mkConst ``default [1]) t.E inst'
      let same ← castEq (mkApp load (mkApp2 (mkConst ``default [1]) t.element inst)) none_ (← mkEqRefl none_)
      mkEqSymm (← mkAppOptM ``elem_map #[some t.element, some t.E, some load, some xs, some inst, some inst', some same, some i])
  let F ← withLocalDeclD `v (← inferType v) fun v => mkLambdaFVars #[v] (mkApp4 (mkConst ``elem) t.E inst' v i)
  let (y, h₂) ← liftElement facts t.E inst' v i
  return (y, ← castEq (t.load element) y (← mkEqTrans h₁ (← mkEqTrans (← mkCongrArg F h) h₂)))

/-- Element `i` of the readable vector `v`, counted from 0, as an element at a position that counts from 1; with a proof of
`elem v i = v.getAt k`. -/
partial def liftElement (facts : Facts) (α inst v i : Expr) : MetaM (Expr × Expr) := do
  let element := mkApp4 (mkConst ``elem) α inst v i
  let at_ (k : Expr) := mkApp4 (mkConst ``Array.getAt) α inst v k
  let int64 := (prim 64 true).get!
  if let some n ← getNatValue? i then
    let k ← numeral int64 (n + 1)
    return (at_ k, ← castEq element (at_ k) (← mkEqRefl element))
  let (``index, #[b]) := i.getAppFnArgs | return (element, ← mkEqRefl element)
  let (k, h) ← liftInt int64 facts b
  let F ← withLocalDeclD `b (← inferType b) fun b => mkLambdaFVars #[b] (mkApp4 (mkConst ``elem) α inst v (mkApp (mkConst ``index) b))
  return (at_ k, ← castEq element (at_ k) (← mkCongrArg F h))

/-- A number of elements in terms of the sizes of vectors, with a proof. -/
partial def liftCount (e : Expr) : MetaM (Expr × Expr) := do
  let mut lemmas : SimpTheorems := {}
  for n in [``Array.size_map, ``Array.size_push, ``Array.size_pop, ``Array.size_setIfInBounds] do lemmas ← lemmas.addConst n
  let ctx ← Simp.mkContext (simpTheorems := #[lemmas]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp e ctx
  if (r.expr.find? (·.isAppOf ``BitVec.toNat)).isSome then throwError "a number of elements has no readable form"
  return (r.expr, ← r.getProof' e)

/-- The machine's elements `e` of type `t` as a readable vector `v`, with a proof of `(Ty.array t).load e = v`. -/
partial def liftArray (t : Ty) (facts : Facts) (e : Expr) : MetaM (Expr × Expr) := do
  let load := (Ty.array t).load
  let done (v h : Expr) : MetaM (Expr × Expr) := return (v, ← castEq (load e) v h)
  match e.getAppFnArgs with
  | (``List.toArray, #[_, xs]) =>
    if let some (_, items) := xs.listLit? then
      let nil := mkApp (mkConst ``List.nil [0]) t.E
      let (vs, h) ← items.foldrM (init := (nil, ← mkEqRefl nil)) fun e (vs, h) => do
        let (v, hv) ← readElement t facts e
        return (mkApp3 (mkConst ``List.cons [0]) t.E v vs, ← mkCongr (← mkCongrArg (mkApp (mkConst ``List.cons [0]) t.E) hv) h)
      let toArray := mkApp (mkConst ``List.toArray [0]) t.E
      return ← done (mkApp toArray vs) (← mkCongrArg toArray h)
  | (``Array.map, #[_, _, _, v]) =>
    if let (some load, some store) := (t.loader?, t.storer?) then
      let id_ ← withLocalDeclD `x t.E fun x => do mkLambdaFVars #[x] (← castEq (mkApp load (mkApp store x)) x (← mkEqRefl x))
      return ← done v (← mkAppOptM ``map_stored #[none, none, some load, some store, some id_, some v])
  | (``Array.push, #[_, xs, y]) =>
    let (v, h) ← liftArray t facts xs
    let (y', hy) ← readElement t facts y
    if t.loader?.isNone then return ← done (← mkAppM ``Array.push #[v, y']) (← mkCongr (← mkCongrArg (mkApp (mkConst ``Array.push [0]) t.E) h) hy)
    return ← done (← mkAppM ``Array.push #[v, y']) (← mkAppM ``map_push_eq #[h, hy])
  | (``Array.pop, #[_, xs]) =>
    let (v, h) ← liftArray t facts xs
    let pop ← mkAppM ``Array.pop #[v]
    return ← done pop (← if t.loader?.isSome then mkAppM ``map_pop_eq #[h] else mkCongrArg (mkApp (mkConst ``Array.pop [0]) t.E) h)
  | (``Array.extract, #[_, xs, i, j]) =>
    let (v, h) ← liftArray t facts xs
    let (j', hj) ← liftCount j
    unless closed i do discard <| liftCount i
    let part ← mkAppM ``Array.extract #[v, i, j']
    return ← done part (← if t.loader?.isSome then mkAppOptM ``map_extract_eq #[none, none, none, none, none, some i, none, none, some h, some hj] else do
      mkCongr (← mkCongrFun (← mkCongrArg (mkApp (mkConst ``Array.extract [0]) t.E) h) i) hj)
  | (``HAppend.hAppend, #[_, _, _, _, xs, ys]) =>
    let (v, h) ← liftArray t facts xs
    let (u, h') ← liftArray t facts ys
    let both ← mkAppM ``HAppend.hAppend #[v, u]
    return ← done both (← if t.loader?.isSome then mkAppM ``map_append_eq #[h, h'] else mkCongr (← mkCongrArg e.appFn!.appFn! h) h')
  | (``Array.setIfInBounds, #[_, xs, i, y]) =>
    let (v, h) ← liftArray t facts xs
    let (y', hy) ← readElement t facts y
    let set ← mkAppM ``Array.setIfInBounds #[v, i, y']
    let h ← if t.loader?.isSome then mkAppM ``map_set_eq #[i, h, hy] else
      mkCongr (← mkCongrFun (← mkCongrArg (mkApp (mkConst ``Array.setIfInBounds [0]) t.E) h) i) hy
    -- With a position that counts from 1.
    let int64 := (prim 64 true).get!
    let k? ← match ← getNatValue? i, i.getAppFnArgs with
      | some n, _ => pure (some (← numeral int64 (n + 1), none))
      | none, (``index, #[b]) => let (k, hb) ← liftInt int64 facts b; pure (some (k, some (b, hb)))
      | none, _ => pure none
    let some (k, hk?) := k? | return ← done set h
    let readable := mkApp4 (mkConst ``Array.setAt) t.E v k y'
    let hs ← match hk? with
      | none => mkEqRefl set
      | some (b, hb) => do
        let F ← withLocalDeclD `b (← inferType b) fun b => do mkLambdaFVars #[b] (← mkAppM ``Array.setIfInBounds #[v, mkApp (mkConst ``index) b, y'])
        mkCongrArg F hb
    return ← done readable (← mkEqTrans h (← castEq set readable hs))
  | _ => pure ()
  done (load e) (← mkEqRefl (load e))

/-- `readVariable` for an element of a vector: the proof is about the function `t.loader?`. -/
partial def readElement (t : Ty) (facts : Facts) (e : Expr) : MetaM (Expr × Expr) := do
  let (y, h) ← readVariable t facts e
  return (y, ← castEq ((t.loader?.map (mkApp · e)).getD e) y h)

/-- The machine's variable `e` as a readable value `y`, with a proof of `t.load e = y`. -/
partial def readVariable (t : Ty) (facts : Facts) (e : Expr) : MetaM (Expr × Expr) := do
  let done (y h : Expr) : MetaM (Expr × Expr) := return (y, ← castEq (t.load e) y h)
  match t with
  | .array t => liftArray t facts e
  | .count => return (e, ← mkEqRefl e)
  | .unit => done (t.load e) (← mkEqRefl (t.load e))
  | .struct name parts =>
    if let (``elem, #[_, inst, xs, i]) := e.getAppFnArgs then return ← liftWhole t facts inst xs i e
    let read ← (parts.zip (partsOf (parts.map (·.2.machine)) e)).mapM fun ((_, t), x) => readVariable t facts x
    let y := Ty.make name parts (read.map (·.1))
    let some name := name | throwError "a new tuple in a vector is not supported yet"
    done y (← read.foldlM (init := ← mkEqRefl (mkConst (name ++ `mk))) fun h (_, hx) => mkCongr h hx)
  | .string | .symbol _ =>
    let (x, h) ← liftParts facts (t.load e)
    return (x, h)
  | .float64 | .float32 =>
    let (e', h) ← simplified facts (t.load e)
    let x ← floatTerms e'
    done x h
  | .int p =>
    let (e', h) ← simplified facts e
    let (y, h') ← liftInt p facts e'
    let h ← castEq e (p.toBV y) (← mkEqTrans h h')
    done y (← mkCongrArg (mkConst (p.type ++ `ofBitVec)) h)
  | .bool =>
    if let (``elem, #[.const ``Bool _, inst, xs, i]) := e.getAppFnArgs then return ← liftWhole t facts inst xs i e
    let (e', h) ← liftParts facts e
    let (``Decidable.decide, #[q, inst]) := e'.getAppFnArgs | return ← done e' h
    let (q', hq) ← liftCond facts q
    let inst' ← synthInstance (mkApp (mkConst ``Decidable) q')
    done (mkApp2 (mkConst ``Decidable.decide) q' inst') (← mkEqTrans h (← mkAppOptM ``decide_congr' #[some q, some q', some inst, some inst', some hq]))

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
  if let some k ← sizeModulo? e then return ← done (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit n) k)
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
    if let some (q', h') ← knownFloatEq? a b then return (q', ← mkAppM ``Iff.trans #[h, h'])
    if let some (q', h') ← knownFloatEq? b a then
      return (q', ← mkAppM ``Iff.trans #[h, ← mkAppM ``Iff.trans #[← mkAppOptM ``eq_comm #[none, some a, some b], h']])
    let some p := typeIn? n [a, b] | return same
    let (x, hx) ← liftInt p facts a
    let (y, hy) ← liftInt p facts b
    let eq := mkApp (mkConst ``Eq [1]) (← inferType a)
    let h' ← mkCongr (← mkCongrArg eq hx) hy
    let l ← mkAppOptM (p.type ++ `toBitVec_inj) #[some x, some y]
    return (← mkEq x y, ← mkAppM ``Iff.trans #[h, ← mkAppM ``Iff.trans #[← mkAppM ``Iff.of_eq #[h'], l]])
  if let some (_, a, b) := q.eq? then
    -- The texts can be those of unknown elements.
    let texts (q' h : Expr) : MetaM (Expr × Expr) := do
      let (q'', same) ← liftParts facts q'
      return (q'', ← mkAppM ``Iff.trans #[h, ← mkAppM ``Iff.of_eq #[same]])
    if let some (q', h) ← unknownEq? a b then return ← texts q' h
    if let some (q', h) ← unknownEq? b a then return ← texts q' (← mkAppM ``Iff.trans #[← mkAppOptM ``eq_comm #[none, some a, some b], h])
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
    if b.hasLooseBVars then return same
    let implication : MetaM (Expr × Expr) := do
      unless ← isProp a do return same
      let (q', h) ← liftProp facts (mkApp2 (mkConst ``Or) (mkApp (mkConst ``Not) a) b)
      return (q', ← mkAppM ``Iff.trans #[mkApp2 (mkConst ``imp_or) a b, h])
    let (``Eq, #[_, d, .const ``Bool.false _]) := a.getAppFnArgs | implication
    let (``Decidable.decide, #[p, inst]) := d.getAppFnArgs | implication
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
    | _ => return if (← sizeModulo? e).isSome then some 64 else none
  /-- The type whose payloads occur in `es`; the signed one if there is none. -/
  typeIn? (n : Nat) (es : List Expr) : Option Prim :=
    (prims.find? fun p => p.width == n && es.any fun e => (e.find? (·.isConstOf (p.type ++ `toBitVec))).isSome) <|> prim n true

/-- `q` simplified and typed, with `q ↔ q'`. -/
partial def liftCond (facts : Facts) (q : Expr) : MetaM (Expr × Expr) := do
  let (q₁, h₁) ← simplified facts q
  let (q', h) ← liftProp facts (← floatTerms q₁)
  return (q', ← mkAppM ``Iff.trans #[← mkAppM ``Iff.of_eq #[h₁], h])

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
actual payload gives the readable result, even for a noncanonical NaN, and so for the elements of a vector. -/
def lift (t : Ty) (facts : Facts) (e : Expr) : MetaM (Expr × Expr) := do
  match t with
  | .int _ | .bool =>
    let (e', h₁) ← simplified facts e
    let (x, h) ← match t with
      | .int p => liftInt p facts e'
      | _ => liftBool facts (← floatTerms e')
    return (x, ← castEq e (t.stored x) (← mkEqTrans h₁ h))
  | _ => readVariable t facts e

end J2L.Import
