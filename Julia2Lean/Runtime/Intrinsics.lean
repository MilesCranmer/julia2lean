import Julia2Lean.Runtime.Types
import Init.Data.Float

namespace J2L

/-- src/runtime_intrinsics.c:jl_iintrinsic_1. Bool results retain their low bit. -/
def integerValue (w : World) (t : JType) (n : Nat) (i : Int) : Val :=
  let b := BitVec.ofInt n i
  if t == .dt w.wk.bool [] then boolVal w (b.toNat % 2 == 1) else .bits t n b

def signedMin (n : Nat) : Int := -(Int.ofNat (2 ^ (n-1)))
def signedMax (n : Nat) : Int := Int.ofNat (2 ^ (n-1)) - 1

def countLowZeros : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, a => if a % 2 == 1 then 0 else 1 + countLowZeros n (a/2)

def popCount : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, a => a % 2 + popCount n (a/2)

def reverseBytes : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, a => (a % 256) * 256^n + reverseBytes n (a/256)

/-- src/runtime_intrinsics.c:jl_intrinsiclambda_checked, jl_intrinsiclambda_checkeddiv;
src/intrinsics.cpp:emit_intrinsic. Arithmetic uses exactly the operand bit width. -/
def integerBinary (w : World) (heap : Heap) (op : Builtin) (a b : Val) : Result Val :=
  match a,b with
  | .bits t n x,.bits s m y =>
    if n == 0 then .gap "zero-width integer intrinsic"
    else if op != .shl_int && op != .lshr_int && op != .ashr_int && (t != s || n != m) then
      errorResult w "intrinsic argument types must match"
    else
      let sx := x.toInt
      let sy := y.toInt
      let ux := x.toNat
      let uy := y.toNat
      let value := fun i => Result.ok (integerValue w t n i)
      let bitsVal := fun (r : BitVec n) =>
        if t == .dt w.wk.bool [] then boolVal w (r.toNat % 2 == 1) else .bits t n r
      let checked := fun (i : Int) => do
        let overflow := i < signedMin n || i > signedMax n
        tupleVal w heap [integerValue w t n i, boolVal w overflow]
      let divide := fun (signed rem checked : Bool) =>
        let overflow := signed && sx == signedMin n && sy == -1
        if uy == 0 || (overflow && !rem) then
          if checked then raise w w.wk.divideError [] else .ub "integer division has an invalid LLVM operand"
        else if overflow then
          if checked then value 0 else .ub "signed remainder overflows its LLVM operand"
        else if signed then value (if rem then sx.tmod sy else sx.tdiv sy)
        else value (Int.ofNat (if rem then ux % uy else ux / uy))
      match op with
      | .add_int => value (sx + sy)
      | .sub_int => value (sx - sy)
      | .mul_int => value (sx * sy)
      | .and_int => value (Int.ofNat (Nat.land ux uy))
      | .or_int => value (Int.ofNat (Nat.lor ux uy))
      | .xor_int => value (Int.ofNat (Nat.xor ux uy))
      | .shl_int => if uy >= n then value 0 else value (Int.ofNat (ux * 2^uy))
      | .lshr_int => if uy >= n then value 0 else value (Int.ofNat (ux / 2^uy))
      | .ashr_int => if uy >= n then value (if sx < 0 then -1 else 0) else value (sx / Int.ofNat (2^uy))
      | .flipsign_int => value (if sy < 0 then -sx else sx)
      | .sdiv_int => divide true false false
      | .udiv_int => divide false false false
      | .srem_int => divide true true false
      | .urem_int => divide false true false
      | .checked_sdiv_int => divide true false true
      | .checked_udiv_int => divide false false true
      | .checked_srem_int => divide true true true
      | .checked_urem_int => divide false true true
      | .checked_sadd_int => checked (sx+sy)
      | .checked_uadd_int =>
        if h : m = n then
          let y : BitVec n := h ▸ y
          let r := x + y
          let ov := if t == .dt w.wk.bool [] then x.toNat + y.toNat ≥ 2 else r.toNat < x.toNat
          tupleVal w heap [bitsVal r, boolVal w ov]
        else errorResult w "intrinsic argument types must match"
      | .checked_ssub_int => checked (sx-sy)
      | .checked_usub_int =>
        if h : m = n then
          let y : BitVec n := h ▸ y
          let r := x - y
          tupleVal w heap [bitsVal r, boolVal w (x.toNat < y.toNat)]
        else errorResult w "intrinsic argument types must match"
      | .checked_smul_int => checked (sx*sy)
      | .checked_umul_int =>
        if h : m = n then
          let y : BitVec n := h ▸ y
          let r := x * y
          tupleVal w heap [bitsVal r, boolVal w (x != 0 && (r / x) != y)]
        else errorResult w "intrinsic argument types must match"
      | .eq_int => pure (boolVal w (ux == uy))
      | .ne_int => pure (boolVal w (ux != uy))
      | .slt_int => pure (boolVal w (sx < sy))
      | .sle_int => pure (boolVal w (sx <= sy))
      | .ult_int => pure (boolVal w (ux < uy))
      | .ule_int => pure (boolVal w (ux <= uy))
      | _ => .gap ("unmodelled binary integer intrinsic: " ++ op.name)
  | _,_ => if containsAddress a || containsAddress b then .gap addressChoiceGap
           else errorResult w "integer intrinsic requires primitive arguments"

/-- src/runtime_intrinsics.c:jl_bswap_int, jl_intrinsiclambda_u1, jl_iintrinsic_1. -/
def integerUnary (w : World) (op : Builtin) (a : Val) : Result Val :=
  match a with
  | .bits t n b =>
    let value := fun i => Result.ok (integerValue w t n i)
    match op with
    | .neg_int => value (-b.toInt)
    | .not_int => value (-b.toInt - 1)
    | .ctpop_int => value (popCount n b.toNat)
    | .cttz_int => value (countLowZeros n b.toNat)
    | .ctlz_int => value (if b.toNat == 0 then n else n - (b.toNat.log2+1))
    | .bswap_int => value (reverseBytes (n/8) b.toNat)
    | _ => .gap ("unmodelled unary integer intrinsic: " ++ op.name)
  | _ => if containsAddress a then .gap addressChoiceGap
         else errorResult w "integer intrinsic requires a primitive argument"

def floatFormat (w : World) (t : JType) (n : Nat) : Bool :=
  (t == .dt w.wk.float64 [] && n == 64) || (t == .dt w.wk.float32 [] && n == 32) ||
    (t == .dt w.wk.float16 [] && n == 16)

def fractionBits (n : Nat) : Nat := if n == 16 then 10 else if n == 32 then 23 else 52
def exponentBits (n : Nat) : Nat := if n == 16 then 5 else if n == 32 then 8 else 11
def exponentBias (n : Nat) : Nat := if n == 16 then 15 else if n == 32 then 127 else 1023

def isNaNBits (n b : Nat) : Bool :=
  let p := fractionBits n
  b / 2^p % 2^(exponentBits n) == 2^(exponentBits n)-1 && b % 2^p != 0

def quietNaN (n b : Nat) : Nat := Nat.lor b (2^(fractionBits n-1))
def defaultNaN (cfg : Config) (n : Nat) : Nat :=
  (2^(exponentBits n)-1) * 2^(fractionBits n) + 2^(fractionBits n-1) +
    (if cfg.negativeDefaultNaN then 2^(n-1) else 0)

def floatBitsVal (t : JType) (n b : Nat) : Val := .bits t n (BitVec.ofNat n b)

/-- Bits of the float nearest `(-1)^neg * m * 2^e` (`m > 0`), ties to even, as IEEE 754
rounds an exact result; a value beyond the largest finite float rounds to infinity. -/
def roundBits (n : Nat) (neg : Bool) (m : Nat) (e : Int) : Nat :=
  let p := fractionBits n + 1
  let bias := exponentBias n
  let top : Int := e + Int.ofNat (Nat.log2 m)
  let qexp : Int := max top (1 - Int.ofNat bias) - Int.ofNat (p - 1)
  let (q, qexp) :=
    if qexp ≤ e then (m * 2^(e - qexp).toNat, qexp)
    else
      let s := (qexp - e).toNat
      let q := m / 2^s
      let r := m % 2^s
      let q := if 2*r > 2^s || (2*r == 2^s && q % 2 == 1) then q + 1 else q
      if q == 2^p then (2^(p-1), qexp + 1) else (q, qexp)
  let signBit := if neg then 2^(n-1) else 0
  let expField : Int := if q < 2^(p-1) then 0 else qexp + Int.ofNat (p - 1 + bias)
  if expField ≥ Int.ofNat (2^(exponentBits n) - 1) then signBit + (2^(exponentBits n) - 1) * 2^(p-1)
  else signBit + expField.toNat * 2^(p-1) + q % 2^(p-1)

def fromIntegerFloat (n : Nat) (i : Int) : Nat :=
  if n == 16 then (if i == 0 then 0 else roundBits 16 (i < 0) i.natAbs 0)
  else if n == 32 then (Float32.ofModel (Float32.Model.ofInt i)).toBits.toNat
  else (Float.ofModel (Float.Model.ofInt i)).toBits.toNat

/-- Decode the exact binary value before truncation, avoiding host conversion overflow. -/
def floatTruncParts (n b : Nat) : Int × Nat × Nat :=
  let p := fractionBits n
  let exp := b / 2^p % 2^(exponentBits n)
  let frac := b % 2^p
  let mant := if exp == 0 then frac else 2^p + frac
  let e := Int.ofNat (if exp == 0 then 1 else exp) - Int.ofNat (exponentBias n + p)
  let (whole,rem,den) := if e >= 0 then (mant * 2^e.toNat,0,1)
                        else (mant / 2^(-e).toNat,mant % 2^(-e).toNat,2^(-e).toNat)
  (if b / 2^(n-1) == 0 then Int.ofNat whole else -Int.ofNat whole,rem,den)

/-- src/runtime_intrinsics.c:ceil_float, floor_float, trunc_float, rint_float.
Bit-level rounding preserves signed zero and uses ties-to-even for rint. -/
def roundFloatBits (op : Builtin) (n b : Nat) : Nat :=
  let exp := b / 2^(fractionBits n) % 2^(exponentBits n)
  if exp == 2^(exponentBits n)-1 then b
  else
    let (i,r,d) := floatTruncParts n b
    let neg := b / 2^(n-1) != 0
    let away := match op with
      | .floor_llvm => neg && r != 0
      | .ceil_llvm => !neg && r != 0
      | .rint_llvm => 2*r > d || (2*r == d && i.natAbs % 2 == 1)
      | _ => false
    let j := i + if away then (if neg then -1 else 1) else 0
    if j == 0 then (if neg then 2^(n-1) else 0) else fromIntegerFloat n j

/-- Sign, integer significand and exponent of a finite float: `±m * 2^e`. -/
def floatParts (n b : Nat) : Bool × Nat × Int :=
  let fb := fractionBits n
  let exp := b / 2^fb % 2^(exponentBits n)
  let frac := b % 2^fb
  (b / 2^(n-1) != 0, if exp == 0 then frac else 2^fb + frac,
   Int.ofNat (if exp == 0 then 1 else exp) - Int.ofNat (exponentBias n + fb))

/-- LLVM `fpext` and `fptrunc` (src/runtime_intrinsics.c:fpext, fptrunc): the float of
format `n` nearest the float `b` of format `m`, ties to even, so exact when widening. A
NaN keeps its sign and the high bits of its payload, quieted. -/
def convertFloatBits (m n b : Nat) : Nat :=
  let sign := b / 2^(m-1) * 2^(n-1)
  let infBits := (2^(exponentBits n) - 1) * 2^(fractionBits n)
  let mag := b % 2^(m-1)
  if isNaNBits m b then
    let payload := b % 2^(fractionBits m)
    quietNaN n (sign + infBits + if n ≥ m then payload * 2^(fractionBits n - fractionBits m)
      else payload / 2^(fractionBits m - fractionBits n))
  else if mag == (2^(exponentBits m) - 1) * 2^(fractionBits m) then sign + infBits
  else if mag == 0 then sign
  else let (neg, mt, e) := floatParts m b; roundBits n neg mt e

/-- Whether `a * b` multiplies an infinity by a zero, an invalid operation. -/
def infTimesZero (n a b : Nat) : Bool :=
  let mag := fun x => x % 2^(n-1)
  let infMag := (2^(exponentBits n) - 1) * 2^(fractionBits n)
  (mag a == infMag && mag b == 0) || (mag a == 0 && mag b == infMag)

/-- src/runtime_intrinsics.c:fma_float, LLVM `llvm.fma`: `a*b + c` rounded once, for
operands that are not NaN. An exact zero sum is `-0` only when both addends are `-0`. -/
def fmaBits (cfg : Config) (n a b c : Nat) : Nat :=
  let mag := fun x => x % 2^(n-1)
  let infMag := (2^(exponentBits n) - 1) * 2^(fractionBits n)
  let sgn := fun x => x / 2^(n-1) != 0
  let pneg := sgn a != sgn b
  let isInf := fun x => mag x == infMag
  if infTimesZero n a b then defaultNaN cfg n
  else if isInf a || isInf b then
    if isInf c && sgn c != pneg then defaultNaN cfg n else (if pneg then 2^(n-1) else 0) + infMag
  else if isInf c then c
  else
    let (_, ma, ea) := floatParts n a
    let (_, mb, eb) := floatParts n b
    let (cneg, mc, ec) := floatParts n c
    let e := min (ea + eb) ec
    let pr := ma * mb * 2^(ea + eb - e).toNat
    let cv := mc * 2^(ec - e).toNat
    let s : Int := (if pneg then -Int.ofNat pr else Int.ofNat pr) + (if cneg then -Int.ofNat cv else Int.ofNat cv)
    if s == 0 then (if pr == 0 && cv == 0 && pneg && cneg then 2^(n-1) else 0)
    else roundBits n (s < 0) s.natAbs e

/-- The NaN operand an operation returns (before quieting), given the operands in the
instruction's order. AArch64 (FPProcessNaNs in the Arm ARM) prefers the first signaling
NaN over the first quiet one; x86 SSE returns the first NaN. -/
def propagatedNaN (cfg : Config) (n : Nat) (ops : List Nat) : Option Nat :=
  let first := ops.find? (isNaNBits n)
  match cfg.targetArch with
  | .aarch64 => (ops.find? fun b => isNaNBits n b && b / 2^(fractionBits n - 1) % 2 == 0).orElse fun _ => first
  | _ => first

/-- The floating-point operations whose NaN results have a sign and payload that LLVM
chooses: those that end in `chosenNaN`. -/
def Builtin.choosesNaN : Builtin → Bool
  | .add_float | .sub_float | .mul_float | .div_float | .fma_float | .muladd_float
  | .sqrt_llvm | .min_float | .max_float | .floor_llvm | .ceil_llvm | .trunc_llvm | .rint_llvm
  | .fpext | .fptrunc => true
  | _ => false

def Config.numbered (cfg : Config) (n : Nat) : Config := { cfg with nanNumber := n }

/-- The configuration for a call of `op`, if `n` operations chose a NaN before. -/
def Config.forCall (cfg : Config) (op : Builtin) (n : Nat) : Config :=
  if op.choosesNaN then cfg.numbered n else cfg

/-- The bits a floating-point intrinsic of width `n` returns when the target's instruction
gives `r`: a NaN `r` becomes a quiet NaN of the sign and payload `Config.nanChoice` picks;
other results pass through. -/
def chosenNaN (cfg : Config) (n r : Nat) : Nat :=
  match cfg.nanChoice with
  | some choose =>
    if isNaNBits n r then
      let (neg, payload) := choose cfg.nanNumber
      (if neg then 2^(n-1) else 0) +
        quietNaN n ((2^(exponentBits n) - 1) * 2^(fractionBits n) + payload % 2^(fractionBits n - 1))
    else r
  | none => r

/-- src/runtime_intrinsics.c:un_fintrinsic, bi_fintrinsic, bool_fintrinsic.
The NaN operand `propagatedNaN` picks propagates with its payload quieted; an unfused
`muladd` multiplies first, a fused one is `fma`, and AArch64's `fmadd` takes the addend
first. An invalid operation creates the target architecture's default NaN. Payloads
never pass through Lean's payload-canonicalizing Float.ofBits. Float16 `+ - * /` and
`sqrt` compute in Float32 and round back: Float32 carries more than twice Float16's
precision, so this gives the correctly rounded result of native half instructions
(AArch64) and of Julia's demotion to Float32 elsewhere. `fuseMuladd` is the choice for a
`muladd` (`Config.fusedMuladd`); other operations ignore it. -/
def floatIntrinsic (w : World) (cfg : Config) (op : Builtin) (args : List Val) (fuseMuladd : Bool) :
    Result Val := do
  let unsupported := fun () => if args.any containsAddress then addressChoiceGap else "unsupported floating format"
  let (t,n,a) ← match args.head? with
    | some (.bits t n b) => pure (t,n,b.toNat)
    | some (.pointer ..) => .gap (unsupported ())
    | _ => if args.any containsAddress then .gap addressChoiceGap
           else errorResult w "float intrinsic requires primitive arguments"
  if !floatFormat w t n then return ← .gap (unsupported ())
  let mismatch : Unit → Result Nat := fun () =>
    if args.any containsAddress then .gap addressChoiceGap
    else errorResult w "float intrinsic argument types must match"
  let bs ← args.mapM (fun v => match v with
    | .bits s m b => if s == t && m == n then pure b.toNat else mismatch ()
    | .pointer .. => mismatch ()
    | _ => if args.any containsAddress then .gap addressChoiceGap
           else errorResult w "float intrinsic requires primitive arguments")
  let b := (bs[1]?).getD 0
  let c := (bs[2]?).getD 0
  let fused := op == .fma_float || (op == .muladd_float && fuseMuladd)
  -- The unfused product of `muladd` is a NaN operand of its sum: a propagated one, or
  -- the default NaN of an invalid `Inf * 0`.
  let product := (propagatedNaN cfg n [a, b]).map (quietNaN n) <|>
    if infTimesZero n a b then some (defaultNaN cfg n) else none
  let nan := if fused then propagatedNaN cfg n [c, a, b] else match op with
    | .muladd_float => propagatedNaN cfg n (product.toList ++ [c])
    | _ => propagatedNaN cfg n bs
  let sign := 2^(n-1)
  let exact := fun r => Result.ok (floatBitsVal t n r)
  let result := fun r => exact (chosenNaN cfg n r)
  if fused then
    -- Arm ARM FPMulAdd: `Inf * 0` with a quiet NaN addend gives the default NaN.
    if cfg.targetArch == .aarch64 && infTimesZero n a b && isNaNBits n c && c / 2^(fractionBits n - 1) % 2 == 1 then
      return ← result (defaultNaN cfg n)
    return ← result (match nan with | some q => quietNaN n q | none => fmaBits cfg n a b c)
  if op == .fpiseq then return boolVal w ((isNaNBits n a && isNaNBits n b) || a == b)
  if op == .abs_float then return ← exact (a % sign)
  if op == .neg_float then return ← exact (Nat.xor a sign)
  if op == .copysign_float then return ← exact (a % sign + (b / sign) * sign)
  if op == .floor_llvm || op == .ceil_llvm || op == .trunc_llvm || op == .rint_llvm then
    return ← result (if isNaNBits n a then quietNaN n a else roundFloatBits op n a)
  let cmp := fun (eq lt le : Bool) =>
    match op with
    | .eq_float => eq
    | .ne_float => !eq
    | .lt_float => lt
    | .le_float => le
    | _ => false
  if op == .eq_float || op == .ne_float || op == .lt_float || op == .le_float then
    if nan.isSome then return boolVal w (op == .ne_float)
    else if n == 16 || n == 32 then
      let wide := fun v => if n == 16 then convertFloatBits 16 32 v else v
      let x := Float32.ofBits (UInt32.ofNat (wide a))
      let y := Float32.ofBits (UInt32.ofNat (wide b))
      return boolVal w (cmp (x == y) (x < y) (x <= y))
    else
      let x := Float.ofBits (UInt64.ofNat a)
      let y := Float.ofBits (UInt64.ofNat b)
      return boolVal w (cmp (x == y) (x < y) (x <= y))
  if let some q := nan then return ← result (quietNaN n q)
  let out ← if n == 16 then
    let wide := fun v => Float32.ofBits (UInt32.ofNat (convertFloatBits 16 32 v))
    let narrow := fun (r : Float32) => convertFloatBits 32 16 r.toBits.toNat
    let (x, y, z) := (wide a, wide b, wide c)
    match op with
      | .add_float => pure (narrow (x+y))
      | .sub_float => pure (narrow (x-y))
      | .mul_float => pure (narrow (x*y))
      | .div_float => pure (narrow (x/y))
      | .muladd_float => pure (narrow (wide (narrow (x*y)) + z))
      | .sqrt_llvm => pure (narrow x.sqrt)
      | .min_float => pure (if (x-y).toBits.toNat / 2^31 != 0 then a else b)
      | .max_float => pure (if (x-y).toBits.toNat / 2^31 != 0 then b else a)
      | _ => .gap ("unmodelled floating intrinsic: " ++ op.name)
  else if n == 32 then
    let x := Float32.ofBits (UInt32.ofNat a)
    let y := Float32.ofBits (UInt32.ofNat b)
    let z := Float32.ofBits (UInt32.ofNat c)
    let r ← match op with
      | .add_float => pure (x+y)
      | .sub_float => pure (x-y)
      | .mul_float => pure (x*y)
      | .div_float => pure (x/y)
      | .muladd_float => pure ((x*y)+z)
      | .sqrt_llvm => pure x.sqrt
      | .min_float => pure (if (x-y).toBits.toNat / sign != 0 then x else y)
      | .max_float => pure (if (x-y).toBits.toNat / sign != 0 then y else x)
      | _ => .gap ("unmodelled floating intrinsic: " ++ op.name)
    pure r.toBits.toNat
  else
    let x := Float.ofBits (UInt64.ofNat a)
    let y := Float.ofBits (UInt64.ofNat b)
    let z := Float.ofBits (UInt64.ofNat c)
    let r ← match op with
      | .add_float => pure (x+y)
      | .sub_float => pure (x-y)
      | .mul_float => pure (x*y)
      | .div_float => pure (x/y)
      | .muladd_float => pure ((x*y)+z)
      | .sqrt_llvm => pure x.sqrt
      | .min_float => pure (if (x-y).toBits.toNat / sign != 0 then x else y)
      | .max_float => pure (if (x-y).toBits.toNat / sign != 0 then y else x)
      | _ => .gap ("unmodelled floating intrinsic: " ++ op.name)
    pure r.toBits.toNat
  result (if isNaNBits n out then defaultNaN cfg n else out)

/-- src/intrinsics.cpp:generic_cast; base/float.jl:unsafe_trunc. Julia freezes
out-of-range conversions into arbitrary bits. These defaults are choices, never
a Julia guarantee: AArch64 scalar instructions saturate (NaN becomes zero), with
narrow destinations truncated after promotion; x86 selects integer-indefinite. -/
def frozenFloatToInt (cfg : Config) (op : Builtin) (t : JType)
    (n m b : Nat) (i : Option Int) : Result Nat := do
  match cfg.floatToIntChoice with
  | some choose => pure (choose
      { arch := cfg.targetArch, target := t, width := n, sourceWidth := m, bits := b, signed := op == .fptosi })
  | none => match cfg.targetArch with
    | .aarch64 =>
      if n == 0 || n > 64 then return ← .gap "frozen conversion needs a configured result for this width"
      let width := if n <= 32 then 32 else 64
      let signed := op == .fptosi || n != width
      let lo := if signed then signedMin width else 0
      let hi := if signed then signedMax width else Int.ofNat (2^width)-1
      let j := match i with
        | some i => max lo (min hi i)
        | none =>
          if b % 2^(fractionBits m) != 0 then 0
          else if b / 2^(m-1) == 0 then hi else lo
      pure (BitVec.ofInt n j).toNat
    | .x86_64 => pure (2^(n-1))
    | .unknown => .gap "frozen conversion needs a configured result for this target"

/-- src/runtime_intrinsics.c:jl_intrinsic_cvt; src/intrinsics.cpp:generic_cast.
In-range conversions are exact; out-of-range results follow the freeze choice. -/
def convertIntrinsic (w : World) (cfg : Config) (op : Builtin) (dest a : Val) : Result Val :=
  match dest,a with
  | .type_ t,.bits s m b =>
    match primitiveWidth w t with
    | none => errorResult w "conversion target is not a primitive type"
    | some n =>
      let value := fun i => Result.ok (integerValue w t n i)
      let floats := floatFormat w s m
      match op with
      | .bitcast =>
        if n == m then value b.toNat
        else errorResult w "bitcast: argument bitsize does not match bitsize of target type"
      | .sext_int => if n > m then value b.toInt else errorResult w "SExt: output bitsize must be > input bitsize"
      | .zext_int => if n > m then value b.toNat else errorResult w "ZExt: output bitsize must be > input bitsize"
      | .trunc_int => if n < m then value b.toNat else errorResult w "Trunc: output bitsize must be < input bitsize"
      | .sitofp | .uitofp =>
        if !floatFormat w t n then .gap "integer conversion to unsupported floating format"
        else pure (floatBitsVal t n (fromIntegerFloat n (if op == .sitofp then b.toInt else b.toNat)))
      | .fptosi | .fptoui =>
        if !floats then .gap "integer conversion from unsupported floating format"
        else do
          let exp := b.toNat / 2^(fractionBits m) % 2^(exponentBits m)
          if exp == 2^(exponentBits m)-1 then
            value (← frozenFloatToInt cfg op t n m b.toNat none)
          else
            let (i,_,_) := floatTruncParts m b.toNat
            let valid := if op == .fptosi then signedMin n <= i && i <= signedMax n else 0 <= i && i < Int.ofNat (2^n)
            if valid then value i
            else value (← frozenFloatToInt cfg op t n m b.toNat (some i))
      | .fpext =>
        if !floats || !floatFormat w t n then .gap "floating extension of an unmodelled format"
        else if n ≤ m then errorResult w "fpext: output bitsize must be > input bitsize"
        else pure (floatBitsVal t n (chosenNaN cfg n (convertFloatBits m n b.toNat)))
      | .fptrunc =>
        if !floats || !floatFormat w t n then .gap "floating truncation of an unmodelled format"
        else if n ≥ m then errorResult w "fptrunc: output bitsize must be < input bitsize"
        else pure (floatBitsVal t n (chosenNaN cfg n (convertFloatBits m n b.toNat)))
      | _ => .gap ("unmodelled conversion intrinsic: " ++ op.name)
  | _,_ => if containsAddress dest || containsAddress a then .gap addressChoiceGap
           else errorResult w "conversion intrinsic requires a type and a primitive value"

def isAddressOperand (w : World) (v : Val) : Bool :=
  match v with
  | .bits t _ _ => isPointerType w t
  | .pointer .. => true
  | _ => false

/-- src/runtime_intrinsics.c computes on a `Ptr` operand's bits, its numeric address, and
a `Ptr` result is again an address. `f` is the intrinsic on such operands. -/
def onAddresses (w : World) (cfg : Config) (f : List Val → Result Val) (args : List Val) : Result Val := do
  let number : Val → Result Val := fun v => match v with
    | .pointer t p x => do
      if !isPointerType w t then return ← .gap addressChoiceGap
      return .bits t 64 (BitVec.ofNat 64 (← cfg.addressNumber (.addr p x)))
    | _ => plain v
  match ← f (← args.mapM number) with
  | v@(.bits t _ b) =>
    if isPointerType w t then return (← cfg.numberPointer b.toNat).val t
    return v
  | v => plain v
where
  plain (v : Val) : Result Val :=
    if containsAddress v then .gap addressChoiceGap
    else if let .struct_ .. := v then .gap "checked arithmetic on pointers"
    else .ok v

/-- src/runtime_intrinsics.c:1166; base/pointer.jl:310-315. Compare and
subtract offsets only within one allocation. Addition moves a pointer. -/
def addressBinary (w : World) (heap : Heap) (cfg : Config) (op : Builtin) (a b : Val) :
    Result Val := do
  match a, b with
  | .pointer t p x, .pointer s q y =>
    if emptyAlias w heap (.addr p x) (.addr q y) then return ← .gap emptyAddressGap
    if cfg.addressChoice.isSome then return ← numeric
    if t != s then return ← .gap addressChoiceGap
    if op == .eq_int || op == .ne_int then
      let eq ← addressEqual w heap cfg (.addr p x) (.addr q y)
      return boolVal w (if op == .eq_int then eq else !eq)
    let d ← offsetDifference w heap (p, Int.ofNat x.bytes) (q, Int.ofNat y.bytes)
    match op with
    | .ult_int | .slt_int => return boolVal w (d < 0)
    | .ule_int | .sle_int => return boolVal w (d ≤ 0)
    | .sub_int =>
      let bits := BitVec.ofInt 64 d
      if isPointerType w t then return (← cfg.numberPointer bits.toNat).val t
      return .bits t 64 bits
    | _ => .gap addressChoiceGap
  | .pointer t p x, .bits s 64 k => mixed t (.addr p x) s k.toNat true
  | .bits s 64 k, .pointer t p x => mixed t (.addr p x) s k.toNat false
  | _, _ => numeric
where
  mixed (t : JType) (p : Pointer) (s : JType) (k : Nat) (left : Bool) : Result Val := do
    if cfg.addressChoice.isSome then return ← numeric
    if t != s then return ← .gap addressChoiceGap
    if op == .eq_int || op == .ne_int then
      let eq ← equalToNumber w heap p k
      return boolVal w (if op == .eq_int then eq else !eq)
    if op == .add_int || (op == .sub_int && left) then
      return (← cfg.movePointer p (if op == .add_int then Int.ofNat k else -Int.ofNat k)).val t
    .gap addressChoiceGap
  numeric : Result Val :=
    onAddresses w cfg (fun xs => integerBinary w heap op (xs.headD a) (xs.getLastD b)) [a, b]

/-- src/runtime_intrinsics.c:402; base/boot.jl:1020-1021. Without a
placement, a machine-word bitcast retains the pointer for a later inverse cast. -/
def convertPointer (w : World) (cfg : Config) (op : Builtin) (dest a : Val) : Result Val :=
  let word := fun (t : JType) => t == .dt w.wk.int64 [] || t == .dt w.wk.uint64 []
  match dest, a with
  | .type_ t, .pointer s p x =>
    let preserve := (isPointerType w s && isPointerType w t) ||
      (cfg.addressChoice.isNone && (isPointerType w t || word t))
    if op == .bitcast && preserve then .ok (.pointer t p x) else numeric
  | .type_ t, .bits s .. =>
    if isPointerType w t && !(op == .bitcast && isPointerType w s) then numeric
    else convertIntrinsic w cfg op dest a
  | _, _ => convertIntrinsic w cfg op dest a
where
  numeric : Result Val :=
    onAddresses w cfg (fun xs => convertIntrinsic w cfg op dest (xs.headD a)) [a]

/-- `fuse` is the choice for a `muladd` (`Config.fusedMuladd`). -/
def intrinsic (w : World) (heap : Heap) (cfg : Config) (op : Builtin) (args : List Val)
    (fuse : Option Bool) : Result Val :=
  match op,args with
  | .neg_int,[a] | .not_int,[a] | .ctpop_int,[a] | .ctlz_int,[a] | .cttz_int,[a] | .bswap_int,[a] =>
    match isAddressOperand w a with
    | false => integerUnary w op a
    | true => onAddresses w cfg (fun xs => integerUnary w op (xs.headD a)) [a]
  | .add_int,[a,b] | .sub_int,[a,b] | .mul_int,[a,b] | .and_int,[a,b] | .or_int,[a,b] | .xor_int,[a,b]
  | .shl_int,[a,b] | .lshr_int,[a,b] | .ashr_int,[a,b] | .flipsign_int,[a,b]
  | .sdiv_int,[a,b] | .udiv_int,[a,b] | .srem_int,[a,b] | .urem_int,[a,b]
  | .checked_sdiv_int,[a,b] | .checked_udiv_int,[a,b] | .checked_srem_int,[a,b] | .checked_urem_int,[a,b]
  | .checked_sadd_int,[a,b] | .checked_uadd_int,[a,b] | .checked_ssub_int,[a,b] | .checked_usub_int,[a,b]
  | .checked_smul_int,[a,b] | .checked_umul_int,[a,b]
  | .eq_int,[a,b] | .ne_int,[a,b] | .slt_int,[a,b] | .sle_int,[a,b] | .ult_int,[a,b] | .ule_int,[a,b] =>
    match isAddressOperand w a || isAddressOperand w b with
    | false => integerBinary w heap op a b
    | true => addressBinary w heap cfg op a b
  | .bitcast,[t,a] | .sext_int,[t,a] | .zext_int,[t,a] | .trunc_int,[t,a]
  | .sitofp,[t,a] | .uitofp,[t,a] | .fptosi,[t,a] | .fptoui,[t,a] | .fpext,[t,a] | .fptrunc,[t,a] =>
    convertPointer w cfg op t a
  | .muladd_float,[_,_,_] => match fuse with
    | some fuse => floatIntrinsic w cfg op args fuse
    | none => if args.any containsAddress then .gap addressChoiceGap
              else .gap "muladd fusion depends on the CPU's features on this target"
  | .abs_float,[_] | .neg_float,[_] | .ceil_llvm,[_] | .floor_llvm,[_] | .trunc_llvm,[_] | .rint_llvm,[_]
  | .sqrt_llvm,[_] | .add_float,[_,_] | .sub_float,[_,_] | .mul_float,[_,_] | .div_float,[_,_]
  | .min_float,[_,_] | .max_float,[_,_] | .copysign_float,[_,_] | .eq_float,[_,_] | .ne_float,[_,_]
  | .lt_float,[_,_] | .le_float,[_,_] | .fpiseq,[_,_] | .fma_float,[_,_,_] =>
    floatIntrinsic w cfg op args false
  | .add_float_fast, _ | .sub_float_fast, _ | .mul_float_fast, _ | .div_float_fast, _
  | .min_float_fast, _ | .max_float_fast, _ | .eq_float_fast, _ | .ne_float_fast, _
  | .lt_float_fast, _ | .le_float_fast, _ | .neg_float_fast, _ | .sqrt_llvm_fast, _ =>
    .gap (op.name ++ ": @fastmath allows any rewriting that is right for real numbers, so no finite list of answers exists; write the formula without @fastmath")
  | .llvmcall, _ => .gap "llvmcall: inline LLVM IR is not modelled"
  -- src/runtime_intrinsics.c:jl_have_fma, src/llvm-cpufeatures.cpp:have_fma: only
  -- Float32 and Float64 can have hardware FMA; every other DataType returns false.
  | .have_fma,[x] => match x with
    | .type_ (.dt n _) =>
      if n == w.wk.float32 then match cfg.haveFma with
        | some (f32, _) => .ok (boolVal w f32)
        | none => .gap "have_fma on a target whose FMA support depends on CPU features"
      else if n == w.wk.float64 then match cfg.haveFma with
        | some (_, f64) => .ok (boolVal w f64)
        | none => .gap "have_fma on a target whose FMA support depends on CPU features"
      else .ok (boolVal w false)
    | .type_ (.union _) | .type_ (.unionAll ..) | .type_ .bottom | .type_ (.vararg ..) =>
      typeError w "have_fma" (.dt w.wk.dataType []) x
    | .type_ _ => .gap "have_fma of a native type wrapper"
    | _ => if containsAddress x then .gap addressChoiceGap
           else typeError w "have_fma" (.dt w.wk.dataType []) x
  | _,_ => if args.any containsAddress then .gap addressChoiceGap
           else .gap ("unmodelled intrinsic or arity: " ++ op.name)

end J2L
