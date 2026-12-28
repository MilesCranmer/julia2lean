/-!
# The C library's `strtod`

`jl_try_substrtod` (src/rtutils.c) parses numbers with the C library's `strtod` in the
C locale (src/support/strtod.c). This is C99's `strtod` on a byte buffer: leading
white space, an optional sign, then a decimal or hexadecimal number, `inf`,
`infinity` or `nan` (letters in any case), rounded to the nearest `double` with ties to
even, as both glibc and Apple's libc do.
-/

namespace J2L.Strtod

/-- C's `isspace` in the C locale. -/
def isSpace (b : Nat) : Bool := b == 32 || (9 ≤ b && b ≤ 13)

def lower (b : Nat) : Nat := if 65 ≤ b && b ≤ 90 then b + 32 else b

def decDigit (b : Nat) : Option Nat := if 48 ≤ b && b ≤ 57 then some (b - 48) else none

def hexDigit (b : Nat) : Option Nat :=
  match decDigit b with
  | some d => some d
  | none => if 97 ≤ lower b && lower b ≤ 102 then some (lower b - 87) else none

/-- The digits of `bs` from index `i` on, accumulated onto `m` in `base`: the value, the
number of digits, and the index after them. -/
def scanDigits (base : Nat) (digit : Nat → Option Nat) (bs : Array Nat) :
    Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, i, m, n => (m, n, i)
  | fuel+1, i, m, n => match bs[i]?.bind digit with
    | some d => scanDigits base digit bs fuel (i+1) (m*base + d) (n+1)
    | none => (m, n, i)

/-- An optional sign at index `i`: the sign and the index after it. -/
def scanSign (bs : Array Nat) (i : Nat) : Bool × Nat :=
  match bs[i]? with
  | some 45 => (true, i+1)
  | some 43 => (false, i+1)
  | _ => (false, i)

/-- A signed exponent introduced by the letter `letter` at index `i`: the exponent and
the index after it, or none when no digit follows (the letter is then not consumed). -/
def scanExponent (bs : Array Nat) (letter i : Nat) : Option (Int × Nat) :=
  if bs[i]?.map lower != some letter then none else
  let (neg, j) := scanSign bs (i+1)
  match scanDigits 10 decDigit bs bs.size j 0 0 with
  | (_, 0, _) => none
  | (e, _, k) => some (if neg then -Int.ofNat e else Int.ofNat e, k)

def infBits : Nat := 0x7FF0000000000000

/-- The bits of the `double` nearest `num / den` (both positive), ties to even, and
whether the result overflowed to infinity or underflowed to zero (`ERANGE`). -/
def nearest (num den : Nat) : Nat × Bool :=
  let k0 : Int := Int.ofNat (Nat.log2 num) - Int.ofNat (Nat.log2 den)
  let atLeast := fun (k : Int) =>
    if k ≥ 0 then num ≥ den * 2^k.toNat else num * 2^(-k).toNat ≥ den
  let k := if atLeast k0 then k0 else k0 - 1
  if k > 1023 then (infBits, true) else
  let e := max k (-1022)
  let s := 52 - e
  let (q, r, d) :=
    if s ≥ 0 then let n := num * 2^s.toNat; (n / den, n % den, den)
    else let d := den * 2^(-s).toNat; (num / d, num % d, d)
  let q := if 2*r > d || (2*r == d && q % 2 == 1) then q + 1 else q
  let (q, e) := if q == 2^53 then (2^52, e + 1) else (q, e)
  if e > 1023 then (infBits, true)
  else if q < 2^52 then (q, q == 0)
  else ((e + 1023).toNat * 2^52 + (q - 2^52), false)

/-- The `double` nearest `m * base^exp` (`base` 10 or 2), with the range error. The
magnitude is bounded first, so huge exponents never build huge numbers. -/
def scaled (m base : Nat) (exp : Int) : Nat × Bool :=
  if m == 0 then (0, false) else
  -- `base^(size-1) ≤ m < base^size`, so the value lies in `[base^(lo), base^(hi))`.
  let size : Int := if base == 10 then Int.ofNat (toString m).length else Int.ofNat (Nat.log2 m + 1)
  let lo := size - 1 + exp
  let hi := size + exp
  let (over, under) : Bool × Bool :=
    if base == 10 then (lo ≥ 309, hi ≤ -324) else (lo ≥ 1024, hi ≤ -1075)
  if over then (infBits, true)
  else if under then (0, true)
  else if exp ≥ 0 then nearest (m * base^exp.toNat) 1
  else nearest m (base^(-exp).toNat)

/-- `strtod` on the buffer `bs` (which ends where the C string ends): the result's bits,
the index where parsing stopped (0 when nothing was converted, as C's `endptr` is then
the start), and the range error. An error names a case this model does not cover. -/
def strtod (bs : Array Nat) : Except String (Nat × Nat × Bool) := do
  let (_, _, start) := (scanDigits 1 (fun b => if isSpace b then some 0 else none) bs bs.size 0 0 0)
  let (neg, i) := scanSign bs start
  let sign := if neg then 2^63 else 0
  let word := fun (s : String) => (s.toList.zipIdx.all fun (c, k) => bs[i + k]?.map lower == some c.toNat)
  if word "inf" then
    return (sign + infBits, if word "infinity" then i + 8 else i + 3, false)
  if word "nan" then
    if bs[i + 3]? == some 40 then throw "strtod of nan with a payload"
    return (sign + 0x7FF8000000000000, i + 3, false)
  let decimal : Nat × Nat × Bool :=
    let (ip, ni, j) := scanDigits 10 decDigit bs bs.size i 0 0
    let (m, nf, k) := if bs[j]? == some 46 then scanDigits 10 decDigit bs bs.size (j+1) ip 0 else (ip, 0, j)
    if ni + nf == 0 then (0, 0, false) else
    let (e, stop) := (scanExponent bs 101 k).getD (0, k)
    let (bits, range) := scaled m 10 (e - Int.ofNat nf)
    (sign + bits, stop, range)
  if bs[i]? == some 48 && bs[i + 1]?.map lower == some 120 then
    let (ip, ni, j) := scanDigits 16 hexDigit bs bs.size (i + 2) 0 0
    let (m, nf, k) := if bs[j]? == some 46 then scanDigits 16 hexDigit bs bs.size (j+1) ip 0 else (ip, 0, j)
    -- "0x" without hexadecimal digits converts just the "0".
    if ni + nf == 0 then return decimal
    let (e, stop) := (scanExponent bs 112 k).getD (0, k)
    let (bits, range) := scaled m 2 (e - 4 * Int.ofNat nf)
    return (sign + bits, stop, range)
  return decimal

end J2L.Strtod
