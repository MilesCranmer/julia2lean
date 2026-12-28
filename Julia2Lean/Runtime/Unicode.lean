import Julia2Lean.Runtime.UnicodeData

/-!
# utf8proc

The utf8proc functions Base calls for Unicode properties (utf8proc.c, version 2.11.3).
Each reads the property of a codepoint (`utf8proc_get_property`); the property tables
are utf8proc's own data (`UnicodeData.lean`). Arguments are `utf8proc_int32_t`: the
32-bit patterns `0x110000` and above, negative ones included, get the property of
`utf8proc_properties[0]`.
-/

namespace J2L.Unicode

/-- The index of the last entry whose key is at most `c` in a table sorted by key
(0 when there is none). -/
def lastAtMost (table : Array (Nat × Nat)) (c : Nat) : Nat :=
  let rec search : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo
    | fuel+1, lo, hi =>
      if hi ≤ lo + 1 then lo
      else
        let mid := (lo + hi) / 2
        if (table.getD mid (0, 0)).1 ≤ c then search fuel mid hi else search fuel lo mid
  search 64 0 table.size

/-- The value of the run containing `c` in a `(first codepoint, value)` run table that
starts at codepoint 0. -/
def runValue (runs : Array (Nat × Nat)) (c : Nat) : Nat :=
  (runs.getD (lastAtMost runs c) (0, 0)).2

/-- The image of `c` in a sorted `(codepoint, result)` table, if listed. -/
def mapped (pairs : Array (Nat × Nat)) (c : Nat) : Option Nat :=
  match pairs[lastAtMost pairs c]? with
  | some (k, v) => if k == c then some v else none
  | none => none

def inRange (c : Nat) : Bool := c < 0x110000

def category (c : Nat) : Nat :=
  if inRange c then runValue UnicodeData.category c else UnicodeData.outside.1

def charwidth (c : Nat) : Nat :=
  if inRange c then runValue UnicodeData.charwidth c else UnicodeData.outside.2.1

def boundclass (c : Nat) : Nat :=
  if inRange c then runValue UnicodeData.boundclass c else UnicodeData.outside.2.2.1

def indicConjunctBreak (c : Nat) : Nat :=
  if inRange c then runValue UnicodeData.indicConjunctBreak c else UnicodeData.outside.2.2.2

/-- `utf8proc_toupper`, `utf8proc_tolower` and `utf8proc_totitle`: the mapped
codepoint, or the argument itself. -/
def caseMap (table : Array (Nat × Nat)) (c : Nat) : Nat :=
  if inRange c then (mapped table c).getD c else c

/-- utf8proc.c:grapheme_break_simple, on boundclasses (`utf8proc_boundclass_t`). -/
def graphemeBreakSimple (lbc tbc : Nat) : Bool :=
  if lbc == 0 then true                                                -- GB1
  else if lbc == 2 && tbc == 3 then false                              -- GB3
  else if 2 ≤ lbc && lbc ≤ 4 then true                                 -- GB4
  else if 2 ≤ tbc && tbc ≤ 4 then true                                 -- GB5
  else if lbc == 6 && (tbc == 6 || tbc == 7 || tbc == 9 || tbc == 10) then false  -- GB6
  else if (lbc == 9 || lbc == 7) && (tbc == 7 || tbc == 8) then false  -- GB7
  else if (lbc == 10 || lbc == 8) && tbc == 8 then false               -- GB8
  else if tbc == 5 || tbc == 14 || tbc == 12 || lbc == 13 then false  -- GB9, GB9a, GB9b
  else if lbc == 20 && tbc == 19 then false                            -- GB11
  else if lbc == 11 && tbc == 11 then false                            -- GB12, GB13
  else true                                                            -- GB999

/-- utf8proc.c:grapheme_break_extended with a state: whether a break is permitted
between `c1` and `c2`, and the new state (boundclass in the low byte, indic conjunct
break state above it; 0 means the state is not yet initialized). -/
def graphemeBreakStateful (c1 c2 state : Nat) : Bool × Nat :=
  let (lbc, tbc) := (boundclass c1, boundclass c2)
  let (licb, ticb) := (indicConjunctBreak c1, indicConjunctBreak c2)
  let (stateBc, stateIcb) :=
    if state == 0 then (lbc, if licb == 2 then licb else 0)
    else (state % 256, state / 256)
  let permitted := graphemeBreakSimple stateBc tbc && !(stateIcb == 1 && ticb == 2)  -- GB9c
  let stateIcb :=
    if ticb == 2 || stateIcb == 2 || stateIcb == 3 then ticb
    else if stateIcb == 1 then (if ticb == 3 then 1 else ticb)
    else stateIcb
  let stateBc :=
    if stateBc == tbc && tbc == 11 then 1
    else if stateBc == 19 then (if tbc == 5 then 19 else if tbc == 14 then 20 else tbc)
    else tbc
  (permitted, stateBc + stateIcb * 256)

/-! `utf8proc_category_t` (utf8proc.h): the categories the identifier predicates test,
named by their Unicode abbreviations (`UTF8PROC_CATEGORY_LU` is `Lu`). -/
namespace Category
def Lu : Nat := 1
def Ll : Nat := 2
def Lt : Nat := 3
def Lm : Nat := 4
def Lo : Nat := 5
def Mn : Nat := 6
def Mc : Nat := 7
def Me : Nat := 8
def Nd : Nat := 9
def Nl : Nat := 10
def No : Nat := 11
def Pc : Nat := 12
def Sc : Nat := 20
def Sk : Nat := 21
def So : Nat := 22
end Category

open Category in
/-- src/flisp/julia_extensions.c:is_wc_cat_id_start: whether `wc`, of category `cat`,
can start an identifier. -/
def idStartCategory (wc cat : Nat) : Bool :=
  (cat == Lu || cat == Ll ||
   cat == Lt || cat == Lm ||
   cat == Lo || cat == Nl ||
   cat == Sc ||  -- allow currency symbols
   -- other symbols, but not arrows or replacement characters
   (cat == So && !(wc ≥ 0x2190 && wc ≤ 0x21FF) &&
    wc != 0xfffc && wc != 0xfffd &&
    wc != 0x233f &&  -- notslash
    wc != 0x00a6) || -- broken bar

   -- math symbol (category Sm) allowlist
   (wc ≥ 0x2140 && wc ≤ 0x2a1c &&
    ((wc ≥ 0x2140 && wc ≤ 0x2144) || -- ⅀, ⅁, ⅂, ⅃, ⅄
     wc == 0x223f || wc == 0x22be || wc == 0x22bf || -- ∿, ⊾, ⊿
     wc == 0x22a4 || wc == 0x22a5 ||   -- ⊤ ⊥

     (wc ≥ 0x2200 && wc ≤ 0x2233 &&
      (wc == 0x2202 || wc == 0x2205 || wc == 0x2206 || -- ∂, ∅, ∆
       wc == 0x2207 || wc == 0x220e || wc == 0x220f || -- ∇, ∎, ∏
       wc == 0x2200 || wc == 0x2203 || wc == 0x2204 || -- ∀, ∃, ∄
       wc == 0x2210 || wc == 0x2211 || -- ∐, ∑
       wc == 0x221e || wc == 0x221f || -- ∞, ∟
       wc ≥ 0x222b)) || -- ∫, ∬, ∭, ∮, ∯, ∰, ∱, ∲, ∳

     (wc ≥ 0x22c0 && wc ≤ 0x22c3) ||  -- N-ary big ops: ⋀, ⋁, ⋂, ⋃
     (wc ≥ 0x25F8 && wc ≤ 0x25ff) ||  -- ◸, ◹, ◺, ◻, ◼, ◽, ◾, ◿

     (wc ≥ 0x266f &&
      (wc == 0x266f || wc == 0x27d8 || wc == 0x27d9 || -- ♯, ⟘, ⟙
       (wc ≥ 0x27c0 && wc ≤ 0x27c1) ||  -- ⟀, ⟁
       (wc ≥ 0x29b0 && wc ≤ 0x29b4) ||  -- ⦰, ⦱, ⦲, ⦳, ⦴
       (wc ≥ 0x2a00 && wc ≤ 0x2a06) ||  -- ⨀, ⨁, ⨂, ⨃, ⨄, ⨅, ⨆
       (wc ≥ 0x2a09 && wc ≤ 0x2a16) ||  -- ⨉ through ⨖
       wc == 0x2a1b || wc == 0x2a1c)))) || -- ⨛, ⨜

   (wc ≥ 0x1d6c1 && -- variants of \nabla and \partial
    (wc == 0x1d6c1 || wc == 0x1d6db ||
     wc == 0x1d6fb || wc == 0x1d715 ||
     wc == 0x1d735 || wc == 0x1d74f ||
     wc == 0x1d76f || wc == 0x1d789 ||
     wc == 0x1d7a9 || wc == 0x1d7c3)) ||

   -- super- and subscript +-=()
   (wc ≥ 0x207a && wc ≤ 0x207e) ||
   (wc ≥ 0x208a && wc ≤ 0x208e) ||

   -- angle symbols
   (wc ≥ 0x2220 && wc ≤ 0x2222) || -- ∠, ∡, ∢
   (wc ≥ 0x299b && wc ≤ 0x29af) || -- ⦛ through ⦯

   -- Other_ID_Start
   wc == 0x2118 || wc == 0x212E || -- ℘, ℮
   (wc ≥ 0x309B && wc ≤ 0x309C) || -- katakana-hiragana sound marks

   -- bold-digits and double-struck digits
   (wc ≥ 0x1D7CE && wc ≤ 0x1D7E1)) -- 𝟎 through 𝟗 (inclusive), 𝟘 through 𝟡 (inclusive)

/-- src/flisp/julia_extensions.c:jl_id_start_char: whether the `uint32_t` codepoint
`wc` can start an identifier. -/
def idStartChar (wc : Nat) : Bool :=
  if (wc ≥ 'A'.toNat && wc ≤ 'Z'.toNat) || (wc ≥ 'a'.toNat && wc ≤ 'z'.toNat) || wc == '_'.toNat then true
  else if wc < 0xA1 || wc > 0x10ffff then false
  -- "Rightwards Arrow with Lower Hook"
  else if wc == 0x1f8b2 then true
  else idStartCategory wc (category wc)

open Category in
/-- src/flisp/julia_extensions.c:jl_id_char: whether the `uint32_t` codepoint `wc` can
appear in an identifier after its first character. -/
def idChar (wc : Nat) : Bool :=
  if (wc ≥ 'A'.toNat && wc ≤ 'Z'.toNat) || (wc ≥ 'a'.toNat && wc ≤ 'z'.toNat) || wc == '_'.toNat ||
     (wc ≥ '0'.toNat && wc ≤ '9'.toNat) || wc == '!'.toNat then true
  else if wc < 0xA1 || wc > 0x10ffff then false
  else
    let cat := category wc
    if idStartCategory wc cat then true
    else
      cat == Mn || cat == Mc ||
      cat == Nd || cat == Pc ||
      cat == Sk || cat == Me ||
      cat == No ||
      -- primes (single, double, triple, their reverses, and quadruple)
      (wc ≥ 0x2032 && wc ≤ 0x2037) || (wc == 0x2057) ||
      -- "Rightwards Arrow with Lower Hook"
      wc == 0x1f8b2

end J2L.Unicode
