import Julia2Lean.Import.StringOutput
import Julia2Lean.Import.Readable
import Julia2Lean.Import.PlaceIdentical
import Julia2Lean.Import.PlaceData

/-! # Reading returned strings

A Julia string can hold arbitrary bytes. A result whose bytes come from whole UTF-8
strings can also be read as a Lean `String`. Both results allow a string on the heap.
Arguments still start as literals. -/

namespace J2L

@[ext] structure JuliaString where
  bytes : Array UInt8
  deriving DecidableEq, Repr, Inhabited

namespace JuliaString

def ofString (s : String) : JuliaString := ⟨s.toUTF8.data⟩
instance : Coe String JuliaString := ⟨ofString⟩
instance : Append JuliaString := ⟨fun s t => ⟨s.bytes ++ t.bytes⟩⟩

@[simp] theorem bytes_coe (s : String) : (s : JuliaString).bytes = s.toUTF8.data := rfl
@[simp] theorem bytes_append (s t : JuliaString) : (s ++ t).bytes = s.bytes ++ t.bytes := rfl

theorem append_assoc (s t u : JuliaString) : s ++ t ++ u = s ++ (t ++ u) :=
  JuliaString.ext Array.append_assoc

@[simp] theorem append_left_inj {s t : JuliaString} (u : JuliaString) : s ++ u = t ++ u ↔ s = t := by
  rw [JuliaString.ext_iff, bytes_append, bytes_append, Array.append_left_inj, ← JuliaString.ext_iff]

@[simp] theorem append_right_inj (s : JuliaString) {t u : JuliaString} : s ++ t = s ++ u ↔ t = u := by
  rw [JuliaString.ext_iff, bytes_append, bytes_append, Array.append_right_inj, ← JuliaString.ext_iff]

@[simp] theorem coe_append (s t : String) : ((s ++ t : String) : JuliaString) = (s : JuliaString) ++ (t : JuliaString) := by
  change mk ((s ++ t).toUTF8.data) = mk (s.toUTF8.data ++ t.toUTF8.data)
  simp [String.toUTF8]

theorem coe_injective : Function.Injective (fun s : String => (s : JuliaString)) := by
  intro s t h
  exact String.toByteArray_inj.mp (ByteArray.ext (congrArg bytes h))

@[simp] theorem coe_inj {s t : String} : (s : JuliaString) = (t : JuliaString) ↔ s = t := coe_injective.eq_iff

instance : JuliaText JuliaString := ⟨fun s => quoteJuliaBytes ⟨s.bytes⟩⟩

@[simp] theorem text_coe (s : String) : JuliaText.text (s : JuliaString) = quoteJulia s := rfl

end JuliaString

@[instance_reducible] private def stringResult {α : Type} (w : World) (bytes : α → Array UInt8) : JuliaType w α where
  type := stringType w
  represents heap x v := stringBytes w heap { localOnly := true } v = some (bytes x).toList
  placed x before v after := after = before ∧ v = .str (bytes x).toList

private theorem stringResult_movable {α : Type} (w : World) (bytes : α → Array UInt8) :
    @Movable w α (stringResult w bytes) := by
  refine @Movable.mk w α (stringResult w bytes) ?_
  intro p h x v hp hn hv
  change stringBytes w (p.heap h) { localOnly := true } (v.move p.addr) = _
  rw [hp.stringBytes hn ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩]
  exact hv

instance {w : World} : JuliaType w JuliaString := stringResult w JuliaString.bytes
instance {w : World} : Movable w JuliaString := stringResult_movable w JuliaString.bytes

/-- For results only. The instance for `String` arguments requires a literal. -/
@[instance_reducible] def returnedString (w : World) : JuliaType w String := stringResult w (fun s => s.toUTF8.data)

instance {w : World} : @Movable w String (returnedString w) := stringResult_movable w (fun s : String => s.toUTF8.data)

namespace Import

open Lean Meta

private theorem appendText {xs ys : Array (BitVec 8)} {s t : String}
    (h : xs.map UInt8.ofBitVec = s.toUTF8.data) (g : ys.map UInt8.ofBitVec = t.toUTF8.data) :
    (xs ++ ys).map UInt8.ofBitVec = (s ++ t).toUTF8.data := by
  rw [Array.map_append, h, g]; simp [String.toUTF8]

private theorem extractFull {xs : Array (BitVec 8)} {i j : Nat} {bs : Array UInt8}
    (hi : i = 0) (hj : j = xs.size) (h : xs.map UInt8.ofBitVec = bs) :
    (xs.extract i j).map UInt8.ofBitVec = bs := by
  rw [hi, hj, Array.extract_size, h]

private theorem extractBytes {xs : Array (BitVec 8)} {bs : Array UInt8} {i j a b : Nat}
    (h : xs.map UInt8.ofBitVec = bs) (hi : i = a) (hj : j = b) :
    (xs.extract i j).map UInt8.ofBitVec = bs.extract a b := by
  subst hi
  exact map_extract_eq h hj

private theorem literalBytes (w : World) (heap : Heap) (bs : List UInt8) :
    stringBytes w heap {} (.str bs) = some bs.toArray.toList := by rw [List.toList_toArray]; rfl

private theorem literalText (s : SomeString) : s.bytes.toArray = s.text.toUTF8.data := by
  rw [s.same, Array.toArray_toList]

private theorem readText {w : World} {heap : Heap} {v : Val} {bs : Array UInt8} {s t : String}
    (h : stringBytes w heap {} v = some bs.toList) (hs : bs = s.toUTF8.data) (ht : s = t) :
    (returnedString w).represents heap t v := by
  rw [hs, ht] at h; exact h

private theorem readBytes {w : World} {heap : Heap} {v : Val} {bs xs : Array UInt8}
    (h : stringBytes w heap {} v = some bs.toList) (hx : bs = xs) :
    JuliaType.represents w heap (JuliaString.mk xs) v := by
  rw [hx] at h; exact h

private def sameLength? (facts : Facts) (a b : Expr) : MetaM (Option Expr) := do
  let goal := mkNatEq a b
  for h in ← conjuncts facts do
    if (← inferType h) == goal then return some h
  if ← isDefEq a b then return some (← castEq a b (← mkEqRefl b))
  arithmetic? facts goal (products := false)

private def asString? (bs : Expr) : MetaM (Option Expr) := do
  if let some s := unknown? ``SomeString bs then return some s
  if bs.isAppOf ``Array.toList && bs.appArg!.isAppOf ``ByteArray.data then
    let b := bs.appArg!.appArg!
    if b.isAppOf ``String.toUTF8 || b.isAppOf ``String.toByteArray then
      return some (mkApp3 (mkConst ``SomeString.mk) bs b.appArg! (← mkEqRefl bs))
  textOf? bs

/-- Read copies as text only when they cover entire strings. A strict prefix might end inside a code point. -/
private partial def filledValue? (facts : Facts) (xs : Expr) (asText : Bool) : MetaM (Option (Expr × Expr)) := do
  match xs.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, l, r]) =>
    let some (s, h) ← filledValue? facts l asText | return none
    let some (t, g) ← filledValue? facts r asText | return none
    let lemma := if asText then ``appendText else ``map_append_eq
    return some (← mkAppM ``HAppend.hAppend #[s, t], ← mkAppM lemma #[h, g])
  | (``Array.extract, #[_, ys, i, j]) =>
    let some (s, h) ← filledValue? facts ys asText | return none
    if let some hi ← sameLength? facts i (mkNatLit 0) then
      if let some hj ← sameLength? facts j (← mkAppM ``Array.size #[ys]) then
        return some (s, ← mkAppM ``extractFull #[hi, hj, h])
    if asText then return none
    let (a, ha) ← bytePosition facts i
    let (b, hb) ← bytePosition facts j
    return some (← mkAppM ``Array.extract #[s, a, b], ← mkAppM ``extractBytes #[h, ha, hb])
  | _ => pure ()
  unless asText do return some (← liftArray (.int (prim 8 false).get!) facts xs)
  match xs.getAppFnArgs with
  | (``Array.map, #[_, _, f, v]) =>
    unless f.isConstOf ``UInt8.toBitVec do return none
    let bs ← if v.isAppOf ``List.toArray || v.isAppOf ``Array.mk then pure v.appArg! else mkAppM ``Array.toList #[v]
    let some s ← asString? bs | return none
    return some (Ty.string.load s, mkApp (mkConst ``SomeString.data) s)
  | (``List.toArray, #[_, vs]) | (``Array.mk, #[_, vs]) =>
    if let (``List.map, #[_, _, f, bs]) := vs.getAppFnArgs then
      unless f.isConstOf ``UInt8.toBitVec do return none
      let some s ← asString? bs | return none
      return some (Ty.string.load s, mkApp (mkConst ``SomeString.listData) s)
    let some (_, items) := vs.listLit? | return none
    let bs ← mkListLit (mkConst ``UInt8) (items.map (mkApp (mkConst ``UInt8.ofBitVec) ·))
    let some s ← textOf? bs | return none
    let text := Ty.string.load s
    let data := mkApp (mkConst ``ByteArray.data) (mkApp (mkConst ``String.toUTF8) text)
    return some (text, ← castEq (← mkAppM ``Array.map #[mkConst ``UInt8.ofBitVec, xs]) data (← mkEqRefl data))
  | _ => return none

private def stringFill? (heap v : Expr) : MetaM (Option (MemoryAt × Expr × Expr)) := do
  let (``Val.obj, #[a]) := v.getAppFnArgs | return none
  let some m := memoryAt? heap a | return none
  let (``Coding.fill, #[_, coding, c, off, xs]) := m.cells.getAppFnArgs | return none
  unless (off.nat? <|> off.rawNatLit?) == some 0 &&
      (← isDefEq coding (mkApp2 (mkConst ``bitsCoding) (mkNatLit 8) (mkNatLit 1))) do return none
  return some (m, c, xs)

def heapStringIsText (heap v : Expr) (facts : Facts := []) : MetaM Bool := do
  if let (``Val.str, #[bs]) := v.getAppFnArgs then return (← asString? bs).isSome
  let some (_, _, xs) ← stringFill? heap v | return false
  return (← filledValue? facts xs true).isSome

/-- A readable result and a proof that the returned Julia string has exactly its bytes. -/
def readHeapString (world heap : Expr) (facts : Facts) (v : Expr) (asText : Bool) : MetaM (Expr × Expr) := do
  let (h, value) ← match v.getAppFnArgs with
    | (``Val.str, #[bs]) => do
      if isChosenText bs then
        textUse.set .read
        throwError "it returns computed text, which is only supported for the message of an error"
      let h := mkApp3 (mkConst ``literalBytes) world heap bs
      if !asText && (unknown? ``SomeString bs).isNone then
        let data ← mkAppM ``List.toArray #[bs]
        return (mkApp (mkConst ``JuliaString.mk) data, ← mkAppM ``readBytes #[h, ← mkEqRefl data])
      let text ← asString? bs
      pure (h, text.map fun s => (Ty.string.load s, mkApp (mkConst ``literalText) s))
    | _ => do
      let some (m, c, xs) ← stringFill? heap v | throwError "it returns a string whose bytes are not known"
      unless ← isDefEq (m.o.getArg! 0) (mkApp (mkConst ``stringType) world) do
        throwError "it returns something else than a string"
      let some hlen ← sameLength? facts m.length (← mkAppM ``Array.size #[xs])
        | throwError "it returns a string whose bytes may not all be written"
      let h ← applyTo ``stringBytes_fill [(`w, world), (`heap, heap), (`a, m.a), (`o, m.o), (`md, m.md),
        (`c, c), (`xs, xs), (`hlen, hlen)]
      let value ← filledValue? facts xs asText
      if !asText then
        let some (bs, hb) := value | throwError "it returns a string whose bytes are not known"
        return (mkApp (mkConst ``JuliaString.mk) bs, ← mkAppM ``readBytes #[h, hb])
      pure (h, value)
  let some (s, hs) := value | throwError "it returns a string that is not known to be valid UTF-8"
  let (t, ht) ← liftParts facts s
  let proof ← mkAppM ``readText #[h, hs, ht]
  if asText then return (t, proof)
  let data := mkApp (mkConst ``ByteArray.data) (mkApp (mkConst ``String.toUTF8) t)
  return (mkApp (mkConst ``JuliaString.mk) data, proof)

end Import
end J2L
