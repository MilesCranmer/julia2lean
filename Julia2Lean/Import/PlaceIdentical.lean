import Julia2Lean.Import.PlaceMemory

/-! Julia compares strings by their bytes, mutable objects by identity and
immutable values by comparing their fields recursively. -/

namespace J2L

@[simp] theorem Result.move_isSubtype (f : Nat → Nat) (w : World) (a b : JType) :
    (isSubtype w a b).move f id = isSubtype w a b := by
  unfold isSubtype
  split
  · rfl
  split <;> try rfl
  unfold relationGap
  split <;> rfl

@[simp] theorem Result.move_sameType (f : Nat → Nat) (w : World) (a b : JType) (values : Bool) :
    (sameType w a b values).move f id = sameType w a b values := by
  unfold sameType
  repeat' first | rfl | split | rw [Result.move_bind, Result.move_isSubtype]; congr 1; funext

namespace Placement.Good

variable {w : World} {heap : Heap} {p : Placement} {cfg : Config}

mutual
  theorem egal (hp : p.Good w) (a b : Val) : J2L.egal (a.move p.addr) (b.move p.addr) = J2L.egal a b := by
    cases a <;> cases b <;> try rfl
    case obj.obj => exact Bool.eq_iff_iff.mpr (by simp [Val.move, J2L.egal, hp.injective.eq_iff])
    all_goals try cases ‹TVar› <;> rfl
    all_goals simp only [Val.move, Val.moveList_eq_map, J2L.egal, hp.allocation_beq, valsEgal hp]
  termination_by structural a

  theorem valsEgal (hp : p.Good w) (xs ys : List Val) :
      J2L.valsEgal (xs.map (Val.move p.addr)) (ys.map (Val.move p.addr)) = J2L.valsEgal xs ys := by
    cases xs <;> cases ys <;> try rfl
    simp only [List.map_cons, J2L.valsEgal, egal hp, valsEgal hp]
  termination_by structural xs
end

theorem canonicalObject (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain) (a : Nat) :
    J2L.canonicalObject w (p.heap heap) cfg (p.addr a) =
      (J2L.canonicalObject w heap cfg a).map (Val.move p.addr) := by
  simp only [J2L.canonicalObject, hp.memoryObject hn]
  cases J2L.memoryObject heap a with
  | none => rfl
  | some x =>
    obtain ⟨o, md⟩ := x
    simp only [Option.map_some, memoryRegion, Region.known, MemoryData.move, HeapObject.move, Cells.move,
      Config.unwrittenByte, hc.uninitializedByte]
    split <;> first | rfl | split <;> rfl

theorem stringBytes (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain) (v : Val) :
    J2L.stringBytes w (p.heap heap) cfg (v.move p.addr) = J2L.stringBytes w heap cfg v := by
  cases v with
  | obj a =>
    simp only [Val.move, J2L.stringBytes, hp.canonicalObject hn hc]
    cases J2L.canonicalObject w heap cfg a with
    | none => rfl
    | some x => cases x <;> rfl
  | _ => rfl

mutual
  theorem canonicalVal (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain) (v : Val) :
      J2L.canonicalVal w (p.heap heap) cfg (v.move p.addr) =
        (J2L.canonicalVal w heap cfg v).map (Val.move p.addr) := by
    cases v with
    | obj a => exact hp.canonicalObject hn hc a
    | struct_ _ vs | svec vs =>
      simp only [Val.move, Val.moveList_eq_map, J2L.canonicalVal, canonicalVals hp hn hc]
      cases J2L.canonicalVals w heap cfg vs <;> simp only [Option.map_none, Option.map_some, Val.move, Val.moveList_eq_map]
    | _ => rfl
  termination_by structural v

  theorem canonicalVals (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain) (vs : List Val) :
      J2L.canonicalVals w (p.heap heap) cfg (vs.map (Val.move p.addr)) =
        (J2L.canonicalVals w heap cfg vs).map (List.map (Val.move p.addr)) := by
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.map, J2L.canonicalVals, canonicalVal hp hn hc, canonicalVals hp hn hc]
      cases J2L.canonicalVal w heap cfg v <;> cases J2L.canonicalVals w heap cfg vs <;> rfl
  termination_by structural vs
end

set_option maxHeartbeats 1500000 in
mutual
  theorem identical (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain) (a b : Val) :
      J2L.identical w (p.heap heap) cfg (a.move p.addr) (b.move p.addr) =
        (J2L.identical w heap cfg a b).move p.addr id := by
    have fallback : canonicalEgal w (p.heap heap) cfg (a.move p.addr) (b.move p.addr) =
        (canonicalEgal w heap cfg a b).move p.addr id := by
      unfold canonicalEgal
      rw [hp.canonicalVal hn hc, hp.canonicalVal hn hc]
      cases J2L.canonicalVal w heap cfg a <;> cases J2L.canonicalVal w heap cfg b <;> try rfl
      simp only [Option.map_some, hp.egal]
      rfl
    cases a <;> cases b <;> first | exact fallback | rfl | skip
    case obj.obj i j =>
      have eq : (p.addr i == p.addr j) = (i == j) := Bool.eq_iff_iff.mpr (by simp [hp.injective.eq_iff])
      simp only [Val.move, J2L.identical, eq, hp.sameEmptyMemory hn]
      split
      · rfl
      split
      · rfl
      · exact fallback
    case type_.type_ => exact (Result.move_sameType ..).symm
    case struct_.struct_ =>
      simp only [Val.move, Val.moveList_eq_map, J2L.identical, Result.move_bind, Result.move_sameType]
      congr 1
      funext c
      split
      · exact identicalFields hp hn hc _ _
      · rfl
    case svec.svec =>
      simp only [Val.move, Val.moveList_eq_map, J2L.identical]
      exact identicalFields hp hn hc _ _
    case pointer.pointer t x i u y j =>
      simp only [Val.move, J2L.identical]
      split
      · exact hp.addressEqual hn hc (.addr x i) (.addr y j)
      · rfl
    case pointer.bits t x i u n y | bits.pointer u n y t x i =>
      by_cases h : n = 64
      · subst n
        simp only [Val.move, J2L.identical]
        split
        · exact hp.addressEqual hn hc (.addr x i) (.raw y.toNat)
        · rfl
      · rw [J2L.identical.eq_9, J2L.identical.eq_9]
        · exact fallback
        all_goals simp [Val.move, h]
    case bits.bits =>
      simp only [Val.move]
      rw [J2L.identical.eq_4, J2L.identical.eq_4]
      split <;> rfl
    all_goals
      rw [J2L.identical.eq_9, J2L.identical.eq_9]
      · exact fallback
      all_goals simp [Val.move]
  termination_by structural a

  theorem identicalFields (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain) (xs ys : List Val) :
      J2L.identicalFields w (p.heap heap) cfg (xs.map (Val.move p.addr)) (ys.map (Val.move p.addr)) =
        (J2L.identicalFields w heap cfg xs ys).move p.addr id := by
    cases xs <;> cases ys <;> try rfl
    simp only [List.map_cons, J2L.identicalFields, identical hp hn hc]
    apply Result.bind_move
    intro c
    cases c
    · rfl
    · exact identicalFields hp hn hc _ _
  termination_by structural xs
end

end Placement.Good
end J2L
