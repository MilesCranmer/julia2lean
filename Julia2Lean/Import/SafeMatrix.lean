import Julia2Lean.Import.SafeArith

/-! A Julia matrix has two bounds, while an access to its storage has one.
Relate the checks after expanding the readable functions, when both indices are visible. -/

namespace JuliaMatrix

variable {α : Type} (m : JuliaMatrix α)

def Fits : Prop := m.rows < 2 ^ 63 ∧ m.cols < 2 ^ 63 ∧ m.data.size < 2 ^ 63 - 1

def linearIndex (i j : Int64) : Int64 := i + (j - 1) * m.rows.toInt64

theorem area : m.rows.toInt64 * m.cols.toInt64 = m.data.size.toInt64 := by
  change Int64.ofNat _ * Int64.ofNat _ = Int64.ofNat _
  rw [← Int64.ofNat_mul, m.size_eq]

theorem unsignedArea : m.rows.toInt64.toUInt64 * m.cols.toInt64.toUInt64 = m.data.size.toInt64.toUInt64 := by
  rw [← Int64.toUInt64_mul, area]

theorem wordArea : m.rows.toUInt64 * m.cols.toUInt64 = m.data.size.toUInt64 := by
  change UInt64.ofNat _ * UInt64.ofNat _ = UInt64.ofNat _
  rw [← UInt64.ofNat_mul, m.size_eq]

theorem nonempty : m.rows = 0 ∨ m.cols = 0 ∨ m.rows ≤ m.data.size ∧ m.cols ≤ m.data.size := by
  rw [m.size_eq]
  by_cases hr : m.rows = 0
  · exact .inl hr
  by_cases hc : m.cols = 0
  · exact .inr (.inl hc)
  right; right
  constructor
  · simpa using Nat.mul_le_mul_left m.rows (show 1 ≤ m.cols by omega)
  · simpa using Nat.mul_le_mul_right m.cols (show 1 ≤ m.rows by omega)

theorem in_range (i j : Int64) (h : m.Fits) :
    ¬(1 ≤ i ∧ i.toInt ≤ m.rows) ∨ ¬(1 ≤ j ∧ j.toInt ≤ m.cols) ∨
    (1 ≤ m.linearIndex i j ∧ (m.linearIndex i j).toInt ≤ m.data.size) := by
  by_cases hi : 1 ≤ i ∧ i.toInt ≤ m.rows
  · by_cases hj : 1 ≤ j ∧ j.toInt ≤ m.cols
    · right; right
      simp only [Int64.le_iff_toInt_le, Int64.toInt_one] at hi hj ⊢
      let a := i.toInt.toNat
      let b := j.toInt.toNat - 1
      have ea : i = Int64.ofNat a := Int64.toInt_inj.mp (by rw [Int64.toInt_ofNat_of_lt (by have := h.1; omega)]; omega)
      have eb : j = Int64.ofNat (b + 1) := Int64.toInt_inj.mp (by rw [Int64.toInt_ofNat_of_lt (by have := h.2.1; omega)]; omega)
      have bound : a + b * m.rows ≤ m.data.size := by
        have le := Nat.mul_le_mul_right m.rows (show b + 1 ≤ m.cols by omega)
        rw [Nat.succ_mul, Nat.mul_comm m.cols] at le
        rw [m.size_eq]; omega
      have small := h.2.2
      have index : m.linearIndex i j = Int64.ofNat (a + b * m.rows) := by
        rw [linearIndex, ea, eb, Int64.ofNat_add, show Int64.ofNat 1 = 1 from rfl,
          Int64.add_sub_cancel, Int64.ofNat_add, Int64.ofNat_mul]
      rw [index, Int64.toInt_ofNat_of_lt (by omega)]; omega
    · exact .inr (.inl hj)
  · exact .inl hi

end JuliaMatrix

namespace J2L.Import.Safe

open Lean Meta

private theorem cancel (i : Int64) : 1 + (i - 1) = i := by rw [Int64.add_comm, Int64.sub_add_cancel]
private theorem stride (m : JuliaMatrix α) (i : Int64) : i + m.rows.toInt64 = m.linearIndex i 2 := by
  rw [JuliaMatrix.linearIndex, show (2 : Int64) - 1 = 1 from rfl, Int64.one_mul]
private theorem columns (m : JuliaMatrix α) (i j : Int64) : i + (j - 1) * m.rows.toInt64 = m.linearIndex i j := rfl
private theorem entry [Inhabited α] (m : JuliaMatrix α) (i j : Int64) : m.data.getAt (m.linearIndex i j) = m.getAt i j := rfl
private theorem first [Inhabited α] (m : JuliaMatrix α) : m.data.getAt 1 = m.getAt 1 1 := by
  rw [JuliaMatrix.getAt, show (1 : Int64) - 1 = 0 from rfl, Int64.zero_mul, Int64.add_zero]
private theorem mod_dim {n : Nat} (h : n < 2 ^ 63) : n % 18446744073709551616 = n := Nat.mod_eq_of_lt (by omega)

/-- Relate bounds from the public shape to the guards on the linear storage. -/
def matrixChecks (body : Expr) (hs : Array Expr) : MetaM (Expr × Expr × Array Expr) := do
  let mut known := #[]
  let mut matrices := #[]
  let mut thms : SimpTheorems := {}
  for h in hs do
    let (``JuliaMatrix.Fits, #[α, m]) := (← inferType h).getAppFnArgs | known := known.push h; continue
    matrices := matrices.push (α, m, h)
    let r ← mkAppM ``And.left #[← unfold h]
    let rest ← mkAppM ``And.right #[← unfold h]
    let c ← mkAppM ``And.left #[rest]
    known := known ++ #[r, c, ← mkAppM ``And.right #[rest], mkApp2 (mkConst ``JuliaMatrix.nonempty) α m]
    for dim in [r, c] do thms ← thms.add (.other `dimension) #[] (← mkAppM ``mod_dim #[dim])
  if matrices.isEmpty then return (body, ← mkEqRefl body, hs)
  for n in [``JuliaMatrix.area, ``JuliaMatrix.unsignedArea, ``JuliaMatrix.wordArea, ``cancel, ``stride, ``columns, ``entry, ``first] do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← simp body ctx
  for index in ← subterms result.expr (fun e => e.isAppOfArity ``JuliaMatrix.linearIndex 4 && !e.hasLooseBVars) do
    let #[α, m, i, j] := index.getAppArgs | continue
    let some (_, _, h) := matrices.find? (·.2.1 == m) | continue
    known := known.push (mkApp5 (mkConst ``JuliaMatrix.in_range) α m i j h)
  return (result.expr, ← result.getProof' body, known)
where
  unfold (h : Expr) : MetaM Expr := do return mkApp2 (mkConst ``id [0]) (← unfoldDefinition (← inferType h)) h

end J2L.Import.Safe
