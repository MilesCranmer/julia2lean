import Functions
import Spec

/-! # Laws about expression trees in DynamicExpressions -/

theorem Tree.height_le_count (t : Tree) : t.height ≤ t.count := by
  induction t <;> simp only [height, count] <;> omega

theorem Tree.constantCount_le_count (t : Tree) : t.constantCount ≤ t.count := by
  induction t <;> simp only [constantCount, count] <;> omega

private theorem add_small {a b : Int64} {m n : Nat} (ha : a.toInt = m) (hb : b.toInt = n)
    (h : m + n < 2 ^ 63) : (a + b).toInt = (m + n : Nat) := by
  rw [Int64.toInt_add, ha, hb, Int.bmod_def]; omega

theorem nodes_eq (t : Tree) (h : t.count < 2 ^ 63) : (nodes t).toInt = t.count := by
  induction t with
  | constant | «variable» => rfl
  | unary op l ih =>
    simp only [Tree.count] at h ⊢
    rw [nodes.eq]
    exact add_small (a := 1) (m := 1) rfl (ih (by omega)) h
  | binary op l r ihl ihr =>
    simp only [Tree.count] at h ⊢
    rw [nodes.eq]
    exact add_small (add_small (a := 1) (m := 1) rfl (ihl (by omega)) (by omega)) (ihr (by omega)) h

theorem depth_eq (t : Tree) (h : t.count < 2 ^ 63) : (depth t).toInt = t.height := by
  induction t with
  | constant | «variable» => rfl
  | unary op l ih =>
    have hl := l.height_le_count
    simp only [Tree.count, Tree.height] at h ⊢
    rw [depth.eq]
    exact add_small (a := 1) (m := 1) rfl (ih (by omega)) (by omega)
  | binary op l r ihl ihr =>
    have hl := l.height_le_count
    have hr := r.height_le_count
    simp only [Tree.count, Tree.height] at h ⊢
    have el := ihl (by omega)
    have er := ihr (by omega)
    rw [depth.eq]
    refine add_small (a := 1) (m := 1) rfl ?_ (by omega)
    split <;> rename_i hlt <;> rw [Int64.lt_iff_toInt_lt] at hlt <;> omega

theorem constants_eq (t : Tree) (h : t.count < 2 ^ 63) : (constants t).toInt = t.constantCount := by
  induction t with
  | constant | «variable» => rfl
  | unary op l ih =>
    have hl := l.constantCount_le_count
    simp only [Tree.count, Tree.constantCount] at h ⊢
    rw [constants.eq]
    exact ih (by omega)
  | binary op l r ihl ihr =>
    have hl := l.constantCount_le_count
    have hr := r.constantCount_le_count
    simp only [Tree.count, Tree.constantCount] at h ⊢
    rw [constants.eq]
    exact add_small (ihl (by omega)) (ihr (by omega)) (by omega)

theorem hasconst_eq (t : Tree) : hasconst t = true ↔ t.constantCount ≠ 0 := by
  induction t with
  | constant | «variable» => simp [Tree.constantCount, hasconst.eq]
  | unary op l ih => rw [hasconst.eq]; simpa only [Tree.constantCount] using ih
  | binary op l r ihl ihr =>
    rw [hasconst.eq]
    simp only [Tree.constantCount]
    split
    · rename_i hl; have := ihl.mp hl; simp only [hl, true_iff]; omega
    · rename_i hl; have : l.constantCount = 0 := Classical.not_not.mp fun hn => hl (ihl.mpr hn)
      rw [ihr]; omega

theorem depth_le_nodes (t : Tree) (h : t.count < 2 ^ 63) : depth t ≤ nodes t := by
  cases t with
  | constant | «variable» => exact Int64.le_refl 1
  | unary | binary =>
    rw [Int64.le_iff_toInt_le, depth_eq _ h, nodes_eq _ h]
    exact Int.ofNat_le.mpr (Tree.height_le_count _)

theorem constants_le_nodes (t : Tree) (h : t.count < 2 ^ 63) : constants t ≤ nodes t := by
  rw [Int64.le_iff_toInt_le, constants_eq t h, nodes_eq t h]
  exact Int.ofNat_le.mpr t.constantCount_le_count

theorem hasconst_iff (t : Tree) (h : t.count < 2 ^ 63) : hasconst t = true ↔ constants t ≠ 0 := by
  rw [hasconst_eq, ne_eq, ne_eq, ← Int64.toInt_inj, constants_eq t h]
  exact not_congr (Int.natCast_inj (n := 0)).symm

theorem hasops_iff (t : Tree) (h : t.count < 2 ^ 63) : hasops t = false ↔ nodes t = 1 := by
  rw [← Int64.toInt_inj, nodes_eq t h]
  cases t with
  | constant | «variable» => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | unary op l =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    have : 1 + l.count = 1 := Int.ofNat.inj h
    cases l <;> simp only [Tree.count] at this <;> omega
  | binary op l r =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    have : 1 + l.count + r.count = 1 := Int.ofNat.inj h
    cases l <;> simp only [Tree.count] at this <;> omega

theorem not_same_self : ¬ ∀ t : Tree, same t t = true := by refute

theorem same_zeros : same (.constant 0.0) (.constant (-0.0)) = true := by decide

theorem same_variables (i j : UInt16) : same (.variable i) (.variable j) = (i == j) := by
  rw [same.eq]
  by_cases h : i = j <;> simp [h]
