import Functions

/-! # Laws about expression trees in DynamicExpressions, without a `julia_view` -/

abbrev Node := «Node{Float64, 2}»

namespace «Node{Float64, 2}»

def count : Node → Nat
  | .degree0 .. => 1
  | .degree1 (children1 := l) .. => 1 + l.count
  | .degree2 (children1 := l) (children2 := r) .. => 1 + l.count + r.count

def height : Node → Nat
  | .degree0 .. => 1
  | .degree1 (children1 := l) .. => 1 + l.height
  | .degree2 (children1 := l) (children2 := r) .. => 1 + max l.height r.height

theorem height_le_count (t : Node) : t.height ≤ t.count := by
  induction t <;> simp only [height, count] <;> omega

end «Node{Float64, 2}»

private theorem add_small {a b : Int64} {m n : Nat} (ha : a.toInt = m) (hb : b.toInt = n)
    (h : m + n < 2 ^ 63) : (a + b).toInt = (m + n : Nat) := by
  rw [Int64.toInt_add, ha, hb, Int.bmod_def]; omega

theorem nodes_eq (t : Node) (h : t.count < 2 ^ 63) : (nodes t).toInt = t.count := by
  induction t with
  | degree0 => rfl
  | degree1 _ _ _ _ l ih =>
    simp only [«Node{Float64, 2}».count] at h ⊢
    rw [nodes.eq]
    exact add_small (a := 1) (m := 1) rfl (ih (by omega)) h
  | degree2 _ _ _ _ l r ihl ihr =>
    simp only [«Node{Float64, 2}».count] at h ⊢
    rw [nodes.eq]
    exact add_small (add_small (a := 1) (m := 1) rfl (ihl (by omega)) (by omega)) (ihr (by omega)) h

theorem depth_eq (t : Node) (h : t.count < 2 ^ 63) : (depth t).toInt = t.height := by
  induction t with
  | degree0 => rfl
  | degree1 _ _ _ _ l ih =>
    have hl := l.height_le_count
    simp only [«Node{Float64, 2}».count, «Node{Float64, 2}».height] at h ⊢
    rw [depth.eq]
    exact add_small (a := 1) (m := 1) rfl (ih (by omega)) (by omega)
  | degree2 _ _ _ _ l r ihl ihr =>
    have hl := l.height_le_count
    have hr := r.height_le_count
    simp only [«Node{Float64, 2}».count, «Node{Float64, 2}».height] at h ⊢
    have el := ihl (by omega)
    have er := ihr (by omega)
    rw [depth.eq]
    refine add_small (a := 1) (m := 1) rfl ?_ (by omega)
    split <;> rename_i hlt <;> rw [Int64.lt_iff_toInt_lt] at hlt <;> omega

theorem depth_le_nodes (t : Node) (h : t.count < 2 ^ 63) : depth t ≤ nodes t := by
  rw [Int64.le_iff_toInt_le, depth_eq t h, nodes_eq t h]
  exact Int.ofNat_le.mpr t.height_le_count
