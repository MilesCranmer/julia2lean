import Julia2Lean.Import.VectorMemory
import Julia2Lean.Import.Step
import Julia2Lean.Import.FloatOps

/-! # The memory operations of a vector as calls of builtins -/

namespace J2L.Import

section
variable {w : World} {heap : Heap} {cfg : Config} {bindings : List (Nat × Nat)}

theorem builtin_refNew {args : List Val} {r : Result Val} (h₀ : containAddresses args = false)
    (h : memoryRefNew w heap cfg args = r) :
    builtin w heap cfg .memoryrefnew args none bindings = r.bind fun v => .ok (.value v heap) := by
  subst h
  have : builtin w heap cfg .memoryrefnew args none bindings = if containAddresses args = true then
      (intrinsic w heap cfg .memoryrefnew args none).bind fun v => .ok (.value v heap)
    else (memoryRefNew w heap cfg args).bind fun v => .ok (.value v heap) := by
    unfold builtin; cases containAddresses args <;> rfl
  rw [this, h₀]; rfl

theorem builtin_refOffset {ref : Val} {r : Result Val} (h₀ : containAddresses [ref] = false)
    (h : memoryRefOffset w heap ref = r) :
    builtin w heap cfg .memoryrefoffset [ref] none bindings = r.bind fun v => .ok (.value v heap) := by
  subst h
  have : builtin w heap cfg .memoryrefoffset [ref] none bindings = if containAddresses [ref] = true then
      (intrinsic w heap cfg .memoryrefoffset [ref] none).bind fun v => .ok (.value v heap)
    else (memoryRefOffset w heap ref).bind fun v => .ok (.value v heap) := by
    unfold builtin; cases containAddresses [ref] <;> rfl
  rw [this, h₀]; rfl

theorem builtin_refGet {ref order bc : Val} {r : Result Val} (h₀ : containAddresses [ref, order, bc] = false)
    (h : memoryRefGet w heap cfg ref order bc = r) :
    builtin w heap cfg .memoryrefget [ref, order, bc] none bindings = r.bind fun v => .ok (.value v heap) := by
  subst h
  have : builtin w heap cfg .memoryrefget [ref, order, bc] none bindings = if containAddresses [ref, order, bc] = true then
      (intrinsic w heap cfg .memoryrefget [ref, order, bc] none).bind fun v => .ok (.value v heap)
    else (memoryRefGet w heap cfg ref order bc).bind fun v => .ok (.value v heap) := by
    unfold builtin; cases containAddresses [ref, order, bc] <;> rfl
  rw [this, h₀]; rfl

theorem builtin_refSet {ref x order bc : Val} {r : Result (Val × Heap)} (h₀ : containAddresses [ref, x, order, bc] = false)
    (h : memoryRefSet w heap cfg ref x order bc = r) :
    builtin w heap cfg .«memoryrefset!» [ref, x, order, bc] none bindings = r.bind fun p => .ok (.value p.1 p.2) := by
  subst h
  have : builtin w heap cfg .«memoryrefset!» [ref, x, order, bc] none bindings = if containAddresses [ref, x, order, bc] = true then
      (intrinsic w heap cfg .«memoryrefset!» [ref, x, order, bc] none).bind fun v => .ok (.value v heap)
    else (memoryRefSet w heap cfg ref x order bc).bind fun p => .ok (.value p.1 p.2) := by
    unfold builtin; cases containAddresses [ref, x, order, bc] <;> rfl
  rw [this, h₀]; rfl

theorem builtin_memoryNew {t n : Val} {r : Result (Val × Heap)} (h : memoryNew w heap cfg t n = r) :
    builtin w heap cfg .memorynew [t, n] none bindings = r.bind fun p => .ok (.value p.1 p.2) := by
  subst h; rfl
end

theorem read64_elem (xs : Array (BitVec 64)) (i : Nat) : read64 (elem xs i) = elem (xs.map read64) i :=
  (elem_map (f := read64) rfl i).symm
theorem read32_elem (xs : Array (BitVec 32)) (i : Nat) : read32 (elem xs i) = elem (xs.map read32) i :=
  (elem_map (f := read32) rfl i).symm

end J2L.Import
