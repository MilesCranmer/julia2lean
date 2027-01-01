import Julia2Lean.Import.FloatBits

namespace J2L.Import

/-- Keep the interpreter's NaN bits until a result is observed as a Lean float. -/
def fpBits (cfg : Config) (op : Builtin) (n : Nat) (args : List Nat) (out : Nat) : BitVec n :=
  BitVec.ofNat n (chosenNaN cfg op n
    (if let some q := propagatedNaN cfg n args then quietNaN n q
     else if isNaNBits n out then defaultNaN cfg n else out))

theorem fp_result (heap : Heap) (t : JType) (cfg : Config) (op : Builtin)
    (n : Nat) (args : List Nat) (out : Nat) :
    (if let some q := propagatedNaN cfg n args then
       Result.ok (floatBitsVal t n (chosenNaN cfg op n (quietNaN n q)))
     else Result.ok (floatBitsVal t n (chosenNaN cfg op n
       (if isNaNBits n out then defaultNaN cfg n else out)))).bind
      (fun v => pure (BuiltinAction.value v heap)) =
      .ok (.value (.bits t n (fpBits cfg op n args out)) heap) := by
  unfold fpBits
  cases propagatedNaN cfg n args <;> rfl

theorem fp_compare (w : World) (heap : Heap) (nan : Option Nat) (unordered result : Bool)
    (h : nan.isSome = true → result = unordered) :
    (if nan.isSome then Result.ok (boolVal w unordered) else Result.ok (boolVal w result)).bind
      (fun v => pure (BuiltinAction.value v heap)) = .ok (.value (boolVal w result) heap) := by
  split
  · rename_i hn; rw [h hn]; rfl
  · rfl

theorem propagated_some {cfg : Config} {n : Nat} {xs : List Nat} {q : Nat}
    (h : propagatedNaN cfg n xs = some q) : q ∈ xs ∧ isNaNBits n q = true := by
  unfold propagatedNaN at h
  dsimp only at h
  split at h
  · cases hs : xs.find? (fun b => isNaNBits n b && b / 2^(fractionBits n - 1) % 2 == 0) with
    | none =>
      rw [hs] at h
      exact ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩
    | some b =>
      rw [hs] at h
      cases h
      have valid := List.find?_some hs
      exact ⟨List.mem_of_find?_eq_some hs, (Bool.and_eq_true _ _).mp valid |>.1⟩
  · exact ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem propagated_binary (cfg : Config) (n a b : Nat)
    (h : (propagatedNaN cfg n [a,b]).isSome = true) :
    isNaNBits n a = true ∨ isNaNBits n b = true := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨hm, hn⟩ := propagated_some hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> simp [hn]

/-- A float decoded from Julia's raw payload. Lean has one NaN. -/
def read64 (a : BitVec 64) : Float := Float.ofBits (UInt64.ofNat a.toNat)
def read32 (a : BitVec 32) : Float32 := Float32.ofBits (UInt32.ofNat a.toNat)

theorem read64_ofNat (x : Nat) : read64 (BitVec.ofNat 64 x) = Float.ofBits (UInt64.ofNat x) := by
  exact congrArg Float.ofBits (UInt64.ofNat_toNat (x := UInt64.ofNat x))
theorem read32_ofNat (x : Nat) : read32 (BitVec.ofNat 32 x) = Float32.ofBits (UInt32.ofNat x) := by
  exact congrArg Float32.ofBits (UInt32.ofNat_toNat (x := UInt32.ofNat x))

theorem read64_toBits (x : Float) : read64 x.toBits.toBitVec = x := by
  change Float.ofBits (UInt64.ofNat x.toBits.toNat) = x
  rw [UInt64.ofNat_toNat, float_roundtrip]
theorem read32_toBits (x : Float32) : read32 x.toBits.toBitVec = x := by
  change Float32.ofBits (UInt32.ofNat x.toBits.toNat) = x
  rw [UInt32.ofNat_toNat, float_roundtrip32]

private theorem nan_choice_fields (n : Nat) (neg : Bool) (payload : Nat)
    (width : n - 1 = exponentBits n + fractionBits n) :
    isNaNBits n ((if neg then 2^(n-1) else 0) +
      quietNaN n ((2^(exponentBits n) - 1) * 2^(fractionBits n) +
        payload % 2^(fractionBits n - 1))) = true := by
  have hp : 0 < fractionBits n := by
    unfold fractionBits
    split <;> first | decide | split <;> decide
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) (show fractionBits n - 1 < fractionBits n by omega)
  have sign : (if neg then 2^(n-1) else 0) =
      (if neg then 2^(exponentBits n) else 0) * 2^(fractionBits n) := by
    rw [width, Nat.pow_add]; split <;> simp
  rw [sign, Nat.add_comm, show quietNaN n = fun b => b ||| 2^(fractionBits n - 1) from rfl]
  simp only [isNaNBits, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.or_div_two_pow,
      Nat.div_eq_of_lt lt, Nat.or_zero, Nat.add_comm (_ * _),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (Nat.lt_trans (Nat.mod_lt payload (Nat.two_pow_pos _)) lt), Nat.zero_add]
    split <;> simp [Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos (exponentBits n)) (by decide : 0 < 1))]
  · rw [Nat.add_mul_mod_self_right, Nat.or_mod_two_pow, Nat.mod_eq_of_lt lt]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) Nat.right_le_or)

private theorem nan_chosen (cfg : Config) (op : Builtin) (n b : Nat)
    (width : n - 1 = exponentBits n + fractionBits n) (h : isNaNBits n b = true) :
    isNaNBits n (chosenNaN cfg op n b) = true := by
  unfold chosenNaN
  split
  · rw [ite_eq_left h]
    exact nan_choice_fields _ _ _ width
  · exact h

theorem read64_chosen (cfg : Config) (op : Builtin) (b : Nat) :
    read64 (BitVec.ofNat 64 (chosenNaN cfg op 64 b)) = read64 (BitVec.ofNat 64 b) := by
  by_cases h : isNaNBits 64 b = true
  · rw [read64_ofNat, read64_ofNat, float_nan_of_bits _ (nan_chosen cfg op _ _ rfl h), float_nan_of_bits _ h]
  · unfold chosenNaN; split <;> simp [h]

theorem read32_chosen (cfg : Config) (op : Builtin) (b : Nat) :
    read32 (BitVec.ofNat 32 (chosenNaN cfg op 32 b)) = read32 (BitVec.ofNat 32 b) := by
  by_cases h : isNaNBits 32 b = true
  · rw [read32_ofNat, read32_ofNat, float_nan_of_bits32 _ (nan_chosen cfg op _ _ rfl h), float_nan_of_bits32 _ h]
  · unfold chosenNaN; split <;> simp [h]

theorem read64_fp (cfg : Config) (op : Builtin) (args : List Nat) (out : Float)
    (h : ∀ q ∈ args, isNaNBits 64 q = true → out = Float.nan) :
    read64 (fpBits cfg op 64 args out.toBits.toNat) = out := by
  unfold fpBits
  rw [read64_chosen, read64_ofNat]
  split
  · rename_i q hq
    obtain ⟨hm, hn⟩ := propagated_some hq
    exact (float_quiet q hn).trans (h q hm hn).symm
  · split
    · rename_i hn
      have h' := float_nan_of_bits _ hn
      rw [UInt64.ofNat_toNat, float_roundtrip] at h'
      rw [h']; unfold defaultNaN; split <;> rfl
    · rw [UInt64.ofNat_toNat, float_roundtrip]

theorem read32_fp (cfg : Config) (op : Builtin) (args : List Nat) (out : Float32)
    (h : ∀ q ∈ args, isNaNBits 32 q = true → out = Float32.nan) :
    read32 (fpBits cfg op 32 args out.toBits.toNat) = out := by
  unfold fpBits
  rw [read32_chosen, read32_ofNat]
  split
  · rename_i q hq
    obtain ⟨hm, hn⟩ := propagated_some hq
    exact (float_quiet32 q hn).trans (h q hm hn).symm
  · split
    · rename_i hn
      have h' := float_nan_of_bits32 _ hn
      rw [UInt32.ofNat_toNat, float_roundtrip32] at h'
      rw [h']; unfold defaultNaN; split <;> rfl
    · rw [UInt32.ofNat_toNat, float_roundtrip32]

theorem read64_int (i : Int) :
    read64 (BitVec.ofNat 64 (fromIntegerFloat 64 i)) = Float.ofModel (Float.Model.ofInt i) := by
  rw [read64_ofNat]
  change Float.ofBits (UInt64.ofNat (Float.ofModel (Float.Model.ofInt i)).toBits.toNat) = _
  rw [UInt64.ofNat_toNat, float_roundtrip]

theorem read32_int (i : Int) :
    read32 (BitVec.ofNat 32 (fromIntegerFloat 32 i)) = Float32.ofModel (Float32.Model.ofInt i) := by
  rw [read32_ofNat]
  change Float32.ofBits (UInt32.ofNat (Float32.ofModel (Float32.Model.ofInt i)).toBits.toNat) = _
  rw [UInt32.ofNat_toNat, float_roundtrip32]

inductive FPOp where
  | add | sub | mul | div
  deriving Inhabited

def FPOp.eval {α : Type} [Add α] [Sub α] [Mul α] [Div α] (op : FPOp) (x y : α) : α :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y

def FPOp.builtin : FPOp → Builtin
  | .add => .add_float
  | .sub => .sub_float
  | .mul => .mul_float
  | .div => .div_float

def binary64 (cfg : Config) (op : FPOp) (a b : BitVec 64) : BitVec 64 :=
  fpBits cfg op.builtin 64 [a.toNat, b.toNat] (op.eval (read64 a) (read64 b)).toBits.toNat
def binary32 (cfg : Config) (op : FPOp) (a b : BitVec 32) : BitVec 32 :=
  fpBits cfg op.builtin 32 [a.toNat, b.toNat] (op.eval (read32 a) (read32 b)).toBits.toNat

open Float.Model in
private theorem nan_right (s : Format) (x : UnpackedFloat) :
    UnpackedFloat.add s x .notANumber = .notANumber ∧
    UnpackedFloat.sub s x .notANumber = .notANumber ∧
    UnpackedFloat.mul s x .notANumber = .notANumber ∧
    UnpackedFloat.div s x .notANumber = .notANumber := by
  cases x <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem read64_binary (cfg : Config) (op : FPOp) (a b : BitVec 64) :
    read64 (binary64 cfg op a b) = op.eval (read64 a) (read64 b) := by
  apply read64_fp
  intro q hm hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · rw [show read64 a = Float.nan from float_nan_of_bits _ hn]; cases op <;> rfl
  · rw [show read64 b = Float.nan from float_nan_of_bits _ hn]
    obtain ⟨ha, hs, hm, hd⟩ := nan_right .binary64 (read64 a).toModel.unpack
    cases op
    · exact congrArg (Float.ofModel ∘ Float.Model.pack) ha
    · exact congrArg (Float.ofModel ∘ Float.Model.pack) hs
    · exact congrArg (Float.ofModel ∘ Float.Model.pack) hm
    · exact congrArg (Float.ofModel ∘ Float.Model.pack) hd

theorem read32_binary (cfg : Config) (op : FPOp) (a b : BitVec 32) :
    read32 (binary32 cfg op a b) = op.eval (read32 a) (read32 b) := by
  apply read32_fp
  intro q hm hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · rw [show read32 a = Float32.nan from float_nan_of_bits32 _ hn]; cases op <;> rfl
  · rw [show read32 b = Float32.nan from float_nan_of_bits32 _ hn]
    obtain ⟨ha, hs, hm, hd⟩ := nan_right .binary32 (read32 a).toModel.unpack
    cases op
    · exact congrArg (Float32.ofModel ∘ Float32.Model.pack) ha
    · exact congrArg (Float32.ofModel ∘ Float32.Model.pack) hs
    · exact congrArg (Float32.ofModel ∘ Float32.Model.pack) hm
    · exact congrArg (Float32.ofModel ∘ Float32.Model.pack) hd

def sqrt64 (cfg : Config) (a : BitVec 64) : BitVec 64 :=
  fpBits cfg .sqrt_llvm 64 [a.toNat] (read64 a).sqrt.toBits.toNat
def sqrt32 (cfg : Config) (a : BitVec 32) : BitVec 32 :=
  fpBits cfg .sqrt_llvm 32 [a.toNat] (read32 a).sqrt.toBits.toNat

theorem read64_sqrt (cfg : Config) (a : BitVec 64) :
    read64 (sqrt64 cfg a) = (read64 a).sqrt := by
  apply read64_fp
  intro q hm hn
  rw [List.mem_singleton] at hm
  subst q; rw [show read64 a = Float.nan from float_nan_of_bits _ hn]; rfl
theorem read32_sqrt (cfg : Config) (a : BitVec 32) :
    read32 (sqrt32 cfg a) = (read32 a).sqrt := by
  apply read32_fp
  intro q hm hn
  rw [List.mem_singleton] at hm
  subst q; rw [show read32 a = Float32.nan from float_nan_of_bits32 _ hn]; rfl

inductive FPCmp where
  | eq | ne | lt | le

def FPCmp.unordered : FPCmp → Bool
  | .ne => true
  | _ => false

def FPCmp.eval {α : Type} [BEq α] [LT α] [LE α] [DecidableLT α] [DecidableLE α]
    (op : FPCmp) (x y : α) : Bool :=
  match op with
  | .eq => x == y
  | .ne => !(x == y)
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)

open Float.Model in
private theorem compare_nan (x : UnpackedFloat) :
    x.beq .notANumber = false ∧ x.lt .notANumber = false ∧ x.le .notANumber = false := by
  cases x <;> exact ⟨rfl, rfl, rfl⟩

theorem compare64 (cfg : Config) (op : FPCmp) (a b : BitVec 64)
    (h : (propagatedNaN cfg 64 [a.toNat, b.toNat]).isSome = true) :
    op.eval (read64 a) (read64 b) = op.unordered := by
  rcases propagated_binary _ _ _ _ h with ha | hb
  · rw [show read64 a = Float.nan from float_nan_of_bits _ ha]; cases op <;> rfl
  · rw [show read64 b = Float.nan from float_nan_of_bits _ hb]
    obtain ⟨he, hl, hle⟩ := compare_nan (read64 a).toModel.unpack
    cases op
    · exact he
    · exact congrArg Bool.not he
    · exact decide_eq_false (fun heq => Bool.false_ne_true (hl.symm.trans (of_decide_eq_true heq)))
    · exact decide_eq_false (fun heq => Bool.false_ne_true (hle.symm.trans (of_decide_eq_true heq)))

theorem compare32 (cfg : Config) (op : FPCmp) (a b : BitVec 32)
    (h : (propagatedNaN cfg 32 [a.toNat, b.toNat]).isSome = true) :
    op.eval (read32 a) (read32 b) = op.unordered := by
  rcases propagated_binary _ _ _ _ h with ha | hb
  · rw [show read32 a = Float32.nan from float_nan_of_bits32 _ ha]; cases op <;> rfl
  · rw [show read32 b = Float32.nan from float_nan_of_bits32 _ hb]
    obtain ⟨he, hl, hle⟩ := compare_nan (read32 a).toModel.unpack
    cases op
    · exact he
    · exact congrArg Bool.not he
    · exact decide_eq_false (fun heq => Bool.false_ne_true (hl.symm.trans (of_decide_eq_true heq)))
    · exact decide_eq_false (fun heq => Bool.false_ne_true (hle.symm.trans (of_decide_eq_true heq)))

/-- The machine's operation for a comparison. -/
def FPCmp.builtin : FPCmp → Builtin
  | .eq => .eq_float | .ne => .ne_float | .lt => .lt_float | .le => .le_float

private theorem builtin_compare (w : World) (heap : Heap) (cfg : Config) (bindings : List (Nat × Nat)) (t : JType) (op : FPCmp) (n : Nat) (a b : BitVec n) :
    J2L.builtin w heap cfg op.builtin [.bits t n a, .bits t n b] none bindings =
      (floatIntrinsic w cfg op.builtin [.bits t n a, .bits t n b] false).bind fun v => pure (BuiltinAction.value v heap) := by
  cases op <;> rfl

private theorem intrinsic_compare32 (w : World) (cfg : Config) (t : JType) (op : FPCmp) (a b : BitVec 32)
    (hf : floatFormat w t 32 = true) :
    floatIntrinsic w cfg op.builtin [.bits t 32 a, .bits t 32 b] false =
      if (propagatedNaN cfg 32 [a.toNat, b.toNat]).isSome then .ok (boolVal w op.unordered)
      else .ok (boolVal w (op.eval (read32 a) (read32 b))) := by
  have ra : Float32.ofBits { toBitVec := a } = read32 a := by have := read32_ofNat a.toNat; simpa using this.symm
  have rb : Float32.ofBits { toBitVec := b } = read32 b := by have := read32_ofNat b.toNat; simpa using this.symm
  unfold floatIntrinsic
  cases op <;> simp [FPCmp.builtin, hf, ra, rb, FPCmp.eval, FPCmp.unordered, bind, pure, Result.bind, List.mapM, List.mapM.loop] <;> rfl

/-- A comparison of `Float32`s. This is proved once for all payloads, because the kernel would count down a known one in the
interpreter's rule for the small formats. -/
theorem compare_step32 (w : World) (heap : Heap) (cfg : Config) (bindings : List (Nat × Nat)) (t : JType) (op : FPCmp) (a b : BitVec 32)
    (hf : floatFormat w t 32 = true) :
    J2L.builtin w heap cfg op.builtin [.bits t 32 a, .bits t 32 b] none bindings =
      .ok (.value (boolVal w (op.eval (read32 a) (read32 b))) heap) := by
  rw [builtin_compare, intrinsic_compare32 w cfg t op a b hf]
  exact fp_compare w heap _ _ _ (compare32 cfg op a b)

end J2L.Import
