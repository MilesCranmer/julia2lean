import Julia2Lean.Import.PlaceAddresses

namespace J2L

private theorem move_bind_fixed {α β : Type} {f : Nat → Nat} {g : β → β}
    {r s : Result α} {k l : α → Result β} (hr : s = r.move f id)
    (hk : ∀ a, l a = (k a).move f g) : (s >>= l) = (r >>= k).move f g := by
  rw [hr]
  exact Result.bind_move hk

private theorem move_mapM_fixed {α : Type} {f : Nat → Nat} (xs : List Val)
    {k l : Val → Result α} (hk : ∀ a, l (a.move f) = (k a).move f id) :
    (xs.map (Val.move f)).mapM l = (xs.mapM k).move f id := by
  simpa using Result.mapM_move hk xs

private theorem move_ite {α β : Type} (f : Nat → Nat) (g : α → β) (P : Prop) [Decidable P]
    (x y : Result α) : (if P then x else y).move f g = if P then x.move f g else y.move f g :=
  apply_ite _ _ _ _

private theorem ite_move {α : Type} {f : Nat → Nat} {g : α → α} {P : Prop} [Decidable P]
    {x y x' y' : Result α} (hx : x' = x.move f g) (hy : y' = y.move f g) :
    (if P then x' else y') = (if P then x else y).move f g := by
  rw [move_ite, hx, hy]

private theorem error_bind_result {α β : Type} (w : World) (s : String) (g : α → Result β) :
    (errorResult w s >>= g) = errorResult w s := by
  unfold errorResult raise
  cases exceptionVal w w.wk.errorException [stringVal s] <;> rfl

theorem Val.move_integerValue (f : Nat → Nat) (w : World) (t : JType) (n : Nat) (i : Int) :
    (integerValue w t n i).move f = integerValue w t n i := by
  unfold integerValue
  split <;> rfl

private theorem move_frozenFloatToInt (f : Nat → Nat) (cfg : Config) (op : Builtin)
    (t : JType) (n m b : Nat) (i : Option Int) :
    frozenFloatToInt cfg op t n m b i = (frozenFloatToInt cfg op t n m b i).move f id := by
  unfold frozenFloatToInt
  split
  · rfl
  split <;> first | rfl | split <;> rfl

variable (f : Nat → Nat)
private theorem anyAddress_move (xs : List Val) :
    (xs.map (Val.move f)).any containsAddress = xs.any containsAddress := by
  induction xs <;> simp [*]

theorem integerUnary_move (w : World) (op : Builtin) (a : Val) :
    integerUnary w op (a.move f) = (integerUnary w op a).move f (Val.move f) := by
  have h (v : Val) : (if containsAddress (v.move f) then Result.gap addressChoiceGap
      else errorResult w "integer intrinsic requires a primitive argument") =
      (if containsAddress v then Result.gap addressChoiceGap
      else errorResult w "integer intrinsic requires a primitive argument").move f (Val.move f) := by
    rw [containsAddress_move, move_ite, Result.move_errorResult]
    rfl
  specialize h a
  cases a <;> try exact h
  simp only [Val.move, integerUnary]
  split <;> simp only [Result.move, Val.move_integerValue]

private def floatHead (w : World) (args : List Val) (k : JType × Nat × Nat → Result Val) :=
  match args.head? with
  | some (.bits t n b) => pure (t,n,b.toNat) >>= k
  | some (.pointer ..) => Result.gap (if args.any containsAddress then addressChoiceGap
      else "unsupported floating format") >>= k
  | _ => if args.any containsAddress then Result.gap addressChoiceGap >>= k
    else errorResult w "float intrinsic requires primitive arguments" >>= k

private theorem floatHead_move (w : World) (args : List Val) {k l : JType × Nat × Nat → Result Val}
    (hk : ∀ x, l x = (k x).move f (Val.move f)) :
    floatHead w (args.map (Val.move f)) l = (floatHead w args k).move f (Val.move f) := by
  simp only [floatHead, anyAddress_move, List.head?_map, error_bind_result]
  cases args.head? with
  | none => simp only [Option.map, move_ite, Result.move_errorResult]; rfl
  | some v =>
    cases v <;> simp only [Option.map, Val.move, move_ite, Result.move_errorResult] <;>
      first | rfl | apply hk

set_option maxHeartbeats 2000000 in
theorem floatIntrinsic_move (w : World) (cfg : Config) (op : Builtin) (args : List Val) (fuse : Bool) :
    floatIntrinsic w cfg op (args.map (Val.move f)) fuse =
      (floatIntrinsic w cfg op args fuse).move f (Val.move f) := by
  unfold floatIntrinsic
  apply floatHead_move f w args
  rintro ⟨t, n, a⟩
  simp -zeta only [anyAddress_move]
  apply ite_move
  · rfl
  apply move_bind_fixed
  · apply move_mapM_fixed
    intro v
    cases v <;> simp only [Val.move, move_ite, Result.move_errorResult] <;> rfl
  intro bs
  extract_lets b c fused product nan
  repeat' first | rfl | apply ite_move
  cases nan <;> repeat' first | rfl | apply ite_move | split

theorem convertIntrinsic_move (w : World) (cfg : Config) (op : Builtin) (dest a : Val) :
    convertIntrinsic w cfg op (dest.move f) (a.move f) =
      (convertIntrinsic w cfg op dest a).move f (Val.move f) := by
  have h : (if containsAddress (dest.move f) || containsAddress (a.move f) then Result.gap addressChoiceGap
      else errorResult w "conversion intrinsic requires a type and a primitive value") =
      (if containsAddress dest || containsAddress a then Result.gap addressChoiceGap
      else errorResult w "conversion intrinsic requires a type and a primitive value").move f (Val.move f) := by
    simp [move_ite]
  cases dest <;> try exact h
  cases a <;> try exact h
  simp only [Val.move, convertIntrinsic]
  split
  · exact (Result.move_errorResult ..).symm
  split <;> repeat' first
    | rfl
    | exact (Result.move_errorResult ..).symm
    | exact move_frozenFloatToInt ..
    | apply ite_move
    | apply move_bind_fixed
    | (intro i)
    | rw [Result.move_ok, Val.move_integerValue]
    | split

variable {p : Placement} {w : World} {heap : Heap} {cfg : Config}

set_option maxHeartbeats 2000000 in
theorem Placement.Good.integerBinary (hp : p.Good w) (hn : p.n ≤ heap.size)
    (op : Builtin) (a b : Val) :
    integerBinary w (p.heap heap) op (a.move p.addr) (b.move p.addr) =
      (integerBinary w heap op a b).move p.addr (Val.move p.addr) := by
  have h : (if containsAddress (a.move p.addr) || containsAddress (b.move p.addr)
      then Result.gap addressChoiceGap else errorResult w "integer intrinsic requires primitive arguments") =
      (if containsAddress a || containsAddress b then Result.gap addressChoiceGap
      else errorResult w "integer intrinsic requires primitive arguments").move p.addr (Val.move p.addr) := by
    simp [move_ite]
  cases a <;> try exact h
  cases b <;> try exact h
  simp only [Val.move]
  apply ite_move
  · rfl
  apply ite_move
  · exact (Result.move_errorResult ..).symm
  split <;> repeat' first
    | rfl
    | exact (Result.move_errorResult ..).symm
    | exact raise_move p.addr (Val.move p.addr) w w.wk.divideError []
    | rw [Result.move_ok, Val.move_integerValue]
    | (rw [← hp.tupleVal hn]; simp only [List.map, Val.move_integerValue, Val.move_boolVal]; try rfl)
    | apply ite_move
    | split

private theorem move_bind {α β : Type} {f : Nat → Nat} {g : β → β}
    {r s : Result α} {k l : α → Result β} (h : α → α) (hr : s = r.move f h)
    (hk : ∀ a, l (h a) = (k a).move f g) : (s >>= l) = (r >>= k).move f g := by
  rw [hr]
  exact Result.bind_move hk

private theorem numberPointer_val (hc : cfg.Plain) (n : Nat) (t : JType) :
    (cfg.numberPointer n >>= fun q => pure (q.val t)) =
      (cfg.numberPointer n >>= fun q => pure (q.val t)).move f (Val.move f) := by
  apply move_bind (Pointer.move f) (hc.numberPointer f n)
  intro q
  simp only [Pointer.val_move, Result.move_pure]

private theorem onAddresses_plain_move (v : Val) :
    onAddresses.plain (v.move f) = (onAddresses.plain v).move f (Val.move f) := by
  unfold onAddresses.plain
  rw [containsAddress_move]
  split
  · rfl
  cases v <;> rfl

theorem onAddresses_move (hc : cfg.Plain) (w : World) (args : List Val)
    {k l : List Val → Result Val}
    (hk : ∀ xs, l (xs.map (Val.move f)) = (k xs).move f (Val.move f)) :
    onAddresses w cfg l (args.map (Val.move f)) =
      (onAddresses w cfg k args).move f (Val.move f) := by
  unfold onAddresses
  apply move_bind (List.map (Val.move f))
  · apply Result.mapM_move
    intro v
    have h := onAddresses_plain_move f v
    cases v <;> try exact h
    rename_i t a x
    apply ite_move
    · rfl
    apply move_bind_fixed (hc.addressNumber f (.addr a x))
    intro n
    rfl
  intro xs
  apply move_bind (Val.move f) (hk xs)
  intro v
  have h := onAddresses_plain_move f v
  cases v <;> try exact h
  apply ite_move
  · exact numberPointer_val f hc _ _
  · rfl

theorem convertPointer_move (hc : cfg.Plain) (w : World) (op : Builtin) (dest a : Val) :
    convertPointer w cfg op (dest.move f) (a.move f) =
      (convertPointer w cfg op dest a).move f (Val.move f) := by
  have h := convertIntrinsic_move f w cfg op dest a
  have num : convertPointer.numeric w cfg op (dest.move f) (a.move f) =
      (convertPointer.numeric w cfg op dest a).move f (Val.move f) := by
    unfold convertPointer.numeric
    apply onAddresses_move f hc w [a]
    intro xs
    rw [List.headD_map]
    exact convertIntrinsic_move f w cfg op dest _
  cases dest <;> try exact h
  cases a <;> try exact h
  all_goals apply ite_move <;> first | exact h | exact num | rfl

namespace Placement.Good

variable (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain)

include hp hn hc

private theorem addressBinary_mixed (op : Builtin) (u v : Val) (t : JType) (q : Pointer) (s : JType)
    (k : Nat) (left : Bool) :
    J2L.addressBinary.mixed w (p.heap heap) cfg op (u.move p.addr) (v.move p.addr) t (q.move p.addr) s k left =
      (J2L.addressBinary.mixed w heap cfg op u v t q s k left).move p.addr (Val.move p.addr) := by
  simp only [J2L.addressBinary.mixed, hc.addressChoice, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  apply ite_move
  · rfl
  apply ite_move
  · apply move_bind_fixed (hp.equalToNumber hn q k)
    intro b
    rfl
  apply ite_move
  · apply move_bind (Pointer.move p.addr) (hc.movePointer p.addr q _)
    intro r
    simp only [Pointer.val_move, Result.move_pure]
  · rfl

private theorem addressBinary_pointers (op : Builtin) (t s : JType) (a b : Allocation) (x y : Offset) :
    J2L.addressBinary w (p.heap heap) cfg op (.pointer t (a.move p.addr) x) (.pointer s (b.move p.addr) y) =
      (J2L.addressBinary w heap cfg op (.pointer t a x) (.pointer s b y)).move p.addr (Val.move p.addr) := by
  simp only [J2L.addressBinary, hp.emptyAlias_addr hn, hc.addressChoice, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte]
  apply ite_move
  · rfl
  apply ite_move
  · rfl
  apply ite_move
  · apply move_bind_fixed (hp.addressEqual hn hc (.addr a x) (.addr b y))
    intro eq
    rfl
  apply move_bind_fixed (hp.offsetDifference hn (a, Int.ofNat x.bytes) (b, Int.ofNat y.bytes))
  intro d
  split <;> try rfl
  apply ite_move
  · exact numberPointer_val p.addr hc _ _
  · rfl

theorem addressBinary (op : Builtin) (a b : Val) :
    J2L.addressBinary w (p.heap heap) cfg op (a.move p.addr) (b.move p.addr) =
      (J2L.addressBinary w heap cfg op a b).move p.addr (Val.move p.addr) := by
  have num : J2L.addressBinary.numeric w (p.heap heap) cfg op (a.move p.addr) (b.move p.addr) =
      (J2L.addressBinary.numeric w heap cfg op a b).move p.addr (Val.move p.addr) := by
    unfold J2L.addressBinary.numeric
    apply onAddresses_move p.addr hc w [a, b]
    intro xs
    rw [List.headD_map, List.getLastD_map]
    exact hp.integerBinary hn op _ _
  unfold J2L.addressBinary
  cases a <;> try exact num
  all_goals cases b <;> try exact num
  all_goals simp only [Val.move] at num ⊢
  all_goals try exact num
  case pointer.pointer t a x s b y =>
    exact hp.addressBinary_pointers hn hc op t s a b x y
  case pointer.bits t a x s n k =>
    by_cases h : n = 64
    · subst n
      exact hp.addressBinary_mixed hn hc op (.pointer t a x) (.bits s 64 k) t (.addr a x) s k.toNat true
    repeat' first
      | exact num
      | contradiction
      | (exfalso; apply h; exact (Val.bits.inj ‹Val.bits s n k = Val.bits _ 64 _›).2.1)
      | split
  case bits.pointer s n k t a x =>
    by_cases h : n = 64
    · subst n
      exact hp.addressBinary_mixed hn hc op (.bits s 64 k) (.pointer t a x) t (.addr a x) s k.toNat false
    repeat' first
      | exact num
      | contradiction
      | (exfalso; apply h; exact (Val.bits.inj ‹Val.bits s n k = Val.bits _ 64 _›).2.1)
      | split

end Placement.Good

private theorem isAddressOperand_move (w : World) (v : Val) :
    isAddressOperand w (v.move f) = isAddressOperand w v := by
  cases v <;> rfl

private theorem unary_move (hc : cfg.Plain) (w : World) (op : Builtin) (a : Val) :
    (match isAddressOperand w (a.move f) with
    | false => integerUnary w op (a.move f)
    | true => onAddresses w cfg (fun xs => integerUnary w op (xs.headD (a.move f))) [a.move f]) =
    (match isAddressOperand w a with
    | false => integerUnary w op a
    | true => onAddresses w cfg (fun xs => integerUnary w op (xs.headD a)) [a]).move f (Val.move f) := by
  rw [isAddressOperand_move]
  split
  · exact integerUnary_move f w op a
  · apply onAddresses_move f hc w [a]
    intro xs
    rw [List.headD_map]
    exact integerUnary_move f w op _

private theorem binary_move (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain)
    (op : Builtin) (a b : Val) :
    (match isAddressOperand w (a.move p.addr) || isAddressOperand w (b.move p.addr) with
    | false => integerBinary w (p.heap heap) op (a.move p.addr) (b.move p.addr)
    | true => addressBinary w (p.heap heap) cfg op (a.move p.addr) (b.move p.addr)) =
    (match isAddressOperand w a || isAddressOperand w b with
    | false => integerBinary w heap op a b
    | true => addressBinary w heap cfg op a b).move p.addr (Val.move p.addr) := by
  rw [isAddressOperand_move, isAddressOperand_move]
  split
  · exact hp.integerBinary hn op a b
  · exact hp.addressBinary hn hc op a b

set_option maxHeartbeats 1500000 in
private theorem haveFma_move (p : Placement) (w : World) (heap : Heap) (cfg : Config)
    (a : Val) (fuse : Option Bool) :
    intrinsic w (p.heap heap) cfg .have_fma [a.move p.addr] fuse =
      (intrinsic w heap cfg .have_fma [a] fuse).move p.addr (Val.move p.addr) := by
  have e := typeError_move p.addr (Val.move p.addr) w "have_fma" (.dt w.wk.dataType []) a ""
  have h : (if containsAddress (a.move p.addr) then Result.gap addressChoiceGap
      else typeError w "have_fma" (.dt w.wk.dataType []) (a.move p.addr)) =
      (if containsAddress a then Result.gap addressChoiceGap
      else typeError w "have_fma" (.dt w.wk.dataType []) a).move p.addr (Val.move p.addr) := by
    rw [containsAddress_move, move_ite, e]
    rfl
  cases a <;> try exact h
  rename_i t
  cases t <;> first | exact e | rfl | skip
  delta intrinsic
  dsimp only [Val.move]
  repeat' first | rfl | split

private theorem muladd_move (f : Nat → Nat) (w : World) (cfg : Config) (args : List Val)
    (fuse : Option Bool) :
    (match fuse with
    | some b => floatIntrinsic w cfg .muladd_float (args.map (Val.move f)) b
    | none => if (args.map (Val.move f)).any containsAddress then .gap addressChoiceGap
      else .gap "muladd fusion depends on the CPU's features on this target") =
    (match fuse with
    | some b => floatIntrinsic w cfg .muladd_float args b
    | none => if args.any containsAddress then .gap addressChoiceGap
      else .gap "muladd fusion depends on the CPU's features on this target").move f (Val.move f) := by
  cases fuse
  · simp [move_ite]
  · exact floatIntrinsic_move f w cfg .muladd_float args _

set_option maxHeartbeats 4000000 in
theorem Placement.Good.intrinsic (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain)
    (op : Builtin) (args : List Val) (fuse : Option Bool) :
    J2L.intrinsic w (p.heap heap) cfg op (args.map (Val.move p.addr)) fuse =
      (J2L.intrinsic w heap cfg op args fuse).move p.addr (Val.move p.addr) := by
  have gap : (if (args.map (Val.move p.addr)).any containsAddress then Result.gap addressChoiceGap
      else .gap ("unmodelled intrinsic or arity: " ++ op.name)) =
      (if args.any containsAddress then Result.gap addressChoiceGap
      else .gap ("unmodelled intrinsic or arity: " ++ op.name)).move p.addr (Val.move p.addr) := by
    simp [move_ite]
  cases op <;> first | exact gap | rfl | skip
  all_goals cases args <;> try exact gap
  all_goals rename_i a xs; cases xs <;> try exact gap
  all_goals
    first
    | exact unary_move p.addr hc w _ a
    | exact floatIntrinsic_move p.addr w cfg _ [a] false
    | exact haveFma_move p w heap cfg a fuse
    | skip
  all_goals rename_i b xs; cases xs <;> try exact gap
  all_goals
    first
    | exact binary_move hp hn hc _ a b
    | exact convertPointer_move p.addr hc w _ a b
    | exact floatIntrinsic_move p.addr w cfg _ [a, b] false
    | skip
  all_goals rename_i c xs; cases xs <;> try exact gap
  all_goals
    first
    | exact muladd_move p.addr w cfg [a, b, c] fuse
    | exact floatIntrinsic_move p.addr w cfg .fma_float [a, b, c] false

end J2L
