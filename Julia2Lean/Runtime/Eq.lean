import Julia2Lean.Syntax

namespace J2L

mutual
  def decJType (a b : JType) : Decidable (a = b) := by
    cases a with
    | dt n ps =>
      cases b with
      | dt m qs =>
        letI := decTParams ps qs
        exact decidable_of_iff (n = m ∧ ps = qs) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | union ts =>
      cases b with
      | union us =>
        letI := decJTypes ts us
        exact decidable_of_iff (ts = us) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | unionAll v t =>
      cases b with
      | unionAll u s =>
        letI := decTVar v u
        letI := decJType t s
        exact decidable_of_iff (v = u ∧ t = s) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | var n =>
      cases b with
      | var m => exact decidable_of_iff (n = m) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | bottom =>
      cases b with
      | bottom => exact isTrue rfl
      | _ => exact isFalse (by intro h; cases h)
    | vararg t n =>
      cases b with
      | vararg s m =>
        letI := decOptType t s
        letI := decOptParam n m
        exact decidable_of_iff (t = s ∧ n = m) (by simp)
      | _ => exact isFalse (by intro h; cases h)
  termination_by structural a

  def decTParam (a b : TParam) : Decidable (a = b) := by
    cases a with
    | ty t =>
      cases b with
      | ty s =>
        letI := decJType t s
        exact decidable_of_iff (t = s) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | val v =>
      cases b with
      | val u =>
        letI := decVal v u
        exact decidable_of_iff (v = u) (by simp)
      | _ => exact isFalse (by intro h; cases h)
  termination_by structural a

  def decTVar (a b : TVar) : Decidable (a = b) := by
    cases a with
    | mk i n l u =>
      cases b with
      | mk j m k v =>
        letI := decJType l k
        letI := decJType u v
        exact decidable_of_iff (i = j ∧ n = m ∧ l = k ∧ u = v) (by simp)
  termination_by structural a

  def decVal (a b : Val) : Decidable (a = b) := by
    cases a with
    | pointer t p x =>
      cases b with
      | pointer s q y =>
        letI := decJType t s
        exact decidable_of_iff (t = s ∧ p = q ∧ x = y) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | bits t n x =>
      cases b with
      | bits s m y =>
        cases decEq n m with
        | isFalse h => exact isFalse (by intro e; cases e; exact h rfl)
        | isTrue h =>
          subst m
          letI := decJType t s
          exact decidable_of_iff (t = s ∧ x = y) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | struct_ t fs =>
      cases b with
      | struct_ s gs =>
        letI := decJType t s
        letI := decVals fs gs
        exact decidable_of_iff (t = s ∧ fs = gs) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | type_ t =>
      cases b with
      | type_ s =>
        letI := decJType t s
        exact decidable_of_iff (t = s) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | tvar t =>
      cases b with
      | tvar s =>
        letI := decTVar t s
        exact decidable_of_iff (t = s) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | obj n =>
      cases b with
      | obj m => exact decidable_of_iff (n = m) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | sym n =>
      cases b with
      | sym m => exact decidable_of_iff (n = m) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | str ns =>
      cases b with
      | str ms => exact decidable_of_iff (ns = ms) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | svec ns =>
      cases b with
      | svec ms =>
        letI := decVals ns ms
        exact decidable_of_iff (ns = ms) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | builtin n =>
      cases b with
      | builtin m => exact decidable_of_iff (n = m) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | module_ n =>
      cases b with
      | module_ m => exact decidable_of_iff (n = m) (by simp)
      | _ => exact isFalse (by intro h; cases h)
    | typeName n =>
      cases b with
      | typeName m => exact decidable_of_iff (n = m) (by simp)
      | _ => exact isFalse (by intro h; cases h)
  termination_by structural a

  def decJTypes (a b : List JType) : Decidable (a = b) := by
    cases a with
    | nil =>
      cases b with
      | nil => exact isTrue rfl
      | cons _ _ => exact isFalse (by intro h; cases h)
    | cons x xs =>
      cases b with
      | nil => exact isFalse (by intro h; cases h)
      | cons y ys =>
        letI := decJType x y
        letI := decJTypes xs ys
        exact decidable_of_iff (x = y ∧ xs = ys) (by simp)
  termination_by structural a

  def decTParams (a b : List TParam) : Decidable (a = b) := by
    cases a with
    | nil =>
      cases b with
      | nil => exact isTrue rfl
      | cons _ _ => exact isFalse (by intro h; cases h)
    | cons x xs =>
      cases b with
      | nil => exact isFalse (by intro h; cases h)
      | cons y ys =>
        letI := decTParam x y
        letI := decTParams xs ys
        exact decidable_of_iff (x = y ∧ xs = ys) (by simp)
  termination_by structural a

  def decVals (a b : List Val) : Decidable (a = b) := by
    cases a with
    | nil =>
      cases b with
      | nil => exact isTrue rfl
      | cons _ _ => exact isFalse (by intro h; cases h)
    | cons x xs =>
      cases b with
      | nil => exact isFalse (by intro h; cases h)
      | cons y ys =>
        letI := decVal x y
        letI := decVals xs ys
        exact decidable_of_iff (x = y ∧ xs = ys) (by simp)
  termination_by structural a

  def decOptType (a b : Option JType) : Decidable (a = b) := by
    cases a with
    | none =>
      cases b with
      | none => exact isTrue rfl
      | some _ => exact isFalse (by intro h; cases h)
    | some x =>
      cases b with
      | none => exact isFalse (by intro h; cases h)
      | some y =>
        letI := decJType x y
        exact decidable_of_iff (x = y) (by simp)
  termination_by structural a

  def decOptParam (a b : Option TParam) : Decidable (a = b) := by
    cases a with
    | none =>
      cases b with
      | none => exact isTrue rfl
      | some _ => exact isFalse (by intro h; cases h)
    | some x =>
      cases b with
      | none => exact isFalse (by intro h; cases h)
      | some y =>
        letI := decTParam x y
        exact decidable_of_iff (x = y) (by simp)
  termination_by structural a
end

instance : DecidableEq JType := decJType
instance : DecidableEq TParam := decTParam
instance : DecidableEq TVar := decTVar
instance : DecidableEq Val := decVal
instance : BEq JType := ⟨fun a b => decide (a = b)⟩
instance : BEq TParam := ⟨fun a b => decide (a = b)⟩
instance : BEq Val := ⟨fun a b => decide (a = b)⟩

mutual
  /-- src/builtins.c:egal_types. Bound variables are compared through an alpha-renaming;
  with `names` (the `tvar_names` flag `===` passes), the bound variables' names must
  also be equal. A free variable equals only itself. -/
  def typeEgal (env : List (Nat × Nat)) (a b : JType) (names : Bool := false) : Bool :=
    match a, b with
    | .dt n ps, .dt m qs => n == m && paramsEgal env ps qs names
    | .union ts, .union us => typesEgal env ts us names
    | .unionAll (.mk i x l u) t, .unionAll (.mk j y k v) s =>
      (!names || x == y) && typeEgal env l k names && typeEgal env u v names &&
        typeEgal ((i,j)::env) t s names
    | .var i, .var j => i == j || env.lookup i == some j
    | .bottom, .bottom => true
    | .vararg t n, .vararg s m => optTypeEgal env t s names && optParamEgal env n m names
    | _, _ => false
  termination_by structural a

  def paramsEgal (env : List (Nat × Nat)) (a b : List TParam) (names : Bool) : Bool :=
    match a, b with
    | [], [] => true
    | p::ps, q::qs => paramEgal env p q names && paramsEgal env ps qs names
    | _, _ => false
  termination_by structural a

  def paramEgal (env : List (Nat × Nat)) (a b : TParam) (names : Bool := false) : Bool :=
    match a, b with
    | .ty t, .ty s => typeEgal env t s names
    | .val v, .val u => egal v u
    | _, _ => false
  termination_by structural a

  def typesEgal (env : List (Nat × Nat)) (a b : List JType) (names : Bool) : Bool :=
    match a, b with
    | [], [] => true
    | t::ts, s::ss => typeEgal env t s names && typesEgal env ts ss names
    | _, _ => false
  termination_by structural a

  def optTypeEgal (env : List (Nat × Nat)) (a b : Option JType) (names : Bool) : Bool :=
    match a, b with
    | none, none => true
    | some t, some s => typeEgal env t s names
    | _, _ => false
  termination_by structural a

  def optParamEgal (env : List (Nat × Nat)) (a b : Option TParam) (names : Bool) : Bool :=
    match a, b with
    | none, none => true
    | some t, some s => paramEgal env t s names
    | _, _ => false
  termination_by structural a

  /-- src/builtins.c:jl_egal__bitstag, compare_fields, compare_svec.
  Heap addresses preserve identity; primitive values preserve their type and all bits. -/
  def egal (a b : Val) : Bool :=
    match a, b with
    | .bits t n x, .bits s m y => n == m && typeEgal [] t s true && x.toNat == y.toNat
    | .pointer t p x, .pointer s q y => p == q && typeEgal [] t s true && (x == y || x.bytes == y.bytes)
    | .struct_ t fs, .struct_ s gs => typeEgal [] t s true && valsEgal fs gs
    | .obj i, .obj j => i == j
    | .type_ t, .type_ s => typeEgal [] t s true
    | .tvar (.mk i ..), .tvar (.mk j ..) => i == j
    | .sym i, .sym j => i == j
    | .str xs, .str ys => xs == ys
    | .svec xs, .svec ys => valsEgal xs ys
    | .builtin x, .builtin y => x == y
    | .module_ x, .module_ y => x == y
    | .typeName x, .typeName y => x == y
    | _, _ => false
  termination_by structural a

  def valsEgal (a b : List Val) : Bool :=
    match a, b with
    | [], [] => true
    | x::xs, y::ys => egal x y && valsEgal xs ys
    | _, _ => false
  termination_by structural a
end

end J2L
