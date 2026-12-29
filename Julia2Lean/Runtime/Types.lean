import Julia2Lean.Runtime.Core

namespace J2L

abbrev TypeEnv := List (Nat × TParam)

mutual
  /-- src/jltypes.c:jl_instantiate_type_in_env. Substitute by TypeVar identity. -/
  def substType (env : TypeEnv) (t : JType) : JType :=
    match t with
    | .var i => match env.lookup i with | some (.ty s) => s | _ => t
    | .dt n ps => .dt n (substParams env ps)
    | .union ts => .union (substTypes env ts)
    | .unionAll v b => .unionAll (substVar env v) (substType (env.filter (fun p => p.1 != v.id)) b)
    | .vararg t n => .vararg (substOptType env t) (substOptParam env n)
    | .bottom => .bottom
  termination_by structural t

  def substParam (env : TypeEnv) (p : TParam) : TParam :=
    match p with
    | .ty (.var i) => (env.lookup i).getD p
    | .ty t => .ty (substType env t)
    | .val v => .val (substVal env v)
  termination_by structural p

  def substVar (env : TypeEnv) (v : TVar) : TVar :=
    match v with
    | .mk i n l u => .mk i n (substType env l) (substType env u)
  termination_by structural v

  def substVal (env : TypeEnv) (v : Val) : Val :=
    match v with
    | .bits t n b => .bits (substType env t) n b
    | .struct_ t fs => .struct_ (substType env t) (substVals env fs)
    | .type_ t => .type_ (substType env t)
    | .tvar v => .tvar (substVar env v)
    | .svec vs => .svec (substVals env vs)
    | v => v
  termination_by structural v

  def substParams (env : TypeEnv) (ps : List TParam) : List TParam :=
    match ps with | [] => [] | p::ps => substParam env p :: substParams env ps
  termination_by structural ps

  def substTypes (env : TypeEnv) (ts : List JType) : List JType :=
    match ts with | [] => [] | t::ts => substType env t :: substTypes env ts
  termination_by structural ts

  def substVals (env : TypeEnv) (vs : List Val) : List Val :=
    match vs with | [] => [] | v::vs => substVal env v :: substVals env vs
  termination_by structural vs

  def substOptType (env : TypeEnv) (t : Option JType) : Option JType :=
    match t with | none => none | some x => some (substType env x)
  termination_by structural t

  def substOptParam (env : TypeEnv) (p : Option TParam) : Option TParam :=
    match p with | none => none | some x => some (substParam env x)
  termination_by structural p
end

def parameterEnv (vs : List TVar) (ps : List TParam) : TypeEnv :=
  (vs.zip ps).map (fun (v,p) => (v.id,p))

/-- src/jltypes.c:jl_typeof. Type objects have the runtime meta-type, not Type{T}. -/
def typeOf (w : World) (heap : Heap) : Val → Result JType
  | .bits t .. | .struct_ t .. => .ok t
  | .obj a => match heap[a]? with | some o => .ok o.ty | none => .gap "invalid heap address"
  | .type_ (.dt ..) => .ok (.dt w.wk.dataType [])
  | .type_ (.unionAll ..) => .ok (.dt w.wk.unionAll [])
  | .type_ (.union ..) => .ok (.dt w.wk.union [])
  | .type_ .bottom => .ok (.dt w.wk.typeofBottom [])
  | .type_ (.vararg ..) => .ok (.dt w.wk.typeofVararg [])
  | .type_ (.var ..) => .ok (.dt w.wk.typeVar [])
  | .tvar _ => .ok (.dt w.wk.typeVar [])
  | .sym _ => .ok (.dt w.wk.symbol [])
  | .str _ => .ok (.dt w.wk.string [])
  | .svec _ => .ok (.dt w.wk.simpleVector [])
  | .module_ _ => .ok (.dt w.wk.module_ [])
  | .typeName _ => .ok (.dt w.wk.typeName [])
  | .builtin b => match w.builtinTypes.lookup b with
      | some t => .ok t
      | none => .gap "missing builtin type"

def typesOf (w : World) (heap : Heap) (vs : List Val) : Result (List TParam) :=
  match vs with
  | [] => .ok []
  | v::vs => do
    let t ← typeOf w heap v
    let ts ← typesOf w heap vs
    pure (.ty t::ts)

def tupleVal (w : World) (heap : Heap) (vs : List Val) : Result Val := do
  let ts ← typesOf w heap vs
  pure (.struct_ (.dt w.wk.tuple ts) vs)

/-- src/jltypes.c:jl_apply_datatype. Parameters instantiate fields and the supertype. -/
def superType (w : World) : JType → Result JType
  | .dt n ps => match w.typenames[n]? with
      | some d => .ok (substType (parameterEnv d.params ps) d.super)
      | none => .gap "missing type declaration"
  | _ => .gap "supertype of non-DataType"

/-- The names of a `NamedTuple{names, T}`: the symbols of its `names` parameter. -/
def namedTupleNames : List TParam → Result (List Nat)
  | [.val (.struct_ _ names), _] => names.mapM fun v => match v with
    | .sym s => .ok s
    | _ => .gap "NamedTuple name is not a Symbol"
  | _ => .gap "NamedTuple without concrete names"

/-- src/jltypes.c:inst_datatype_inner: a tuple's fields are its parameters, and a
`NamedTuple{names, T}`'s are the parameters of `T` (each `Union{}` when `T` is); other
types declare theirs in their type name. -/
def fieldTypes (w : World) : JType → Result (List JType)
  | .dt n ps =>
    if n == w.wk.tuple then
      ps.mapM (fun p => match p with | .ty t => .ok t | _ => .gap "non-type tuple element")
    else if n == w.wk.namedTuple then match ps with
      | [_, .ty (.dt k ts)] =>
        if k == w.wk.tuple then ts.mapM (fun p => match p with | .ty t => .ok t | _ => .gap "non-type tuple element")
        else .gap "NamedTuple field types are not a tuple type"
      | [_, .ty .bottom] => do pure (List.replicate (← namedTupleNames ps).length .bottom)
      | _ => .gap "NamedTuple field types are not a tuple type"
    else match w.typenames[n]? with
      | some d => .ok (substTypes (parameterEnv d.params ps) d.fieldTypes)
      | none => .gap "missing field declaration"
  | _ => .gap "fields of non-DataType"

/-- Field names as symbol ids: a `NamedTuple`'s come from its `names` parameter. -/
def fieldNames (w : World) : JType → Result (List Nat)
  | .dt n ps =>
    if n == w.wk.namedTuple then namedTupleNames ps
    else match w.typenames[n]? with
      | some d => .ok d.fieldNames
      | none => .gap "missing type field names"
  | _ => .gap "field names of non-DataType"

def primitiveWidth (w : World) : JType → Option Nat
  | .dt n _ => match w.typenames[n]? with | some { kind := .primitive b, .. } => some b | _ => none
  | _ => none

mutual
  def freeType (t : JType) : List Nat :=
    match t with
    | .var i => [i]
    | .dt _ ps => freeParams ps
    | .union ts => freeTypes ts
    | .unionAll (.mk i _ l u) b => (freeType l ++ freeType u ++ freeType b).filter (· != i)
    | .vararg t n => freeOptType t ++ freeOptParam n
    | .bottom => []
  termination_by structural t
  def freeParam (p : TParam) : List Nat :=
    match p with | .ty t => freeType t | .val _ => []
  termination_by structural p
  def freeParams (ps : List TParam) : List Nat :=
    match ps with | [] => [] | p::ps => freeParam p ++ freeParams ps
  termination_by structural ps
  def freeTypes (ts : List JType) : List Nat :=
    match ts with | [] => [] | t::ts => freeType t ++ freeTypes ts
  termination_by structural ts
  def freeOptType (t : Option JType) : List Nat :=
    match t with | none => [] | some x => freeType x
  termination_by structural t
  def freeOptParam (p : Option TParam) : List Nat :=
    match p with | none => [] | some x => freeParam x
  termination_by structural p
end

/-- src/jltypes.c:jl_inst_arg_tuple_type with `leaf`: a type-valued argument
dispatches as `Type{T}`. -/
def dispatchType (w : World) (heap : Heap) : Val → Result JType
  | .type_ t => .ok (.dt w.wk.type_ [.ty t])
  | v => typeOf w heap v

/-- src/subtype.c:widen_Type. Argument-slot type variables bind `typeof(T)` for a
`Type{T}` lower bound, and a union whose members all widen to one type widens to it. -/
def covariantType (w : World) (t : JType) : Result JType :=
  match t with
  | .dt n [.ty (.var _)] => .ok t
  | .dt n [.ty s] => if n == w.wk.type_ then typeOf w #[] (.type_ s) else .ok t
  | .union ts => do
    let ws ← ts.mapM fun m => match m with
      | .dt n [.ty s] => if n == w.wk.type_ && !(match s with | .var _ => true | _ => false)
                         then typeOf w #[] (.type_ s) else .ok m
      | m => .ok m
    match ws with
    | x :: rest => if rest.all (typeEgal [] x) then pure x else pure t
    | [] => pure t
  | t => .ok t

/-- src/julia.h:jl_is_kind. These runtime kinds contain type objects. -/
def isTypeKind (w : World) (t : JType) : Bool :=
  match t with
  | .dt n [] => [w.wk.dataType,w.wk.unionAll,w.wk.union,w.wk.typeofBottom].contains n
  | _ => false


mutual
  /-- src/jltypes.c:jl_is_concrete_type. Tuple parameters are covariant. -/
  def isConcrete (w : World) (t : JType) : Result Bool :=
    match t with
    | .dt n ps =>
      if n == w.wk.tuple then concreteParams w ps
      else match w.typenames[n]? with
        | some d => .ok (d.kind != .abstract && freeParams ps == [] && ps.length == d.params.length)
        | none => .gap "missing declaration for concrete-type test"
    | _ => .ok false
  termination_by structural t

  def concreteParams (w : World) (ps : List TParam) : Result Bool :=
    match ps with
    | [] => .ok true
    | .ty t::ps => do
      if ← isConcrete w t then concreteParams w ps else pure false
    | _ => .ok false
  termination_by structural ps
end

abbrev MatchEnv := List (Nat × (TParam × Bool))

def MatchEnv.values (env : MatchEnv) : TypeEnv :=
  env.map (fun (i,(p,_)) => (i,p))

inductive MatchResult where
  | matched (env : MatchEnv) (alternatives : List MatchEnv := [])
  | noMatch
  | unsupported (message : String)
  deriving Repr

namespace MatchResult

/-- src/subtype.c:subtype_union. Keep environments until later constraints
can reject a branch; selecting the first branch immediately loses valid matches. -/
def orElse (a b : MatchResult) : MatchResult :=
  match a,b with
  | .unsupported s,_ | _,.unsupported s => .unsupported s
  | .noMatch,r | r,.noMatch => r
  | .matched e es,.matched f fs => .matched e (es ++ f::fs)

def andThen (r : MatchResult) (f : MatchEnv → MatchResult) : MatchResult :=
  match r with
  | .matched e es => (e::es).foldl (fun acc env => orElse acc (f env)) .noMatch
  | .noMatch => .noMatch
  | .unsupported s => .unsupported s

end MatchResult

/-- src/subtype.c:subtype_tuple: on the left of a relation, a tuple type whose only
variable `N` (with full bounds) is the length of its trailing `Vararg{T, N}` is
treated as unbounded (`Vararg{T}`), since `N` may be any length. The parameters with
that `Vararg` unbounded; `none` for any other quantified tuple. -/
def quantifiedLengthTuple (w : World) (locals : List TVar) (qs : List TParam) : Option (List TParam) :=
  match locals, qs.getLast? with
  | [v], some (.ty (.vararg elt (some (.ty (.var i))))) =>
    if i == v.id && v.lower == .bottom && v.upper == .dt w.wk.any [] &&
        (freeParams qs).count i == 1 then
      some (qs.dropLast ++ [.ty (.vararg elt none)])
    else none
  | _, _ => none

def addOccurrences (a b : Nat × Bool) : Nat × Bool := (a.1+b.1,a.2 || b.2)

mutual
  /-- src/subtype.c:diagonal constraints. Invariance and repeated covariance
  are counted structurally; an unbounded Vararg can repeat its element type. A
  UnionAll binding the same variable shadows it: Julia reuses a struct's `TypeVar` in
  its default constructor, `Complex(re::T, im::T) where T` with `Type{Complex}`. -/
  def occurrences (w : World) (id : Nat) (inv : Bool) (t : JType) : Nat × Bool :=
    match t with
    | .var i => if i == id then (if inv then 0 else 1, inv) else (0,false)
    | .dt n ps => paramOccurrences w id (inv || n != w.wk.tuple) ps
    | .union ts => unionOccurrences w id inv ts
    | .unionAll v b => if v.id == id then (0,false) else occurrences w id inv b
    | .vararg (some t) count =>
      let c := occurrences w id inv t
      let repeats := match count with
        | some (.val (.bits _ _ n)) => min 2 n.toNat
        | _ => 2
      (c.1*repeats,c.2)
    | .vararg none _ | .bottom => (0,false)
  termination_by structural t

  def paramOccurrences (w : World) (id : Nat) (inv : Bool) (ps : List TParam) : Nat × Bool :=
    match ps with
    | [] => (0,false)
    | .ty t::ps => addOccurrences (occurrences w id inv t) (paramOccurrences w id inv ps)
    | .val _::ps => paramOccurrences w id inv ps
  termination_by structural ps

  def unionOccurrences (w : World) (id : Nat) (inv : Bool) (ts : List JType) : Nat × Bool :=
    match ts with
    | [] => (0,false)
    | t::ts =>
      let a := occurrences w id inv t
      let b := unionOccurrences w id inv ts
      (max a.1 b.1,a.2 || b.2)
  termination_by structural ts
end

def outerVars : JType → List TVar × JType
  | .unionAll v b => let (vs,t) := outerVars b; (v::vs,t)
  | t => ([],t)

/-- src/subtype.c:forall_exists_equal on two quantified types over the same invariant
type name `D` (not `Tuple`): `a = D{…, Y, …} where …` can never equal
`b = D{…, X, …} where …` when `Y` is one of `a`'s own variables whose lower bound is
`Union{}` and whose upper bound is a `DataType` or a `Union` (so not `Union{}`), and
`X` mentions none of `b`'s own variables. `a` then contains `D{…, Union{}, …}` and
`D{…, upper, …}`, while for any binding of the enclosing variables every instance of
`b` has the single parameter `X` there. Equality is symmetric, so callers test both
orders. -/
def invariantlyDistinct (w : World) (a b : JType) : Bool :=
  let (avs, abody) := outerVars a
  let (bvs, bbody) := outerVars b
  match abody, bbody with
  | .dt n ps, .dt m qs =>
    n == m && n != w.wk.tuple && ps.length == qs.length &&
    (ps.zip qs).any fun (p, q) => match p with
      | .ty (.var i) => match avs.find? (·.id == i) with
        | some v => v.lower == .bottom && (match v.upper with | .dt .. | .union (_::_) => true | _ => false) &&
          (freeParam q).all (fun j => !bvs.any (·.id == j))
        | none => false
      | _ => false
  | _, _ => false

/-- Two quantified types whose bodies have different type names, neither `Any` nor a
kind (`DataType`, `UnionAll`, `Union`, `TypeofBottom`, `TypeofVararg`), and whose
variables all have lower bound `Union{}`, are never equal: every instance of the first is
a type of the first name and every instance of the second one of the second. A type of
one name is below a type of another only along the declared supertype chain, which
cannot lead both ways; `Tuple` and `Type` cannot be subtyped, and a `Type{T}` is below a
type of another name only when that name is `Any` or a kind. -/
def distinctlyNamed (w : World) (a b : JType) : Bool :=
  let (avs, abody) := outerVars a
  let (bvs, bbody) := outerVars b
  let kindOrAny := fun k => [w.wk.any, w.wk.dataType, w.wk.unionAll, w.wk.union,
    w.wk.typeofBottom, w.wk.typeofVararg].contains k
  (avs ++ bvs).all (·.lower == .bottom) &&
  match abody, bbody with
  | .dt n _, .dt m _ => n != m && !kindOrAny n && !kindOrAny m
  | _, _ => false

/-- `a`'s body, `b`'s body with `b`'s binders renamed to `a`'s, and `a`'s binder ids,
when the two quantified types bind equally many variables with equal bounds in binding
order. Bodies that then match invariantly, without binding an enclosing variable to one
of `a`'s, make `a` and `b` the same type up to renaming. -/
def alphaRenamed (a b : JType) : Option (JType × JType × List Nat) :=
  let (avs, abody) := outerVars a
  let (bvs, bbody) := outerVars b
  let pairs := (avs.zip bvs).map fun (x, y) => (x.id, y.id)
  if avs.length == bvs.length && (avs.zip bvs).all (fun (x, y) =>
      typeEgal pairs x.lower y.lower && typeEgal pairs x.upper y.upper)
  then some (abody, substType (pairs.map fun (x, y) => (y, .ty (.var x))) bbody, avs.map (·.id))
  else none

def joinType (a b : JType) : JType :=
  if typeEgal [] a b then a else .union [a,b]

mutual
  /-- src/subtype.c:subtype_var. Covariance contributes lower bounds; invariant
  occurrences fix the parameter, independently of the order of arguments. -/
  def bindParam (fuel : Nat) (w : World) (root : JType) (inv : Bool)
      (id : Nat) (value : TParam) (env : MatchEnv) : MatchResult :=
    match fuel with
    | 0 => .unsupported "variable binding depth exhausted"
    | fuel+1 =>
      let set := fun p fixed => MatchResult.matched ((id,(p,fixed))::env.filter (fun p => p.1 != id))
      match env.lookup id with
      | none => set value inv
      | some (old,fixed) =>
        if paramEgal [] old value then set old (fixed || inv)
        else match old,value with
        | .ty a,.ty b =>
          if fixed then
            if inv then .noMatch
            else (subtype fuel w b a).andThen (fun _ => .matched env)
          else if inv then (subtype fuel w a b).andThen (fun _ => set value true)
          else
            let (count,hasInv) := occurrences w id false
              (substType (env.values.filter (fun p => p.1 != id)) (outerVars root).2)
            if !hasInv && count > 1 then .noMatch
            else set (.ty (joinType a b)) false
        | _,_ => .noMatch

  /-- src/subtype.c:jl_subtype_env, subtype, subtype_tuple, subtype_unionall.
  This fragment accepts closed left-hand types; unsupported forms remain explicit. As in
  `jl_subtype_env`, `Any` on the right, `Union{}` on the left and equal types (bound
  variables renamed) are related at once. A UnionAll on the left is opened before one
  on the right at the same position, so the right's variables are chosen after the
  left's (`late`). -/
  def subtype (fuel : Nat) (w : World) (a b : JType) : MatchResult :=
    match fuel with
    | 0 => .unsupported "type relation depth exhausted"
    | fuel+1 =>
      if b == .dt w.wk.any [] || a == .bottom || typeEgal [] a b then .matched []
      else
      let (vs,body) := outerVars b
      let late := match a with | .unionAll .. => vs.map (·.id) | _ => []
      (matchType fuel w vs b late false a body []).andThen (checkBounds fuel w vs)

  /-- src/subtype.c:subtype_ccheck, subtype_unionall. A local binder checks its
  own bound; rechecking every enclosing binder here recursively reopens that scope. -/
  def checkBound (fuel : Nat) (w : World) (scope : List TVar) (v : TVar) (env : MatchEnv) : MatchResult :=
    match fuel with
    | 0 => .unsupported "type bound depth exhausted"
    | fuel+1 => match env.lookup v.id with
      | none => .matched env
      | some (.val _,_) =>
        if v.lower == .bottom && v.upper == .dt w.wk.any [] then .matched env else .noMatch
      | some (.ty t,_) =>
        let lower := substType env.values v.lower
        let upper := substType env.values v.upper
        (matchType fuel w scope lower [] false lower t env).andThen (fun e =>
          matchType fuel w scope upper [] false t upper e)

  def checkBounds (fuel : Nat) (w : World) (vs : List TVar) (env : MatchEnv) : MatchResult :=
    match fuel with
    | 0 => .unsupported "type bounds depth exhausted"
    | fuel+1 =>
      let checked : MatchResult := vs.foldl
        (fun r v => r.andThen (checkBound fuel w vs v)) (.matched env)
      checked.andThen (fun e =>
        if e.length > env.length then checkBounds fuel w vs e else .matched e)

  /-- src/subtype.c:forall_exists_equal: types that mention no TypeVar once the fixed
  bindings of `env` are substituted are equal exactly when each is a subtype of the
  other; `none` when a TypeVar remains. -/
  def closedEqual (fuel : Nat) (w : World) (a b : JType) (env : MatchEnv) : Option MatchResult :=
    match fuel with
    | 0 => none
    | fuel+1 =>
      let fixed := env.filterMap fun (i, (p, f)) => if f then some (i, p) else none
      let (a, b) := (substType fixed a, substType fixed b)
      if freeType a != [] || freeType b != [] then none
      else some (match subtype fuel w a b with
        | .matched .. => match subtype fuel w b a with
          | .matched .. => .matched env
          | r => r
        | r => r)

  /-- `late` lists the variables of `vars` chosen after the left type's own UnionAll
  variables at this position (src/subtype.c opens a left UnionAll first). -/
  def matchType (fuel : Nat) (w : World) (vars : List TVar) (root : JType) (late : List Nat)
      (inv : Bool) (a b : JType) (env : MatchEnv) : MatchResult :=
    match fuel with
    | 0 => .unsupported "type matching depth exhausted"
    | fuel+1 =>
      if (!inv && a == .bottom) || typeEgal [] a b then .matched env
      else match a with
      | .union ts =>
        if inv then matchTypeCore fuel w vars root late inv a b env
        else ts.foldl (fun r t => r.andThen (fun e => matchType fuel w vars root late false t b e)) (.matched env)
      | _ => matchTypeCore fuel w vars root late inv a b env

  def matchTypeCore (fuel : Nat) (w : World) (vars : List TVar) (root : JType) (late : List Nat)
      (inv : Bool) (a b : JType) (env : MatchEnv) : MatchResult :=
    match fuel with
    | 0 => .unsupported "type matching depth exhausted"
    | fuel+1 =>
      if typeEgal [] a b then .matched env
      else match b with
      | .var i =>
        if vars.any (fun v => v.id == i) then
          let (count,hasInv) := occurrences w i false (substType (env.values.filter (fun p => p.1 != i)) (outerVars root).2)
          let actual := if inv || hasInv then Result.ok a else covariantType w a
          match actual with
          | .ok a =>
            if !inv && !hasInv && count > 1 then
              match isConcrete w a with
              | .ok true => bindParam fuel w root inv i (.ty a) env
              | .ok false => .noMatch
              | .gap s => .unsupported s
              | _ => .unsupported "invalid concrete-type test"
            else bindParam fuel w root inv i (.ty a) env
          | .gap s => .unsupported s
          | _ => .unsupported "invalid covariant type kind"
        else .unsupported "free TypeVar in signature"
      | .unionAll v body =>
        if inv then
          let gap := fun (_ : Unit) => (closedEqual fuel w a b env).getD (MatchResult.unsupported
            ("quantified invariant type equality: " ++ typeLabel w 7 a ++ " vs " ++ typeLabel w 7 b))
          match a with
          | .dt n _ =>
            -- A `Tuple` or `Type{...}` can equal a quantified type of its own name
            -- (`Tuple{Vararg{Int}}` is `Tuple{Vararg{Int, N}} where N`), never one of
            -- another name: every instance of that is a type of the other name.
            if n == w.wk.tuple || n == w.wk.type_ then match (outerVars b).2 with
              | .dt m _ => if m == w.wk.tuple || m == w.wk.type_ then gap () else .noMatch
              | _ => gap ()
            else .noMatch
          | .unionAll .. =>
            if distinctlyNamed w a b || invariantlyDistinct w a b || invariantlyDistinct w b a then .noMatch
            else match alphaRenamed a b with
              | some (abody, renamed, bound) =>
                match matchType fuel w vars root [] true abody renamed env with
                | .matched e alts =>
                  let captures := (e :: alts).any fun e =>
                    e.any fun (_, (p, _)) => (freeParam p).any bound.contains
                  if captures then gap () else .matched e alts
                | _ => gap ()
              | none => gap ()
          | _ => gap ()
        else
          let late := match a with | .unionAll .. => v.id :: late | _ => late
          (matchType fuel w (v::vars) body late false a body env).andThen (fun e =>
            (checkBound fuel w (v::vars) v e).andThen (fun e =>
              .matched (e.filter (fun p => p.1 != v.id))))
      | .union ts =>
        if inv then
          let excluded := ts.any (fun t => freeType t == [] &&
            match subtype fuel w t a with | .noMatch => true | _ => false)
          if excluded then .noMatch else .unsupported "invariant union parameter relation"
        else ts.foldl (fun r t => r.orElse (matchType fuel w vars root late false a t env)) .noMatch
      | .bottom => .noMatch
      | .vararg .. => .unsupported "Vararg outside a tuple"
      | .dt n ps =>
        if !inv && n == w.wk.any then .matched env
        else match a with
        | .bottom => if inv then .noMatch else .matched env
        | .union ts =>
          if inv then .noMatch
          else ts.foldl (fun r t => r.andThen (fun e => matchType fuel w vars root late false t b e)) (.matched env)
        | .unionAll .. =>
          if inv then
            if n == w.wk.tuple then
              if distinctlyNamed w a b then .noMatch else (closedEqual fuel w a b env).getD (.unsupported ("invariant quantified tuple equality: " ++
                typeLabel w 7 a ++ " vs " ++ typeLabel w 7 b))
            else .noMatch
          else
            let (localVars,body) := outerVars a
            match body with
            | .dt m qs =>
              if m == n then
                if n == w.wk.tuple then
                  match quantifiedLengthTuple w localVars qs with
                  | some qs => matchTuple fuel w vars root qs ps env
                  | none => .unsupported "universally quantified tuple relation"
                else matchLeftQuantified fuel w vars root late localVars qs ps env
              else match superType w body with
                | .ok parent =>
                  let free := freeType parent
                  let lifted := (localVars.filter (fun v => free.contains v.id)).foldr JType.unionAll parent
                  matchType fuel w vars root late false lifted b env
                | .gap s => .unsupported s
                | _ => .unsupported "invalid quantified supertype relation"
            | _ => .unsupported "left UnionAll type relation"
        | .var .. => .unsupported "free TypeVar on left of type relation"
        | .vararg .. => .unsupported "left Vararg type relation"
        | .dt m qs =>
          if m == n then
            if n == w.wk.tuple then
              if inv then matchTupleInvariant fuel w vars root qs ps env
              else matchTuple fuel w vars root qs ps env
            else matchParams fuel w vars root qs ps env
          else if inv || m == w.wk.any then .noMatch
          -- src/subtype.c:subtype (DataType case): a DataType other than `Type{..}` and
          -- `TypeofBottom` is a subtype of `Type{T}` only when it is a kind and `T` is a
          -- variable with full bounds, as `DataType <: Type`.
          else if n == w.wk.type_ && m != w.wk.type_ && m != w.wk.typeofBottom then
            match ps with
            | [.ty (.var i)] =>
              if !isTypeKind w a then .noMatch
              else match vars.find? (fun v => v.id == i) with
              | some v => if v.lower == .bottom && v.upper == .dt w.wk.any [] then .matched env
                          else .unsupported "constrained runtime-kind to Type relation"
              | none => .unsupported "free variable in runtime-kind Type relation"
            | _ => .noMatch
          -- src/subtype.c:subtype (DataType case): `Type{T}` is a subtype of a DataType
          -- other than `Type{..}` only when that is exactly `typeof(T)`, and never when
          -- `T` is a variable.
          else if m == w.wk.type_ then
            match qs with
            | [.ty (.var _)] => .noMatch
            | [p] =>
              let kind := match p with
                | .ty t => typeOf w #[] (.type_ t)
                | .val v => typeOf w #[] v
              match kind with
              | .ok k => if typeEgal [] k b then .matched env else .noMatch
              | .gap s => .unsupported s
              | _ => .unsupported "invalid kind of a Type parameter"
            | _ => .unsupported "Type with other than one parameter"
          else match superType w a with
            | .ok s => if s == a then .noMatch else matchType fuel w vars root [] false s b env
            | .gap s => .unsupported s
            | _ => .unsupported "invalid supertype relation"

  def matchParams (fuel : Nat) (w : World) (vars : List TVar) (root : JType)
      (actual pattern : List TParam) (env : MatchEnv) : MatchResult :=
    match fuel with
    | 0 => .unsupported "parameter matching depth exhausted"
    | fuel+1 => match actual,pattern with
      | [],[] => .matched env
      | p::ps,q::qs =>
        let r := if paramEgal [] p q then .matched env else match p,q with
          | _,.ty (.var i) => if vars.any (fun v => v.id == i) then bindParam fuel w root true i p env
                              else .unsupported "free invariant parameter"
          | .ty a,.ty b => matchType fuel w vars root [] true a b env
          | .val a,.val b => if egal a b then .matched env else .noMatch
          | _,_ => .noMatch
        r.andThen (matchParams fuel w vars root ps qs)
      | _,_ => .noMatch

  /-- src/subtype.c:subtype_tuple, subtype_tuple_varargs. A tuple type ending in an
  unbounded `Vararg` has instances of every longer length, so it fits only a pattern
  that ends in an unbounded `Vararg`, or in `Vararg{T, N}` whose `N` is not yet fixed
  and has full bounds (`N` then stands for every length). -/
  def matchTuple (fuel : Nat) (w : World) (vars : List TVar) (root : JType)
      (actual pattern : List TParam) (env : MatchEnv) : MatchResult :=
    match fuel with
    | 0 => .unsupported "tuple matching depth exhausted"
    | fuel+1 =>
      let any := JType.dt w.wk.any []
      let unbounded := match actual.getLast? with | some (.ty (.vararg _ none)) => true | _ => false
      match actual,pattern with
      | _,[.ty (.vararg elt count)] =>
        let r := match count with
          | none => .matched env
          | some (.ty (.var i)) =>
            if !unbounded then bindParam fuel w root true i (.val (intVal w actual.length)) env
            else match env.lookup i with
              | some (.val _,_) => .noMatch
              | some _ => .unsupported "unbounded Vararg against a bound Vararg length"
              | none => match vars.find? (·.id == i) with
                | some v =>
                  if v.lower == .bottom && v.upper == any && (freeType (outerVars root).2).count i == 1 &&
                      !vars.any (fun x => (freeType x.lower ++ freeType x.upper).contains i) then .matched env
                  else .unsupported "unbounded Vararg against a constrained Vararg length"
                | none => .unsupported "unbounded Vararg against a free Vararg length"
          | some (.val v) => if !unbounded && asNat v == some actual.length then .matched env else .noMatch
          | _ => .unsupported "non-value Vararg length"
        actual.foldl (fun r p => r.andThen (fun e => match p with
          | .ty (.vararg a none) => matchType fuel w vars root [] false (a.getD any) (elt.getD any) e
          | .ty a => matchType fuel w vars root [] false a (elt.getD any) e
          | _ => .unsupported "tuple parameter is not a type")) r
      | [],[] => .matched env
      | [.ty (.vararg _ none)],_ => .noMatch
      | .ty a::as,.ty b::bs =>
        (matchType fuel w vars root [] false a b env).andThen (matchTuple fuel w vars root as bs)
      | _,_ => .noMatch

  /-- src/subtype.c:forall_exists_equal on two tuple types: equal element by element. A
  pattern ending in `Vararg{T, N}` binds `N` to the other tuple's length; an unbounded
  `Vararg{T}` equals only another unbounded `Vararg` of an equal element type, never a
  tuple of fixed length. -/
  def matchTupleInvariant (fuel : Nat) (w : World) (vars : List TVar) (root : JType)
      (actual pattern : List TParam) (env : MatchEnv) : MatchResult :=
    match fuel with
    | 0 => .unsupported "tuple matching depth exhausted"
    | fuel+1 =>
      let isVararg := fun (p : TParam) => match p with | .ty (.vararg ..) => true | _ => false
      let any := JType.dt w.wk.any []
      match actual,pattern with
      | [],[] => .matched env
      | [.ty (.vararg a none)],[.ty (.vararg b none)] => matchType fuel w vars root [] true (a.getD any) (b.getD any) env
      | [.ty (.vararg ..)],[.ty (.vararg ..)] => .unsupported "invariant Vararg length relation"
      | _,[.ty (.vararg elt count)] =>
        if actual.any isVararg then .unsupported "invariant Vararg against a longer tuple"
        else
          let r := match count with
            | none => .noMatch
            | some (.ty (.var i)) => bindParam fuel w root true i (.val (intVal w actual.length)) env
            | some (.val v) => if asNat v == some actual.length then .matched env else .noMatch
            | _ => .unsupported "non-value Vararg length"
          actual.foldl (fun r p => r.andThen (fun e => match p with
            | .ty a => matchType fuel w vars root [] true a (elt.getD any) e
            | _ => .noMatch)) r
      | [.ty (.vararg _ none)],_ => .noMatch
      | [.ty (.vararg ..)],_ => .unsupported "invariant Vararg length relation"
      | .ty a::as,.ty b::bs =>
        (matchType fuel w vars root [] true a b env).andThen (matchTupleInvariant fuel w vars root as bs)
      | _,_ => .noMatch

  /-- src/subtype.c:subtype_unionall with the left type's variables `locals` universally
  quantified, against the same type name, whose parameters are invariant. A parameter
  that is a left variable `S` equals the pattern parameter for every instance of `S`:
  when `S`'s bounds pin it, as that bound; when the pattern parameter is a variable
  chosen after `S` (`late`) and used nowhere else, as `S` itself, if `S`'s bounds lie
  within the variable's; otherwise never, because `S` ranges over distinct types. -/
  def matchLeftQuantified (fuel : Nat) (w : World) (vars : List TVar) (root : JType)
      (late : List Nat) (locals : List TVar) (actual pattern : List TParam) (env : MatchEnv) : MatchResult :=
    match fuel with
    | 0 => .unsupported "parameter matching depth exhausted"
    | fuel+1 => match actual,pattern with
      | [],[] => .matched env
      | p::ps,q::qs =>
        let isLocal := fun i => locals.any (·.id == i)
        let r := if !(freeParam p).any isLocal then matchParams fuel w vars root [p] [q] env
          else match p with
          | .ty (.var i) => match locals.find? (·.id == i) with
            | some v =>
              let distinct : MatchResult := match subtype fuel w v.lower v.upper with
                | .matched .. => .noMatch
                | .noMatch => .unsupported "empty left variable range"
                | .unsupported s => .unsupported s
              if typeEgal [] v.lower v.upper then matchParams fuel w vars root [.ty v.lower] [q] env
              else match q with
              | .ty (.var j) => match vars.find? (·.id == j) with
                | some u =>
                  let reused := (env.lookup j).isSome ||
                    (freeType (outerVars root).2).count j != 1 ||
                    vars.any (fun x => (freeType x.lower ++ freeType x.upper).contains j)
                  if !late.contains j then distinct
                  else if reused then .unsupported "left variable against a reused pattern variable"
                  else if freeType u.lower != [] || freeType u.upper != [] then
                    .unsupported "left variable against a pattern variable with open bounds"
                  else (subtype fuel w u.lower v.lower).andThen (fun _ =>
                    (subtype fuel w v.upper u.upper).andThen (fun _ => .matched env))
                | none => .unsupported "free invariant parameter"
              | _ => if (freeParam q).isEmpty then distinct
                     else .unsupported "left variable against a pattern with variables"
            | none => .unsupported "left variable lookup"
          | _ => .unsupported "left variable nested in an invariant parameter"
        r.andThen (matchLeftQuantified fuel w vars root late locals ps qs)
      | _,_ => .noMatch
end

def relationFuel (w : World) : Nat := 64 + w.typenames.size * 4

/-- The type names a concrete argument type `a` is a subtype of, by the same
supertype steps `matchType` takes for a DataType pattern with another name: the
declared supertypes, and for `Type{T}` only `typeof(T)` and `Any`. `none` when a step
is not such a plain step; the full relation decides then. -/
def headChain (w : World) (a : JType) : Option (List Nat) :=
  let start := match a with
    | .dt .. => some a
    | _ => none
  start.bind (go (relationFuel w))
where
  go : Nat → JType → Option (List Nat)
    | 0, _ => none
    | fuel+1, a@(.dt m qs) =>
      if m == w.wk.any then some [m]
      else if m == w.wk.type_ then
        match qs with
        | [.ty (.var _)] => some [m, w.wk.any]
        | [.ty t] => match typeOf w #[] (.type_ t) with
          | .ok (.dt k _) => some [m, k, w.wk.any]
          | _ => none
        | _ => none
      else match superType w a with
        | .ok s => if s == a then some [m] else (go fuel s).map (m :: ·)
        | _ => none
    | _, _ => none

/-- src/typemap.c: like Julia's method-table index, rule out a signature cheaply
before the full subtype test. `false` only when `matchSignatureTypes` finds no
match: the arity does not fit, or a fixed tuple parameter names a DataType other
than `Any` that is not on the argument's supertype chain (`chains`, from
`headChain`). -/
def mayMatch (w : World) (sig : JType) (chains : List (Option (List Nat))) : Bool :=
  match (outerVars sig).2 with
  | .dt n ps => n != w.wk.tuple || go ps chains
  | _ => true
where
  go : List TParam → List (Option (List Nat)) → Bool
    | .ty (.vararg ..)::_, _ => true
    | [], [] => true
    | [], _::_ | _::_, [] => false
    | p::ps, c::cs =>
      (match p, c with
        | .ty (.dt n _), some chain => n == w.wk.any || chain.contains n
        | _, _ => true) && go ps cs

/-- A gap from the relation `a <: b`; running out of depth names the two types. -/
def relationGap (w : World) (s : String) (a b : JType) : Result α :=
  if s.endsWith "depth exhausted" then .gap s!"{s}: {typeLabel w 5 a} <: {typeLabel w 5 b}" else .gap s

/-- src/gf.c:jl_type_intersection_env_s on the dispatch types of the arguments.
Keep static parameters in where order. -/
def matchSignatureTypes (w : World) (sig : JType) (actual : List JType) : Result (Option (List Val)) := do
  let (vs,body) := outerVars sig
  let r := (matchType (relationFuel w) w vs sig [] false
    (.dt w.wk.tuple (actual.map TParam.ty)) body []).andThen (checkBounds (relationFuel w) w vs)
  match r with
  | .noMatch => pure none
  | .unsupported s => relationGap w s (.dt w.wk.tuple (actual.map TParam.ty)) sig
  | .matched env _ =>
    let ps := vs.map (fun v => match env.lookup v.id with
      | some (.ty t,_) => Val.type_ t
      | some (.val x,_) => x
      | none => Val.tvar v)
    pure (some ps)

def matchSignature (w : World) (heap : Heap) (sig : JType) (values : List Val) : Result (Option (List Val)) := do
  matchSignatureTypes w sig (← values.mapM (dispatchType w heap))

/-- src/builtins.c:jl_f_isa; src/subtype.c:jl_isa. -/
def isa (w : World) (heap : Heap) (v : Val) (t : JType) : Result Bool := do
  let a ← dispatchType w heap v
  match subtype (relationFuel w) w a t with
  | .matched _ _ => pure true
  | .noMatch => pure false
  | .unsupported s => .gap s

/-- src/builtins.c:jl_f_issubtype. Open left-hand types are not guessed. -/
def isSubtype (w : World) (a b : JType) : Result Bool :=
  if freeType a != [] then .gap "subtyping with free left TypeVars"
  else match subtype (relationFuel w) w a b with
    | .matched _ _ => .ok true
    | .noMatch => .ok false
    | .unsupported s => relationGap w s a b

mutual
  def flattenUnion (t : JType) : Result (List JType) :=
    match t with
    | .union ts => flattenUnions ts
    | .bottom => .ok []
    | .unionAll _ _ =>
      match (outerVars t).2 with
      | .union _ => .gap "UnionAll distribution during union normalization"
      | _ => .ok [t]
    | _ => .ok [t]
  termination_by structural t

  def flattenUnions (ts : List JType) : Result (List JType) :=
    match ts with
    | [] => .ok []
    | t::ts => do pure ((← flattenUnion t) ++ (← flattenUnions ts))
  termination_by structural ts
end

/-- src/builtins.c:jl_valid_type_param. Native layouts absent from the world
cannot be silently treated as isbits. `visiting` holds the types whose layout is being
computed: src/datatype.c:jl_compute_field_offsets stores a field of such a type (as in
`Base.ImmutableDict`'s `parent`) as a reference, so the type is not isbits. -/
def isBitsType (fuel : Nat) (w : World) (t : JType) (visiting : List JType := []) : Result Bool := do
  match fuel with
  | 0 => .gap "isbits type-layout depth exhausted"
  | fuel+1 =>
    if !(← isConcrete w t) || visiting.any (typeEgal [] t) then return false
    match t with
    | .dt n _ => match w.typenames[n]? with
      | none => .gap "missing isbits type declaration"
      | some d => match d.kind with
        | .primitive _ => pure true
        | .struct_ true | .abstract => pure false
        | .struct_ false => (← fieldTypes w t).allM (isBitsType fuel w · (t :: visiting))
        | .special =>
          if n == w.wk.tuple then (← fieldTypes w t).allM (isBitsType fuel w · (t :: visiting))
          else if [w.wk.string,w.wk.symbol,w.wk.module_,w.wk.dataType,w.wk.unionAll,
            w.wk.typeVar,w.wk.simpleVector,w.wk.genericMemory,w.wk.array].contains n then pure false
          else .gap "isbits layout of native type"
    | _ => pure false

def compareBytes : List UInt8 → List UInt8 → Ordering
  | [],[] => .eq
  | [],_::_ => .lt
  | _::_,[] => .gt
  | a::as,b::bs =>
    if a.toNat < b.toNat then .lt
    else if a.toNat > b.toNat then .gt
    else compareBytes as bs

def typeNameBytes (w : World) (n : Nat) : Result (List UInt8 × List UInt8) := do
  let d ← match w.typenames[n]? with | some d => pure d | none => .gap "missing type name during union sorting"
  let (owner,name) := d.name.toUTF8.data.toList.foldl
    (fun (previous,current) b => if b.toNat == 46 then (current,[]) else (previous,b::current))
    (([],[]) : List UInt8 × List UInt8)
  pure (owner.reverse,name.reverse)

/-- src/jltypes.c:union_sort_cmp. A zero-size bits layout is an immutable singleton. -/
def zeroBitsLayout (fuel : Nat) (w : World) (t : JType) : Result Bool := do
  match fuel with
  | 0 => .gap "union singleton-layout depth exhausted"
  | fuel+1 => match primitiveWidth w t with
    | some n => pure (n == 0)
    | none => (← fieldTypes w t).allM (zeroBitsLayout fuel w)

def unionRank (w : World) (t : JType) : Result Nat := do
  match t with
  | .dt _ _ =>
    if !(← isBitsType (relationFuel w) w t) then pure 2
    else if ← zeroBitsLayout (relationFuel w) w t then pure 0 else pure 1
  | .unionAll _ _ => pure 4
  | _ => .gap "unsupported union sorting component"

mutual
  /-- src/jltypes.c:datatype_name_cmp. Compare owner and type-name UTF-8 bytes,
  arity, then at most three datatype parameters. -/
  def datatypeNameCompare (fuel : Nat) (w : World) (a b : JType) : Result Ordering := do
    match fuel with
    | 0 => .gap "union type-name comparison depth exhausted"
    | fuel+1 => match a,b with
      | .dt n ps,.dt m qs =>
        let (ownerA,nameA) ← typeNameBytes w n
        let (ownerB,nameB) ← typeNameBytes w m
        let owner := compareBytes ownerA ownerB
        if owner != .eq then return owner
        let name := compareBytes nameA nameB
        if name != .eq then return name
        if ps.length < qs.length then return .lt
        if ps.length > qs.length then return .gt
        parameterNameCompare fuel w (ps.take 3) (qs.take 3)
      | .dt _ _,_ => pure .lt
      | _,.dt _ _ => pure .gt
      | _,_ => pure .eq

  def parameterNameCompare (fuel : Nat) (w : World) (ps qs : List TParam) : Result Ordering := do
    match fuel with
    | 0 => .gap "union parameter comparison depth exhausted"
    | fuel+1 => match ps,qs with
      | p::ps,q::qs =>
        let order ← if paramEgal [] p q then pure Ordering.eq else
          match p,q with
          | .ty a,.ty b => match a,b with
            | .dt _ _,.dt _ _ => datatypeNameCompare fuel w a b
            | .unionAll _ _,.unionAll _ _ => datatypeNameCompare fuel w (outerVars a).2 (outerVars b).2
            | _,_ => pure .eq
          | .val _,.val _ => .gap "union ordering of unequal value parameters"
          | _,_ => pure .eq
        if order == .eq then parameterNameCompare fuel w ps qs else pure order
      | _,_ => pure .eq
end

/-- src/jltypes.c:union_sort_cmp: singletons, then other isbits DataTypes, then other
DataTypes, then UnionAlls. -/
def unionCompare (w : World) (a b : JType) : Result Ordering := do
  let rankA ← unionRank w a
  let rankB ← unionRank w b
  if rankA < rankB then return .lt
  if rankA > rankB then return .gt
  if rankA <= 2 then return ← datatypeNameCompare (relationFuel w) w a b
  datatypeNameCompare (relationFuel w) w (outerVars a).2 (outerVars b).2

def insertUnionMember (w : World) (t : JType) : List JType → Result (List JType)
  | [] => .ok [t]
  | u::us => do
    if (← unionCompare w t u) == .lt then pure (t::u::us)
    else pure (u::(← insertUnionMember w t us))

/-- src/jltypes.c:jl_type_union. Flatten, remove bottom, duplicates and subtypes,
then apply Julia's stable insertion order. Unknown layouts remain explicit gaps. -/
def normalizeUnion (w : World) (ts : List JType) : Result JType := do
  let flat ← flattenUnions ts
  let kept ← flat.foldlM (fun acc t => do
    let covered ← acc.anyM (fun s => isSubtype w t s)
    if covered then pure acc
    else
      let rest ← acc.filterM (fun s => do pure (!(← isSubtype w s t)))
      pure (rest ++ [t])) []
  match kept with
  | [] => pure .bottom
  | [t] => pure t
  | _ =>
    let ordered ← kept.foldlM (fun sorted t => insertUnionMember w t sorted) []
    pure (.union ordered)

def validValueParameter (fuel : Nat) (w : World) (v : Val) : Result Bool :=
  match fuel with
  | 0 => .gap "nested value parameter depth exhausted"
  | fuel+1 => match v with
    | .sym _ => .ok true
    | .struct_ (.dt n _) fs =>
      if n == w.wk.tuple then
        fs.allM (fun x => match x with
          | .type_ _ | .tvar _ | .module_ _ => .ok false
          | _ => validValueParameter fuel w x)
      else do isBitsType fuel w (← typeOf w #[] v)
    | _ => do isBitsType fuel w (← typeOf w #[] v)

/-- src/jltypes.c:jl_wrap_vararg. Lengths are Int64, TypeVars, or the union
forms accepted by Julia's runtime; negative lengths throw an ErrorException. -/
def makeVararg (w : World) (elt : JType) (count : Option TParam) : Result Val := do
  match count with
  | none => pure ()
  | some (.ty (.var _)) | some (.ty (.union _)) => pure ()
  | some (.ty (.unionAll _ _)) => return ← .gap "UnionAll Vararg length validation"
  | some (.val (.bits (.dt n []) 64 b)) =>
    if n != w.wk.int64 then return ← typeError w "Vararg" (.dt w.wk.int64 []) (.bits (.dt n []) 64 b) "count"
    if b.toInt < 0 then return ← errorResult w ("Vararg length is negative: " ++ toString b.toInt)
  | some p =>
    let v := match p with | .ty t => Val.type_ t | .val v => v
    return ← typeError w "Vararg" (.dt w.wk.int64 []) v "count"
  pure (.type_ (.vararg (some elt) count))

/-- src/jltypes.c:jl_apply_tuple_type_v_, inst_datatype_inner. A final fixed
Vararg expands into individual tuple fields. -/
def normalizeTupleParams (w : World) (ps : List TParam) : Result (List TParam) :=
  match ps with
  | [] => .ok []
  | [.ty (.vararg elt count)] =>
    let t := elt.getD (.dt w.wk.any [])
    match count with
    | none => .ok (if t == .bottom then [] else [.ty (.vararg (some t) none)])
    | some (.val (.bits (.dt n []) 64 b)) =>
      if n != w.wk.int64 || b.toInt < 0 then .gap "invalid imported Vararg count"
      else if b.toNat != 0 && freeType t != [] then .ok [.ty (.vararg (some t) count)]
      else if b.toNat != 0 && t == .bottom then errorResult w "Tuple field type cannot be Union{}"
      else .ok (List.replicate b.toNat (.ty t))
    | _ => .ok [.ty (.vararg (some t) count)]
  | .ty (.vararg elt count)::_ =>
    typeArgError w "Tuple" (.type_ (.vararg elt count)) "non-final parameter"
  | .ty .bottom::_ => errorResult w "Tuple field type cannot be Union{}"
  | p::ps => do pure (p::(← normalizeTupleParams w ps))

/-- src/jltypes.c:inst_datatype_inner: substitution reconstructs nested types,
normalizing fixed Varargs in every tuple it instantiates. A fixed nonzero Vararg
whose element still has free TypeVars stays unexpanded. -/
def normalizeInstantiatedTuples (fuel : Nat) (w : World) (t : JType) : Result JType := do
  match fuel with
  | 0 => .gap "tuple instantiation depth exhausted"
  | fuel+1 =>
    let param : TParam → Result TParam := fun p => match p with
      | .ty t => do pure (TParam.ty (← normalizeInstantiatedTuples fuel w t))
      | .val v => pure (.val v)
    match t with
    | .dt n ps =>
      let ps ← ps.mapM param
      let ps ← if n == w.wk.tuple then normalizeTupleParams w ps else pure ps
      pure (.dt n ps)
    | .union ts => do pure (.union (← ts.mapM (normalizeInstantiatedTuples fuel w)))
    | .unionAll v b =>
      let lower ← normalizeInstantiatedTuples fuel w v.lower
      let upper ← normalizeInstantiatedTuples fuel w v.upper
      pure (.unionAll (.mk v.id v.name lower upper) (← normalizeInstantiatedTuples fuel w b))
    | .vararg elt count =>
      pure (.vararg (← elt.mapM (normalizeInstantiatedTuples fuel w)) (← count.mapM param))
    | .var _ | .bottom => pure t

mutual
  /-- src/jltypes.c:jl_apply_type uses the bits of value parameters to intern
  a type. Resolve pointer identity here, before type equality, hashing or
  dispatch can inspect a parameter, including one inside an isbits struct. -/
  def parameterNeedsAddress (w : World) (v : Val) : Bool :=
    match v with
    | .bits t _ b => isPointerType w t && isAddress b.toNat
    | .struct_ _ fields => parametersNeedAddress w fields
    | _ => false
  termination_by structural v

  def parametersNeedAddress (w : World) (vs : List Val) : Bool :=
    match vs with
    | [] => false
    | v :: rest => parameterNeedsAddress w v || parametersNeedAddress w rest
  termination_by structural vs
end

/-- src/builtins.c:jl_f_apply_type; src/jltypes.c:jl_apply_type.
Only valid Julia type parameters enter the substitution. -/
def applyType (w : World) (head : JType) (args : List Val) (cfg : Config := {}) : Result Val := do
  if cfg.addressChoice.isNone && parametersNeedAddress w args then return ← .gap addressChoiceGap
  let tupleHead := head == .dt w.wk.tuple [.ty (.vararg (some (.dt w.wk.any [])) none)]
  let ps : List TParam ← args.mapM (fun v => match v with
    | .type_ (.vararg t n) =>
      if tupleHead then pure (.ty (.vararg t n))
      else typeArgError w "Type" v "parameter"
    | .type_ t => pure (TParam.ty t)
    | .tvar v => pure (.ty (.var v.id))
    | .module_ _ => pure (.val v)
    | _ => do
      if ← validValueParameter (relationFuel w) w v then pure (.val v)
      else typeArgError w "Type" v "parameter")
  if head == .dt w.wk.union [] then
    let ts ← ps.mapM (fun p => match p with | .ty t => pure t | .val v => typeArgError w "Union" v)
    return .type_ (← normalizeUnion w ts)
  if tupleHead then
    let ts ← ps.mapM (fun p => match p with
      | .ty t => pure (TParam.ty t)
      | .val v => typeArgError w "Tuple" v "parameter")
    return .type_ (.dt w.wk.tuple (← normalizeTupleParams w ts))
  match head with
  | .vararg none none =>
    match ps with
    | [.ty t] => return ← makeVararg w t none
    | [.ty t,n] => return ← makeVararg w t (some n)
    | [.val _] | [.val _,_] => return ← .gap "non-type Vararg element"
    | _ => return ← errorResult w "invalid Vararg parameters"
  | .vararg (some t) none =>
    match ps with
    | [n] => return ← makeVararg w t (some n)
    | _ => return ← errorResult w "invalid Vararg parameters"
  | _ => pure ()
  let (vs,body) := outerVars head
  if ps.length > vs.length then errorResult w "too many parameters for type"
  else
    let env := parameterEnv vs ps
    let _ ← (vs.zip args).mapM (fun (v,x) =>
      match checkBounds (relationFuel w) w [v] (env.map (fun (i,p) => (i,(p,true)))) with
      | .unsupported s => Result.gap s
      | .noMatch => do
        let name := match body with
          | .dt n _ => (Option.map TypeNameDef.name (w.typenames[n]?)).getD "Type"
          | _ => "Type"
        let sym ← symbolId w (shortTypeName name)
        if substVar env v != v then return ← .gap "fresh TypeVar identity in bound exception"
        raise w w.wk.typeError [.sym sym,stringVal ((w.symbols[v.name]?).getD ""),
          .tvar v,x]
      | .matched _ _ => Result.ok ())
    let t ← normalizeInstantiatedTuples (relationFuel w) w (substType env body)
    let remaining := vs.drop ps.length
    if remaining.any (fun v => substVar env v != v) then .gap "fresh TypeVar identity in partial type application"
    else pure (.type_ (remaining.foldr (fun v b => .unionAll v b) t))

end J2L
