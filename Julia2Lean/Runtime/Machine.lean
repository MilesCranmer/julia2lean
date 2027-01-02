import Julia2Lean.Runtime.Builtins
import Julia2Lean.Runtime.IdSet

namespace J2L

structure Handler where
  catchDest : Nat
  savedScope : Val

/-- src/builtins.c:jl_f__apply_iterate for an argument `x` that Julia splats by
calling `iterate`: code that calls `iterate(x)`, then `iterate(x, next[2])` until the
result is `nothing`, collecting each `next[1]`, and then splats `pre` (the arguments
already splatted, as a tuple), the collected values and the remaining arguments into
`f`. Slot 1 holds the collected tuple and slot 2 the last `iterate` result. -/
def splatCode (w : World) (iterate f pre x : Val) (rest : List Val) : CodeInfo :=
  let b := fun op => Arg.lit (.builtin op)
  let code : List Stmt := [
    .assign 1 (.call (b .tuple) []),
    .assign 2 (.call (.lit iterate) [.lit x]),
    .eval (.call (b .«===») [.slot 2, .lit (nothingVal w)]),
    .gotoIfNot (.ssa 3) 6,
    .goto 12,
    .eval (.call (b .getfield) [.slot 2, .lit (intVal w 1)]),
    .eval (.call (b .getfield) [.slot 2, .lit (intVal w 2)]),
    .eval (.call (b .tuple) [.ssa 6]),
    .assign 1 (.call (b ._apply_iterate) [.lit iterate, b .tuple, .slot 1, .ssa 8]),
    .assign 2 (.call (.lit iterate) [.lit x, .ssa 7]),
    .goto 3,
    .eval (.call (b ._apply_iterate) ([.lit iterate, .lit f, .lit pre, .slot 1] ++ rest.map Arg.lit)),
    .ret (.ssa 12)]
  { code := IdMap.ofList code, inbounds := #[], slotNames := #[0, 0], propagateInbounds := false }

/-- Short fixed lowered code shared by `modifyfield!`, `memoryrefmodify!`,
`modifyglobal!` and `atomic_pointermodify`, whichever `form` is: call `op(old, rhs)`,
store the new value and build `Pair{ft, ft}(old, new)`. Slots hold `op`, `old`, `rhs`
and the `n` values of `ModifyPlan.place`. -/
def modifyCode (form : Builtin) (n : Nat) (pairTy : JType) : CodeInfo :=
  let place := (List.range n).map fun i => Arg.slot (4 + i)
  let code : List Stmt := [
    .eval (.call (.slot 1) [.slot 2, .slot 3]),
    .eval (.call (.lit (.builtin .modifyStore)) (.lit (.builtin form) :: .slot 2 :: .ssa 1 :: place)),
    .eval (.new_ (.lit (.type_ pairTy)) [.slot 2, .ssa 1]),
    .ret (.ssa 3)]
  { code := IdMap.ofList code, inbounds := #[], slotNames := #[], propagateInbounds := false }

/-- Where a frame's code comes from: the method's lowered body, the staged code at
index `k` of a `@generated` method, splatting code (`splatCode`), or modify code
(`modifyCode`). -/
inductive FrameCode where
  | method
  | staged (k : Nat)
  | splat (iterate f pre x : Val) (rest : List Val)
  | modify (form : Builtin) (n : Nat) (pairTy : JType)
  deriving Inhabited

/-- The code a frame of method `method` runs. -/
def frameCode (w : World) (method : Nat) : FrameCode -> Option CodeInfo
  | .method => (w.methods[method]?).bind (·.body)
  | .staged k => (w.methods[method]?).bind fun m => (m.staged[k]?).map (·.2)
  | .splat iterate f pre x rest => some (splatCode w iterate f pre x rest)
  | .modify form n pairTy => some (modifyCode form n pairTy)

structure Frame where
  method : Nat
  /-- `frameCode` of `method` and `code`, kept here so each step reads it directly. -/
  body : CodeInfo
  code : FrameCode := .method
  pc : Nat := 1
  /-- SSA value `i` is `ssa[i-1]`; slot `i` is `slots[i-1]`. A missing key is undefined. -/
  ssa : IdMap Val
  slots : IdMap Val
  staticParams : Array Val
  handlers : List Handler := []
  resultSlot : Option Nat := none

inductive Control where
  | running
  | call (f : Val) (args : List Val)
  | returning (value : Val)
  | unwinding (exception : Val)
  | finished (outcome : Outcome)

/-- How many results so far were ones that Julia leaves open: the numbers of the next choices. -/
structure ChoiceCount where
  /-- Calls of `muladd` and `memcmp`. -/
  calls : Nat := 0
  /-- Floating-point operations that can return a NaN (`Builtin.choosesNaN`), whatever they returned. -/
  nans : Nat := 0
  deriving Inhabited

/-- The count after a call of the builtin `op`. -/
def ChoiceCount.next (n : ChoiceCount) (op : Builtin) : ChoiceCount :=
  { calls := if op == .muladd_float then n.calls + 1 else n.calls
    nans := if op.choosesNaN then n.nans + 1 else n.nans }

structure State where
  world : World
  config : Config
  heap : Heap := #[]
  frames : List Frame := []
  exceptions : List Val := []
  scope : Val
  control : Control
  choiceCount : ChoiceCount := {}
  /-- The id the next TypeVar the run creates gets (`World.nextTVar` at the start). -/
  nextTVar : Nat
  /-- The binding objects this run created (`cFunction`): global id and heap address. -/
  bindings : List (Nat × Nat) := []

/-- Where a state is: the method id and program counter of each frame, innermost first. -/
def State.site (s : State) : List (Nat × Nat) := s.frames.map fun fr => (fr.method, fr.pc)

/-- src/interpreter.c:eval_value. Julia's slots and SSA operands are one-based. -/
def evalArg (w : World) (fr : Frame) : Arg → Result Val
  | .lit v => .ok v
  | .untranslated reason => .gap reason
  | .global_ g => getGlobal w g
  | .ssa i =>
    match fr.ssa[i-1]? with
    | some v => if i == 0 then .gap "zero SSA index" else .ok v
    | none => .gap "undefined SSA operand in lowered IR"
  | .slot i =>
    if i == 0 then .gap "zero slot index"
    else match fr.slots[i-1]? with
    | some v => .ok v
    | none => match fr.body.slotNames[i-1]? with
      | some name => do undefVar w name (.sym (← symbolId w "local"))
      | none => .gap "missing slot name"

/-- src/interpreter.c:eval_body. Completing an expression stores its SSA result
and, for an assignment, its destination slot before advancing the program counter. -/
def Frame.store (fr : Frame) (v : Val) : Frame :=
  { fr with
    ssa := fr.ssa.insert (fr.pc-1) v
    slots := match fr.resultSlot with
      | some i => fr.slots.insert (i-1) v
      | none => fr.slots
    pc := fr.pc+1
    resultSlot := none }

/-- src/gf.c:jl_method_table_for. Constructor buckets also include generic Type methods. -/
def typeHead (w : World) : JType → Option Nat
  | .dt n _ => some n
  | .unionAll _ b => typeHead w b
  | _ => none

/-- The methods of the callee's bucket. A missing bucket means the translator did not
export the table for that type name, so its method set is unknown and the call is a gap;
an exported bucket is complete, even when empty. -/
def candidateMethods (w : World) (heap : Heap) (f : Val) : Result (List Nat) :=
  match f with
  | .type_ t =>
    let general := w.table[BucketKey.ctorAny.index]?
    match typeHead w t with
    | some n => match w.table[(BucketKey.ctor n).index]? with
      | some fixed => .ok (fixed ++ general.getD [])
      | none => .gap "missing constructor method bucket"
    | none => match general with
      | some ids => .ok ids
      | none => .gap "missing constructor method bucket"
  | _ => do
    let t ← typeOf w heap f
    match typeHead w t with
    | none => .gap "callee has no method-table type name"
    | some n => match w.table[(BucketKey.fn n).index]? with
      | some ids => pure ids
      | none => .gap "missing callable method bucket"

/-- src/gf.c:ml_matches with `lim = 1` on the argument types `actual`, callee first:
among the methods `ids` visible in this world whose signature matches, the one more
specific than every other, with its static parameters; `none` when there is no match or
no unique most specific one. -/
def mostSpecific (w : World) (ids : List Nat) (actual : List JType) : Result (Option (Nat × List Val)) := do
  let chains := actual.map (headChain w)
  let applicable ← ids.foldlM (fun acc id => do
    let m ← match w.methods[id]? with | some m => pure m | none => .gap "missing method declaration"
    if m.minWorld > w.age || m.maxWorld < w.age || !mayMatch w m.sig chains then pure acc
    else match ← matchSignatureTypes w m.sig actual with
      | some params => pure ((id,params)::acc)
      | none => pure acc) []
  let winners := applicable.filter (fun (id,_) =>
    match w.methods[id]? with
    | none => false
    | some m => applicable.all (fun (other,_) => id == other || m.moreSpecificThan.contains other))
  match winners with
  | [entry] => pure (some entry)
  | _ => pure none

/-- src/gf.c:jl_mt_assoc_by_type. Complete exported buckets prevent accidental
success through omitted competitors. Ambiguity is a Julia MethodError. -/
def dispatch (w : World) (heap : Heap) (f : Val) (args : List Val) : Result (Nat × List Val) := do
  let actual ← (f::args).mapM (dispatchType w heap)
  match ← mostSpecific w (← candidateMethods w heap f) actual with
  | some entry => pure entry
  | none => methodError w heap f args

/-- src/builtins.c:jl_f_invoke with a tuple type `T`; src/gf.c:jl_gf_invoke and
jl_gf_invoke_by_method. The arguments must be an instance of `T`; the method is the
most specific one for `Tuple{typeof(f), T...}`, and its static parameters come from the
actual argument types. No such method throws `MethodError(f, T, world)`. -/
def invokeDispatch (w : World) (heap : Heap) (f T : Val) (args : List Val) : Result (Nat × List Val) := do
  if containsAddress T then return ← .gap addressChoiceGap
  let tt ← match T with
    | .type_ t => pure t
    | _ => .gap "invoke with a Method or CodeInstance"
  let params ← match tt with
    | .dt n ps =>
      if n != w.wk.tuple then .gap "invoke with a non-tuple signature type"
      else ps.mapM fun p => match p with
        | .ty (.vararg ..) => .gap "invoke with a Vararg signature type"
        | .ty t => pure t
        | _ => .gap "invoke signature parameter is not a type"
    | _ => .gap "invoke with a quantified or non-tuple signature type"
  -- src/subtype.c:jl_tuple_isa tests each argument value, as `matchSignature` does.
  if (← matchSignature w heap tt args).isNone then
    return ← typeError w "invoke: argument type error" tt (← tupleVal w heap args)
  match ← mostSpecific w (← candidateMethods w heap f) ((← dispatchType w heap f) :: params) with
  | some (id, _) =>
    let m ← match w.methods[id]? with | some m => pure m | none => .gap "missing method declaration"
    match ← matchSignature w heap m.sig (f::args) with
    | some sparams => pure (id, sparams)
    | none => .gap "invoked method does not match the argument values"
  | none => raise w w.wk.methodError [f, T, uintVal w w.age]

/-- Compiler/src/typeinfer.jl:return_type(f, t::DataType) runs Julia's inference on
`Tuple{Core.Typeof(f), t.parameters...}` in the current world, and compiled code folds
the call at compile time (`return_type_tfunc`). The model does not run inference: it
returns the result the translator recorded for that signature (`World.returnTypes`), and
a signature without one is a gap. -/
def inferredReturnType (w : World) (heap : Heap) (args : List Val) : Result Val := do
  match args with
  | [f, .type_ (.dt n ps)] =>
    if n != w.wk.tuple then return ← .gap "return_type of a non-tuple type"
    let sig := JType.dt w.wk.tuple (.ty (← dispatchType w heap f) :: ps)
    match w.returnTypes.find? (fun (s, _) => typeEgal [] s sig) with
    | some (_, r) => pure (.type_ r)
    | none => .gap ("return_type of " ++ typeLabel w 5 sig ++ " without a recorded inference result")
  | _ => .gap "return_type of a value that is not a tuple DataType"

/-- Look up the body staged for the actual dispatch types, including `f`
(src/method.c:jl_code_for_staged). For `if @generated`, Julia may instead
compile the ordinary branch. The two branches must agree, and generators
must not observe mutable global state (doc/src/manual/metaprogramming.md). -/
def stagedIndex (w : World) (heap : Heap) (m : MethodDef) (f : Val) (args : List Val) : Result FrameCode := do
  if m.staged.isEmpty then return .method
  let key : JType := .dt w.wk.tuple ((← (f::args).mapM (dispatchType w heap)).map TParam.ty)
  match m.staged.findIdx? (fun (t, _) => typeEgal [] t key) with
  | some k => pure (.staged k)
  | none => .gap ("no staged code for generated method " ++ m.name ++ " at " ++ typeLabel w 4 key)

/-- src/interpreter.c:jl_fptr_interpret_call. The vararg slot holds a real tuple. -/
def makeFrame (w : World) (heap : Heap) (id : Nat) (f : Val) (args params : List Val) : Result Frame := do
  let m ← match w.methods[id]? with | some m => pure m | none => .gap "missing selected method"
  let code ← stagedIndex w heap m f args
  let body ← match frameCode w id code with | some b => pure b | none => .gap ("untranslated method body: " ++ m.name)
  let values ← if m.isva then do
      if m.nargs < 2 || args.length+2 < m.nargs then .gap "invalid vararg method arity"
      else
        let tail ← tupleVal w heap (args.drop (m.nargs-2))
        pure (f :: args.take (m.nargs-2) ++ [tail])
    else if args.length+1 == m.nargs then pure (f::args)
    else .gap "invalid fixed method arity"
  if values.length > body.slotNames.size then .gap "method has fewer slots than arguments"
  else pure {
    method := id
    body := body
    code := code
    ssa := .empty
    slots := IdMap.ofList values
    staticParams := params.toArray }

/-- A `ccall`'s declared return type with the frame's static parameters substituted for
the method's `TypeVar`s, which src/method.c leaves in it. -/
def foreignReturnType (w : World) (fr : Frame) (ret : JType) : JType :=
  if (freeType ret).isEmpty then ret
  else match w.methods[fr.method]? with
    | some m =>
      let env := ((outerVars m.sig).1.zip fr.staticParams.toList).filterMap fun (v, p) => match p with
        | .tvar _ => none
        | .type_ t => some (v.id, TParam.ty t)
        | x => some (v.id, TParam.val x)
      substType env ret
    | none => ret

/-- A frame running `splatCode`; it keeps the calling method's id. -/
def iterateFrame (w : World) (method : Nat) (iterate f pre x : Val) (rest : List Val) : Frame :=
  { method
    body := splatCode w iterate f pre x rest
    code := .splat iterate f pre x rest
    ssa := .empty
    slots := .empty
    staticParams := #[] }

/-- A frame running `modifyCode`; it keeps the calling method's id. -/
def modifyFrame (method : Nat) (p : ModifyPlan) : Frame :=
  { method
    body := modifyCode p.form p.place.length p.pairTy
    code := .modify p.form p.place.length p.pairTy
    ssa := .empty
    slots := IdMap.ofList (p.op :: p.old :: p.rhs :: p.place)
    staticParams := #[] }

/-- src/datatype.c:jl_new_structv. Check arity and every initialized field type
before allocating, preserving heap aliases for mutable instances. -/
def newStruct (w : World) (heap : Heap) (cfg : Config) (ty : Val) (args : List Val) : Result (Val × Heap) := do
  let t ← match ty with | .type_ t => pure t | _ => typeError w "new" (.dt w.wk.dataType []) ty
  let n ← match t with | .dt n _ => pure n | _ => typeError w "new" (.dt w.wk.dataType []) ty
  let d ← match w.typenames[n]? with | some d => pure d | none => .gap "missing allocation type"
  if !(← isConcrete w t) then return ← typeError w "new" (.dt w.wk.dataType []) ty
  let fs ← fieldTypes w t
  -- `nf - n_uninitialized > na || na > nf`, with `nf` the DataType's field count (a
  -- `NamedTuple`'s comes from its parameters, not its type name).
  let uninitialized := d.fieldNames.length - d.nInitialized
  if args.length + uninitialized < fs.length || args.length > fs.length then
    return ← errorResult w "invalid struct allocation"
  let _ ← (args.zip fs).mapM (fun (v,ft) => do
    if ← isa w heap v ft then pure () else typeError w "new" ft v)
  let unset := (fs.drop args.length).zipIdx args.length
  match d.kind with
  | .struct_ true =>
    -- Immutable composites carry their fields by value. Only a heap store
    -- needs to rule out symbolic words hidden inside those fields.
    if containAddresses args then return ← .gap addressChoiceGap
    let fields := (args.map some ++ unset.map fun _ => none).toArray
    pure (.obj heap.size,heap.push { ty := t, fields := fields })
  | .struct_ false =>
    -- A struct value holds its defined prefix (`definedPrefix`).
    let trailing ← unset.mapM fun (ft, k) => uninitializedField (relationFuel w) w cfg heap.size k ft
    match definedPrefix trailing with
    | some fields => pure (.struct_ t (args ++ fields),heap)
    | none => .gap "undefined reference field before a defined field"
  | _ => .gap "new allocation of a native or primitive type"

/-- src/interpreter.c:eval_value. All operand effects happen before the expression. -/
def evalRhs (s : State) (fr : Frame) : Rhs → Result BuiltinAction
  | .arg a => do pure (.value (← evalArg s.world fr a) s.heap)
  | .call f as => do pure (.call (← evalArg s.world fr f) (← as.mapM (evalArg s.world fr)) s.heap)
  | .new_ t as => do
    let (v,h) ← newStruct s.world s.heap s.config (← evalArg s.world fr t) (← as.mapM (evalArg s.world fr))
    pure (.value v h)
  | .splatnew t a => do
    let ty ← evalArg s.world fr t
    let v ← evalArg s.world fr a
    let fields ← match v with
      | .struct_ (.dt n _) fs => if n == s.world.wk.tuple then pure fs else typeError s.world "new" (.dt s.world.wk.tuple []) v
      | _ => typeError s.world "new" (.dt s.world.wk.tuple []) v
    let (v,h) ← newStruct s.world s.heap s.config ty fields
    pure (.value v h)
  | .staticParam i => do
    match fr.staticParams[i-1]? with
    | some (.tvar v) => undefVar s.world v.name (.sym (← symbolId s.world "static_parameter"))
    | some v => if i == 0 then .gap "zero static-parameter index" else pure (.value v s.heap)
    | none => errorResult s.world "could not determine static parameter value"
  | .theException => match s.exceptions with
    | e::_ => .ok (.value e s.heap)
    | [] => .ok (.value (nothingVal s.world) s.heap)
  | .isdefinedSlot i => .ok (.value (boolVal s.world ((fr.slots[i-1]?).isSome && i != 0)) s.heap)
  -- src/interpreter.c: an unbound static parameter (a `TypeVar` here) is undefined.
  | .isdefinedStaticParam i => match fr.staticParams[i-1]? with
    | some (.tvar _) => .ok (.value (boolVal s.world false) s.heap)
    | some _ => if i == 0 then .gap "zero static-parameter index" else .ok (.value (boolVal s.world true) s.heap)
    | none => errorResult s.world "could not determine static parameter value"
  | .isdefinedGlobal g => match s.world.globals[g]? with
    | some d =>
      if d.value.isSome || (writtenGlobal? s.world s.heap s.bindings g).isSome then
        .ok (.value (boolVal s.world true) s.heap)
      else .gap "unexported global definedness"
    | none => .gap "missing global definedness"
  | .boundscheck _ => .ok (.value (boolVal s.world (!s.config.elideBounds)) s.heap)
  | .gcPreserveBegin _ | .gcPreserveEnd _ => .ok (.value (nothingVal s.world) s.heap)
  | .foreigncall name _ ret as => do
    let args ← as.mapM (evalArg s.world fr)
    if s.config.localOnly && !(freeType ret).isEmpty && containObjects fr.staticParams.toList then
      return ← .gap objectParameterGap
    let (v,h,b) ← cFunctionWithIdSet s.world s.heap s.bindings s.config name (foreignReturnType s.world fr ret) args
    pure (.foreign (foreignResult s.config.memcmpSizes s.choiceCount.calls name v) h b)
  | .copyast a => do
    let arg ← evalArg s.world fr a
    if LocalOp.copyast.unsupported && s.config.localOnly then return ← .gap "nonlocal copyast"
    if containsAddress arg then return ← .gap addressChoiceGap
    let (v,h) ← copyAst s.world s.config (s.heap.size + 1) s.heap arg
    pure (.value v h)
  | .other head => .gap ("lowered expression: " ++ head)

def State.throw (s : State) (e : Val) : State :=
  { s with exceptions := e::s.exceptions, control := .unwinding e }

def State.failure (s : State) (r : Result α) : State :=
  match r with
  | .ok _ => { s with control := .finished (.gap "internal result handling error") }
  | .thrown e => s.throw e
  | .gap m => { s with control := .finished (.gap m) }
  | .ub m => { s with control := .finished (.ub m) }

def completeAction (s : State) (a : BuiltinAction) : State :=
  match a with
  | .value v h => { s with heap := h, control := .returning v }
  | .call f as h => { s with heap := h, control := .call f as }
  | .foreign v h b => { s with heap := h, bindings := b, control := .returning v }

/-- Go on from `s` with the result of a statement. -/
def State.complete (s : State) (r : Result BuiltinAction) : State :=
  match r with
  | .ok a => completeAction s a
  | .thrown e => s.throw e
  | .gap m => { s with control := .finished (.gap m) }
  | .ub m => { s with control := .finished (.ub m) }

def stepWorldCall (s : State) (world f : Val) (args : List Val) : State :=
  match world with
  | .bits (.dt n []) 64 b =>
    if n != s.world.wk.uint64 then s.failure (typeError (α := Unit) s.world "invoke_in_world" (.dt s.world.wk.uint64 []) world)
    else if b.toNat < s.world.age then s.failure (Result.gap "invoke_in_world in an older world" : Result Unit)
    else { s with control := .call f args }
  | _ => s.failure (if containsAddress world then .gap addressChoiceGap else
      typeError (α := Unit) s.world "invoke_in_world" (.dt s.world.wk.uint64 []) world)

def stepModify (s : State) (op : Builtin) (args : List Val) : State :=
  let plan : Result ModifyPlan :=
    if (LocalOp.builtin op).unsupported && s.config.localOnly then .gap ("nonlocal builtin: " ++ op.name)
    else if containAddresses args then .gap addressChoiceGap
    else match op, args with
      | .«modifyfield!», [v, k, f, x] => prepModifyField s.world s.heap s.bindings s.config v k f x
      | .«modifyfield!», [v, k, f, x, o] => prepModifyField s.world s.heap s.bindings s.config v k f x (some o)
      | .«memoryrefmodify!», [r, f, x, o, b] => prepMemoryRefModify s.world s.heap s.bindings s.config r f x o b
      | .«modifyglobal!», [m, k, f, x] => prepModifyGlobal s.world s.heap s.bindings s.config m k f x
      | .«modifyglobal!», [m, k, f, x, o] => prepModifyGlobal s.world s.heap s.bindings s.config m k f x (some o)
      | .atomic_pointermodify, [p, f, x, o] => prepAtomicPointerModify s.world s.heap s.bindings s.config p f x o
      | _, _ => .gap ("unmodelled intrinsic or arity: " ++ op.name)
  match plan with
  | .ok p =>
    let caller := (s.frames.head?.map (·.method)).getD 0
    { s with heap := p.heap, bindings := p.bindings, frames := modifyFrame caller p :: s.frames, control := .running }
  | r => s.failure r

def stepGlobal (s : State) (op : Builtin) (args : List Val) : State :=
  let res : Result (BuiltinAction × List (Nat × Nat)) :=
    if (LocalOp.builtin op).unsupported && s.config.localOnly then .gap ("nonlocal builtin: " ++ op.name)
    else if containAddresses args then .gap addressChoiceGap
    else match op, args with
      | .«setglobal!», [m, k, x] => do pure (← setGlobal s.world s.heap s.bindings s.config m k x, s.bindings)
      | .«setglobal!», [m, k, x, o] => do pure (← setGlobal s.world s.heap s.bindings s.config m k x (some o), s.bindings)
      | .«swapglobal!», [m, k, x] => swapGlobal s.world s.heap s.bindings s.config m k x
      | .«swapglobal!», [m, k, x, o] => swapGlobal s.world s.heap s.bindings s.config m k x (some o)
      | .«replaceglobal!», [m, k, e, x] => do pure (← replaceGlobal s.world s.heap s.bindings s.config m k e x, s.bindings)
      | .«replaceglobal!», [m, k, e, x, o] => do pure (← replaceGlobal s.world s.heap s.bindings s.config m k e x (some o), s.bindings)
      | .«replaceglobal!», [m, k, e, x, o, f] => do pure (← replaceGlobal s.world s.heap s.bindings s.config m k e x (some o) (some f), s.bindings)
      | .«setglobalonce!», [m, k, x] => do pure (← setGlobalOnce s.world s.heap s.bindings s.config m k x, s.bindings)
      | .«setglobalonce!», [m, k, x, o] => do pure (← setGlobalOnce s.world s.heap s.bindings s.config m k x (some o), s.bindings)
      | .«setglobalonce!», [m, k, x, o, f] => do pure (← setGlobalOnce s.world s.heap s.bindings s.config m k x (some o) (some f), s.bindings)
      | _, _ => .gap ("unmodelled intrinsic or arity: " ++ op.name)
  match res with
  | .ok (a, b) => completeAction { s with bindings := b } a
  | r => s.failure r

/-- Only the foreign call to `memcmp` consumes a choice in `evalRhs`. -/
def Rhs.nextChoice (rhs : Rhs) (n : ChoiceCount) : ChoiceCount :=
  match rhs with
  | .foreigncall name .. => if name == "memcmp" then { n with calls := n.calls + 1 } else n
  | _ => n

/-- src/interpreter.c:eval_body. Enter saves the exception-stack height; leave
restores handlers without erasing the exception stack, and pop_exception erases it. -/
def stepStatement (s : State) (fr : Frame) (rest : List Frame) (stmt : Stmt) : State :=
  let w := s.world
  let advance := fun fr => { s with frames := { fr with pc := fr.pc+1 }::rest }
  let evaluate := fun slot rhs =>
    let fr := { fr with resultSlot := slot }
    let s := { s with frames := fr::rest }
    { s with choiceCount := rhs.nextChoice s.choiceCount }.complete (evalRhs s fr rhs)
  match stmt with
  | .eval rhs => evaluate none rhs
  | .assign i rhs => evaluate (some i) rhs
  | .goto dest => { s with frames := { fr with pc := dest }::rest }
  | .gotoIfNot cond dest => match evalArg w fr cond with
    | .ok v => match asBool w v with
      | some b => { s with frames := { fr with pc := if b then fr.pc+1 else dest }::rest }
      | none => s.failure (typeError (α := Unit) w "if" (.dt w.wk.bool []) v)
    | r => s.failure r
  | .ret a => match evalArg w fr a with
    | .ok v => { s with frames := rest, control := .returning v }
    | r => s.failure r
  | .unreachable => { s with control := .finished (.ub "unreachable lowered statement") }
  | .newvar i => advance { fr with slots := fr.slots.set (i-1) none }
  | .enter dest scope =>
    let newScope : Result Val := match scope with | none => .ok s.scope | some a => evalArg w fr a
    match newScope with
    | .ok scope =>
      let handler := { catchDest := dest, savedScope := s.scope : Handler }
      { s with scope := scope, frames := { (fr.store (uintVal w s.exceptions.length)) with handlers := handler::fr.handlers }::rest }
    | r => s.failure r
  | .leave tokens =>
    let count := tokens.foldl (fun n a => match a with | .ssa _ => n+1 | _ => n) 0
    let popped := fr.handlers.take count
    let scope := match popped.getLast? with | some h => h.savedScope | none => s.scope
    { (advance { fr with handlers := fr.handlers.drop count }) with scope := scope }
  | .popException token => match evalArg w fr token with
    | .ok v => match asNat v with
      | some count => { (advance fr) with exceptions := s.exceptions.drop (s.exceptions.length-count) }
      | none => { s with control := .finished (.gap "invalid exception-stack token") }
    | r => s.failure r
  | .nop => advance fr

/-- An internal return can pass a pointer-derived integer to another frame.
A final result must also determine its numeric value. -/
def observedReturn (v : Val) : Outcome :=
  if containsAddress v then .gap addressChoiceGap else .returned v

/-- Is `v` a number, a `Bool`, a `Char`, a `String`, a `Symbol` or `nothing`? Base prints these with its own code. -/
def isPlain (w : World) : Val → Bool
  | .str _ | .sym _ => true
  | .bits (.dt n []) _ _ => let k := w.wk
    [k.int64, k.float64, k.bool, k.char, k.int8, k.int16, k.int32, k.int128, k.uint8, k.uint16, k.uint32, k.uint64, k.uint128,
      k.float16, k.float32].contains n
  | .struct_ (.dt n []) [] => n == w.wk.nothing
  | _ => false

/-- Does a call of the method `id` do nothing but turn plain values into a `String`? -/
def turnsIntoText (w : World) (id : Nat) (args : List Val) : Bool :=
  w.textMethods.contains id && args.all (isPlain w)

/-- The answer of `cfg.text` for this call, if there is one. -/
def chosenText (w : World) (cfg : Config) (id : Nat) (args : List Val) : Option Val :=
  match cfg.text with
  | none => none
  | some text => if turnsIntoText w id args then some (.str (text id args)) else none

/-- src/interpreter.c:eval_body, jl_fptr_interpret_call. Each call, return,
statement and handler unwind is a machine step, with an explicit frame stack. -/
def step (s : State) : State :=
  match s.control with
  | .finished _ => s
  | .returning v => match s.frames with
    | [] => { s with control := .finished (observedReturn v) }
    | fr::rest => { s with frames := fr.store v::rest, control := .running }
  | .unwinding e => match s.frames with
    | [] => { s with control := .finished (.threw e) }
    | fr::rest => match fr.handlers with
      | [] => { s with frames := rest }
      | h::hs =>
        if h.catchDest == 0 then { s with scope := h.savedScope, frames := { fr with handlers := hs }::rest }
        else { s with scope := h.savedScope, frames := { fr with pc := h.catchDest, handlers := hs, resultSlot := none }::rest, control := .running }
  | .call (.builtin .current_scope) [] => { s with control := .returning s.scope }
  -- src/builtins.c:jl_f_invokelatest, jl_f__call_latest: a call in the newest world.
  -- Every call already dispatches in the world the translator recorded, and translated
  -- code cannot define methods, so that is the newest world.
  | .call (.builtin .invokelatest) (f :: args) | .call (.builtin ._call_latest) (f :: args) =>
    { s with control := .call f args }
  -- src/builtins.c:jl_f_invoke_in_world, jl_f__call_in_world_total; base/boot.jl:_call_in_world:
  -- a call in the given world, capped at the newest one. Only the recorded world's table is exported.
  | .call (.builtin .invoke_in_world) (world :: f :: args)
  | .call (.builtin ._call_in_world) (world :: f :: args)
  | .call (.builtin ._call_in_world_total) (world :: f :: args) =>
    stepWorldCall s world f args
  -- src/builtins.c:jl_f_applicable: whether dispatch in the current world finds a unique
  -- most specific method; an ambiguous call is not applicable.
  | .call (.builtin .applicable) (f :: args) =>
    let found : Result Bool := do
      let actual ← (f::args).mapM (dispatchType s.world s.heap)
      pure (← mostSpecific s.world (← candidateMethods s.world s.heap f) actual).isSome
    match found with
    | .ok b => { s with control := .returning (boolVal s.world b) }
    | r => s.failure r
  | .call (.builtin ._apply_iterate) (iterate :: f :: args) =>
    match splitApply s.world s.heap s.config args with
    | .ok (xs, none) => { s with control := .call f xs }
    | .ok (xs, some (x, rest)) => match s.frames, tupleVal s.world s.heap xs with
      | caller :: _, .ok pre =>
        { s with frames := iterateFrame s.world caller.method iterate f pre x rest :: s.frames, control := .running }
      | [], _ => s.failure (Result.gap "_apply_iterate outside a frame" : Result Unit)
      | _, r => s.failure r
    | r => s.failure r
  | .call (.builtin ._typevar) args =>
    match newTypeVar s.world s.nextTVar args with
    | .ok v => { s with nextTVar := s.nextTVar + 1, control := .returning v }
    | r => s.failure r
  | .call (.builtin .invoke) (f :: T :: args) =>
    match invokeDispatch s.world s.heap f T args with
    | .ok (id,params) => match makeFrame s.world s.heap id f args params with
      | .ok fr => { s with frames := fr::s.frames, control := .running }
      | r => s.failure r
    | r => s.failure r
  | .call (.builtin .«modifyfield!») args => stepModify s .«modifyfield!» args
  | .call (.builtin .«memoryrefmodify!») args => stepModify s .«memoryrefmodify!» args
  | .call (.builtin .«modifyglobal!») args => stepModify s .«modifyglobal!» args
  | .call (.builtin .atomic_pointermodify) args => stepModify s .atomic_pointermodify args
  | .call (.builtin .«setglobal!») args => stepGlobal s .«setglobal!» args
  | .call (.builtin .«swapglobal!») args => stepGlobal s .«swapglobal!» args
  | .call (.builtin .«replaceglobal!») args => stepGlobal s .«replaceglobal!» args
  | .call (.builtin .«setglobalonce!») args => stepGlobal s .«setglobalonce!» args
  | .call (.builtin op) args =>
    let fuse := if op == .muladd_float then s.config.fusedMuladd.map (· s.choiceCount.calls s.site) else none
    let cfg := s.config.forCall op s.choiceCount.nans
    let s := { s with choiceCount := s.choiceCount.next op }
    match builtin s.world s.heap cfg op args fuse s.bindings with
    | .ok a => completeAction s a
    | r => s.failure r
  | .call f args =>
    match dispatch s.world s.heap f args with
    | .ok (id,params) =>
      if s.world.returnTypeMethod == some id then
        match inferredReturnType s.world s.heap args with
        | .ok v => { s with control := .returning v }
        | r => s.failure r
      else match chosenText s.world s.config id args with
        | some v => { s with control := .returning v }
        | none => match makeFrame s.world s.heap id f args params with
          | .ok fr => { s with frames := fr::s.frames, control := .running }
          | r => s.failure r
    | r => s.failure r
  | .running => match s.frames with
    | [] => { s with control := .finished (.gap "empty execution frame stack") }
    | fr::rest =>
      if fr.pc == 0 then { s with control := .finished (.gap "zero program counter") }
      else match fr.body.code[fr.pc-1]? with
        | some stmt => stepStatement s fr rest stmt
        | none => s.failure (errorResult (α := Unit) s.world "`body` expression must terminate in `return`. Use `block` instead.")

def run : Nat → State → State
  | 0,s => s
  | n+1,s => match s.control with | .finished _ => s | _ => run n (step s)

/-- The state at the start of a recorded call: the session heap (`World.heap`) and one
pending call. A heap the runtime cannot build ends the call with that outcome. -/
def startState (w : World) (cfg : Config) (f : Val) (args : List Val) : State :=
  let s : State := { world := w, config := cfg, scope := nothingVal w, nextTVar := w.nextTVar, control := .call f args }
  match initialHeap w with
  | .ok heap => { s with heap, bindings := w.literalBindings }
  | r => s.failure r

/-- Keep the final heap for clients inspecting mutable returned or thrown values. -/
def runCall (w : World) (cfg : Config) (fuel : Nat) (f : Val) (args : List Val) : State :=
  run fuel (startState w cfg f args)

def State.outcome (s : State) : Outcome :=
  match s.control with | .finished o => o | _ => .outOfFuel

/-- Execute a call in the exported Julia world. Fuel counts machine steps. -/
def callInWith (w : World) (cfg : Config) (fuel : Nat) (f : Val) (args : List Val) : Outcome :=
  (runCall w cfg fuel f args).outcome

def callIn (w : World) (fuel : Nat) (f : Val) (args : List Val) : Outcome :=
  callInWith w (Config.forWorld w) fuel f args

/-- A gap or undefined behavior never agrees with a Julia return or exception. Julia's
recorded result holds strings as literals, so a returned heap `String` is compared by
its bytes, read with `cfg`'s choices. -/
def outcomeAgrees (w : World) (outcome : Outcome) (expected : JuliaResult) (heap : Heap := #[])
    (cfg : Config := Config.forWorld w) : Bool :=
  match outcome,expected with
  | .returned v,.returned u => (canonicalVal w heap cfg v).any (egal · u)
  | .threw e,.threwType t => match typeOf w heap e with
    | .ok s => typeEgal [] s t
    | _ => false
  | _,_ => false

mutual
  /-- `v` with every floating-point NaN it holds by value replaced by one fixed NaN. -/
  def nanBlind (w : World) (v : Val) : Val :=
    match v with
    | .bits t n b => if floatFormat w t n && isNaNBits n b.toNat then floatBitsVal t n (defaultNaN {} n) else v
    | .struct_ t fs => .struct_ t (nanBlinds w fs)
    | .svec vs => .svec (nanBlinds w vs)
    | v => v
  termination_by structural v

  def nanBlinds (w : World) (vs : List Val) : List Val :=
    match vs with
    | [] => []
    | v :: rest => nanBlind w v :: nanBlinds w rest
  termination_by structural vs
end

/-- A returned value that agrees with Julia's once the sign and payload of every NaN it
holds are ignored: Julia's result is one the runtime gives under some
`Config.nanChoice`, as far as the returned value shows. -/
def outcomeAgreesUpToNaN (w : World) (outcome : Outcome) (expected : JuliaResult) (heap : Heap := #[])
    (cfg : Config := Config.forWorld w) : Bool :=
  match outcome,expected with
  | .returned v,.returned u => (canonicalVal w heap cfg v).any fun x => egal (nanBlind w x) (nanBlind w u)
  | _,_ => false

def agrees (w : World) (fuel : Nat) (c : CallCase) : Bool :=
  let s := runCall w (Config.forWorld w) fuel c.f c.args
  outcomeAgrees w s.outcome c.julia s.heap

end J2L
