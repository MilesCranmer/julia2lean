import Julia2Lean.Runtime.Memory

namespace J2L

/-- src/rtutils.c:jl_undefined_var_error. Versioned field layouts come from the world. -/
def undefVar (w : World) (name : Nat) (scope : Val) : Result α :=
  match w.typenames[w.wk.undefVarError]? with
  | some d =>
    if d.fieldTypes.length == 3 then raise w w.wk.undefVarError [.sym name,uintVal w w.age,scope]
    else if d.fieldTypes.length == 2 then raise w w.wk.undefVarError [.sym name,scope]
    else .gap "unsupported undefined-variable exception layout"
  | none => .gap "missing undefined-variable exception type"

/-- src/builtins.c:jl_f_getglobal. A missing exported value is a model gap. -/
def getGlobal (w : World) (g : Nat) : Result Val :=
  match w.globals[g]? with
  | some { value := some v, .. } => .ok v
  | some d => .gap ("unexported global: " ++ (w.symbols[d.name]?).getD "<symbol>")
  | none => .gap "missing global binding"

def getGlobalByName (w : World) (mod name : Nat) : Result Val :=
  match w.globals.findEntry? (fun d => d.mod == mod && d.name == name) with
  | some (_, { value := some v, .. }) => .ok v
  | some _ => .gap ("unexported global value: " ++ (w.modules[mod]?).getD "<module>" ++ "." ++ (w.symbols[name]?).getD "<symbol>")
  | none => .gap ("unexported global binding: " ++ (w.modules[mod]?).getD "<module>" ++ "." ++ (w.symbols[name]?).getD "<symbol>")

def fieldIndex (w : World) (operation : String) (v : Val) (t : JType)
    (count : Nat) (key : Val) : Result Nat :=
  match key with
  | .bits (.dt n []) 64 b =>
    if n != w.wk.int64 then typeError w operation (.union [.dt w.wk.int64 [],.dt w.wk.symbol []]) key
    else if b.toInt < 1 || b.toNat > count then boundsError w v key
    else .ok (b.toNat-1)
  | .sym name => do
    match (← fieldNames w t).idxOf? name with
    | some i => .ok i
    | none => raise w w.wk.fieldError [.type_ t,.sym name]
  | _ => typeError w operation (.union [.dt w.wk.int64 [],.dt w.wk.symbol []]) key

def paramValue (vars : List TVar) : TParam → Result Val
  | .ty (.var i) => match vars.find? (fun v => v.id == i) with
    | some v => .ok (.tvar v)
    | none => .gap "missing TypeVar object metadata in type parameter"
  | .ty t => .ok (.type_ t)
  | .val v => .ok v

/-- src/builtins.c:jl_f_getfield. Only exported DataType metadata is observable. -/
def typeField (w : World) (t : JType) (symbol : Nat) : Result Val :=
  match typeFieldRole w symbol with
  | some role => match t with
    | .dt n ps => match w.typenames[n]? with
      | none => .gap "missing type declaration for metadata"
      | some d => match role with
        | 0 => do pure (.svec (← ps.mapM (paramValue (d.params ++ (outerVars w.wk.typeUniverse).1))))
        | 1 => do pure (.type_ (← superType w t))
        | 2 => do pure (.svec ((← fieldTypes w t).map Val.type_))
        | 3 => .ok (boolVal w (d.kind == .abstract))
        | 4 => .ok (boolVal w (match d.kind with | .struct_ b => b | _ => false))
        | 5 => match primitiveWidth w t with
          | some b => .ok (intVal w ((b+7)/8))
          | none => .gap "DataType size requires object layout"
        | 6 => do
          if d.fieldTypes == [] && (← isConcrete w t) then .ok (.struct_ t [])
          else .gap "DataType instance metadata"
        | 7 => .ok (.typeName n)
        | 12 => match dataTypeInfo w t with
          | some (_, info) => .ok info.flags
          | none => .gap "unexported DataType metadata: flags"
        | 13 => match dataTypeInfo w t with
          | some (i, info) => .ok (ptrVal w (if info.layout.isSome then layoutAddress i else 0))
          | none => .gap "unexported DataType metadata: layout"
        | _ => .gap s!"unmodelled DataType field: {(w.symbols[symbol]?).getD "?"}"
    | .unionAll v b => match role with
      | 8 => .ok (.tvar v)
      | 9 => .ok (.type_ b)
      | _ => .gap "unmodelled UnionAll field"
    | _ => .gap "unmodelled type-object field"
  | none => .gap "unmodelled type metadata field"

/-- src/builtins.c:jl_f_getfield on the `Core.TypeName` with id `n`, by field name. The
declaration determines `names`, `wrapper` and `n_uninitialized`; the other stored fields
come from the exported metadata. The caches, `hash` and the counters Julia updates while
it runs are not modelled. -/
def typeNameField (w : World) (n : Nat) (field : String) : Result Val := do
  let d ← match w.typenames[n]? with
    | some d => pure d
    | none => .gap "missing type declaration for a TypeName"
  let uint8 := fun (x : Nat) => Val.bits (.dt w.wk.uint8 []) 8 (BitVec.ofNat 8 x)
  match field with
  | "names" => pure (.svec (d.fieldNames.map .sym))
  | "wrapper" => pure (.type_ (typeNameWrapper w n))
  | "n_uninitialized" => pure (int32Val w (d.fieldNames.length - d.nInitialized))
  | _ => match d.metadata with
    | none => .gap s!"unexported TypeName metadata: {field}"
    | some m => match field with
      | "name" => pure (.sym m.symbol)
      | "singletonname" => pure (.sym m.singletonName)
      | "module" => pure (.module_ m.module_)
      | "flags" => pure (uint8 m.flags)
      | "max_methods" => pure (uint8 m.maxMethods)
      | "constprop_heuristic" => pure (uint8 m.constpropHeuristic)
      | "concrete_only" => pure (boolVal w m.concreteOnly)
      | _ => .gap s!"unmodelled TypeName field: {field}"

/-- src/builtins.c:jl_f_getfield, jl_f_setfield, jl_f_isdefined. In this
single-threaded machine valid orders preserve the same local field value. -/
def checkFieldOrder (w : World) (cfg : Config) (operation : String)
    (writing : Bool) (t : JType) (index : Nat) (order : AtomicOrder) : Result Unit := do
  let n ← match t with | .dt n _ => pure n | _ => .gap "atomic field on non-DataType"
  let d ← match w.typenames[n]? with | some d => pure d | none => .gap "missing atomic field declaration"
  let atomic := d.atomicFields.contains (index+1)
  if writing then
    if atomic && order == .nonAtomic then
      atomicError w cfg (operation ++ ": atomic field cannot be written non-atomically")
    else if !atomic && order != .nonAtomic then
      atomicError w cfg (operation ++ ": non-atomic field cannot be written atomically")
    else pure ()
  else
    if atomic && order == .nonAtomic then
      atomicError w cfg (operation ++ ": atomic field cannot be accessed non-atomically")
    else if !atomic && order != .nonAtomic && order != .unspecified then
      atomicError w cfg (operation ++ ": non-atomic field cannot be accessed atomically")
    else pure ()

/-- src/datatype.c:jl_get_nth_field_checked. Read a resolved field index. -/
def fieldValue (w : World) (heap : Heap) (v : Val) (t : JType) (i : Nat) : Result Val := do
  match v with
  | .struct_ _ fs =>
    match fs[i]? with | some f => pure f | none => raise w w.wk.undefRefError []
  | .obj a => match heap[a]? with
    | none => .gap "invalid object address in field read"
    | some obj => match ← obj.field i with
      | some x => pure x
      | none => raise w w.wk.undefRefError []
  | .type_ valueType =>
    match t with
    | .dt n _ => match w.typenames[n]? with
      | some d => match d.fieldNames[i]? with
        | some name => typeField w valueType name
        | none => .gap "missing type metadata field name"
      | none => .gap "missing meta-type declaration"
    | _ => .gap "invalid meta-type"
  | .tvar (.mk _ name l u) =>
    match i with
    | 0 => pure (.sym name)
    | 1 => pure (.type_ l)
    | 2 => pure (.type_ u)
    | _ => .gap "unmodelled TypeVar field"
  | .typeName n => match t with
    | .dt m _ => match (w.typenames[m]?).bind (·.fieldNames[i]?) with
      | some name => typeNameField w n ((w.symbols[name]?).getD "")
      | none => .gap "missing TypeName field name"
    | _ => .gap "invalid TypeName type"
  | _ => .gap "field representation of primitive or native value"

/-- src/builtins.c:jl_f_getfield. Validate atomic access after resolving the field. -/
def getField (w : World) (heap : Heap) (cfg : Config) (v key : Val)
    (order : AtomicOrder := .unspecified) : Result Val := do
  if let .module_ m := v then
    match key with
    | .sym n => return ← getGlobalByName w m n
    | _ => return ← typeError w "getfield" (.dt w.wk.symbol []) key
  let t ← typeOf w heap v
  let fields ← fieldTypes w t
  let i ← fieldIndex w "getfield" v t fields.length key
  checkFieldOrder w cfg "getfield" false t i order
  fieldValue w heap v t i

/-- src/builtins.c:jl_f_setfield. Immutable writes throw before field lookup. -/
def setField (w : World) (heap : Heap) (cfg : Config) (v key x : Val)
    (order : AtomicOrder := .nonAtomic) : Result (Val × Heap) := do
  if let .module_ _ := v then return ← errorResult w "cannot assign variables in other modules"
  let t ← typeOf w heap v
  let n ← match t with | .dt n _ => pure n | _ => .gap "setfield on non-DataType"
  let d ← match w.typenames[n]? with | some d => pure d | none => .gap "missing mutable type declaration"
  if d.kind == .special then return ← .gap "mutation of a native runtime object"
  if d.kind != .struct_ true then
    return ← errorResult w ("setfield!: immutable struct of type " ++ shortTypeName d.name ++ " cannot be changed")
  match v with
  | .obj a => match heap[a]? with
    | none => .gap "invalid address in setfield"
    | some obj =>
      let i ← fieldIndex w "setfield!" v t obj.fields.size key
      if d.constFields.contains (i+1) then
        let symbol ← match d.fieldNames[i]? with | some n => pure n | none => .gap "missing const field name"
        let name ← match w.symbols[symbol]? with | some s => pure s | none => .gap "missing const field symbol"
        return ← errorResult w ("setfield!: const field ." ++ name ++ " of type " ++
          shortTypeName d.name ++ " cannot be changed")
      checkFieldOrder w cfg "setfield!" true t i order
      let fs ← fieldTypes w t
      let ft ← match fs[i]? with | some t => pure t | none => .gap "missing declared field type"
      if !(← isa w heap x ft) then typeError w "setfield!" ft x
      else pure (x,heap.set! a { obj with fields := obj.fields.set! i (some x), unexported := obj.unexported.filter (·.1 != i) })
  | _ => .gap "mutable value was not allocated on heap"

/-- src/builtins.c:jl_f_isdefined and jl_f_isdefinedglobal on a module:
src/module.c:jl_boundp, following imports when `imports` holds. The ordering defaults to
`unordered`, and a non-atomic one is an error. -/
def moduleBound (w : World) (cfg : Config) (m n : Nat) (imports : Bool) (order : AtomicOrder) : Result Bool := do
  if order == .nonAtomic then return ← atomicError w cfg "isdefined: module binding cannot be accessed non-atomically"
  match w.globals.findEntry? (fun d => d.mod == m && d.name == n) with
  | some (_, d) => pure (if imports then d.bound else d.boundHere)
  | none => .gap "unexported global definedness"

/-- src/builtins.c:jl_f_isdefined. Nonexistent fields are false rather than bounds errors. -/
def isDefined (w : World) (heap : Heap) (cfg : Config) (v key : Val)
    (order : AtomicOrder := .unspecified) : Result Bool := do
  if let .module_ m := v then
    match key with
    | .sym n => return ← moduleBound w cfg m n true order
    | _ => return ← typeError w "isdefined" (.dt w.wk.symbol []) key
  let t ← typeOf w heap v
  let fields ← fieldTypes w t
  let found ← match key with
    | .bits (.dt n []) 64 b =>
      if n != w.wk.int64 then typeError w "isdefined" (.dt w.wk.symbol []) key
      else pure (if b.toInt < 1 || b.toNat > fields.length then none else some (b.toNat-1))
    | .sym name => do pure ((← fieldNames w t).idxOf? name)
    | _ => typeError w "isdefined" (.dt w.wk.symbol []) key
  match found with
  | some i =>
    checkFieldOrder w cfg "isdefined" false t i order
    match fieldValue w heap v t i with
    | .ok _ => pure true
    | .thrown e@(.struct_ (.dt n _) _) =>
      if n == w.wk.undefRefError then pure false else .thrown e
    | .thrown e => .thrown e
    | .gap s => .gap s
    | .ub s => .ub s
  | none =>
    if order == .unspecified then pure false
    else atomicError w cfg "isdefined: atomic ordering cannot be specified for nonexistent field"

/-- src/builtins.c:jl_f_isdefinedglobal. -/
def isDefinedGlobal (w : World) (cfg : Config) (m key : Val) (allowImport order : Option Val) : Result Bool := do
  let .module_ mod := m | typeError w "isdefined" (.dt w.wk.module_ []) m
  let .sym n := key | typeError w "isdefined" (.dt w.wk.symbol []) key
  let imports ← match allowImport with
    | none => pure true
    | some b => match asBool w b with
      | some x => pure x
      | none => typeError w "isdefined" (.dt w.wk.bool []) b
  let order ← match order with
    | none => pure .unspecified
    | some o => atomicOrder w cfg "isdefined" true false o
  moduleBound w cfg mod n imports order

inductive BuiltinAction where
  | value (value : Val) (heap : Heap)
  | call (f : Val) (args : List Val) (heap : Heap)
  /-- A C function's result, with the binding objects created so far (`State.bindings`). -/
  | foreign (value : Val) (heap : Heap) (bindings : List (Nat × Nat))

/-- src/builtins.c:jl_f__apply_iterate: the values a Tuple, NamedTuple or SimpleVector
(field by field), or a `GenericMemory` or `Array` (element by element) splats into;
`none` for any other iterable, which Julia splats by calling `iterate`. -/
def splatDirect (w : World) (heap : Heap) (cfg : Config) (a : Val) : Result (Option (List Val)) :=
  match a with
  | .struct_ (.dt n _) fs => .ok (if n == w.wk.tuple || n == w.wk.namedTuple then some fs else none)
  | .svec fs => .ok (some fs)
  | .obj p => match heap[p]? with
    | some o@{ ty := .dt n _, .. } =>
      if n == w.wk.genericMemory then
        let len := match memoryObject heap p with | some (_, md) => md.length | none => 0
        some <$> memoryElements w heap cfg p 0 len
      else if n == w.wk.array then (do
        match ← o.field 0, ← o.field 1 with
        | some ref, some (Val.struct_ _ dims) => do
          let (_, m, _, start) ← refTarget w heap "_apply_iterate" ref
          let len := dims.foldl (fun acc d => acc * (asNat d).getD 0) 1
          some <$> memoryElements w heap cfg m start len
        | _, _ => .gap "Array without a memory reference and size")
      else .ok none
    | _ => .ok none
  | _ => .ok none

/-- The splatted values of the leading arguments up to the first one that needs
`iterate`, then that argument and the ones after it. -/
def splitApply (w : World) (heap : Heap) (cfg : Config) : List Val → Result (List Val × Option (Val × List Val))
  | [] => .ok ([], none)
  | a::as => do
    match ← splatDirect w heap cfg a with
    | some xs => do
      let (ys, rest) ← splitApply w heap cfg as
      pure (xs ++ ys, rest)
    | none => pure ([], some (a, as))

/-- src/builtins.c:jl_f__typevar, jl_new_typevar: a new TypeVar with id `id`, named by a
`Symbol`, with bounds that are types or TypeVars (a `Vararg` is neither). -/
def newTypeVar (w : World) (id : Nat) : List Val → Result Val
  | [name, lb, ub] => do
    let n ← match name with
      | .sym n => pure n
      | v => typeError w "TypeVar" (.dt w.wk.symbol []) v
    let bound := fun (context : String) (v : Val) => match v with
      | .type_ (.vararg ..) => typeArgError w "TypeVar" v context
      | .type_ t => .ok t
      | .tvar x => .ok (JType.var x.id)
      | v => typeArgError w "TypeVar" v context
    pure (.tvar (.mk id n (← bound "lower bound" lb) (← bound "upper bound" ub)))
  | _ => .gap "TypeVar arity"

/-- src/builtins.c:jl_f_egal through jl_f_apply_type. Builtins share one implementation
for every translated method; unsupported native operations stay model gaps. `site` is
the frame stack of the call (`Config.fusedMuladd`). -/
def builtin (w : World) (heap : Heap) (cfg : Config) (op : Builtin) (args : List Val)
    (site : List (Nat × Nat)) : Result BuiltinAction := do
  let finish := fun r => r.bind (fun v => pure (BuiltinAction.value v heap))
  match op,args with
  | .«===»,[a,b] => finish (.ok (boolVal w (egal (canonicalVal w heap cfg a) (canonicalVal w heap cfg b))))
  | .typeof,[a] => finish (do pure (.type_ (← typeOf w heap a)))
  | .isa,[a,.type_ t] => finish (do pure (boolVal w (← isa w heap a t)))
  | .isa,[_,t] => finish (typeArgError w "isa" t)
  | .«<:»,[.type_ a,.type_ b] => finish (do pure (boolVal w (← isSubtype w a b)))
  | .«<:»,[.type_ _,b] => finish (typeArgError w "<:" b)
  | .«<:»,[a,_] => finish (typeArgError w "<:" a)
  | .typeassert,[a,.type_ t] => finish (do
    if ← isa w heap a t then pure a else typeError w "typeassert" t a)
  | .typeassert,[_,t] => finish (typeArgError w "typeassert" t)
  | .throw,[e] => .thrown e
  | .tuple,as => finish (tupleVal w heap as)
  | .svec,as => finish (.ok (.svec as))
  | ._expr,head::as => do let (v,h) ← newExpr w heap cfg head as; pure (.value v h)
  | .getfield,[v,k] => finish (getField w heap cfg v k)
  | .getfield,[v,k,b] =>
    if (asBool w b).isSome then finish (getField w heap cfg v k)
    else finish (do getField w heap cfg v k (← atomicOrder w cfg "getfield" true false b))
  | .getfield,[v,k,o,b] => finish (do
    match o with
    | .sym _ => pure ()
    | _ => return ← typeError w "getfield" (.dt w.wk.symbol []) o
    if (asBool w b).isNone then return ← typeError w "getfield" (.dt w.wk.bool []) b
    getField w heap cfg v k (← atomicOrder w cfg "getfield" true false o))
  | .«setfield!»,[v,k,x] =>
    let (v,h) ← setField w heap cfg v k x
    pure (.value v h)
  | .«setfield!»,[v,k,x,o] =>
    let order ← atomicOrder w cfg "setfield!" false true o
    let (v,h) ← setField w heap cfg v k x order
    pure (.value v h)
  | .nfields,[v] => finish (do
    let t ← typeOf w heap v
    pure (intVal w (← fieldTypes w t).length))
  | .fieldtype,[.type_ t,k] => finish (do
    let fs ← fieldTypes w t
    let i ← fieldIndex w "fieldtype" (.type_ t) t fs.length k
    match fs[i]? with | some f => pure (.type_ f) | none => .gap "missing field type")
  | .isdefined,[v,k] => finish (do pure (boolVal w (← isDefined w heap cfg v k)))
  | .isdefined,[v,k,o] => finish (do
    let order ← atomicOrder w cfg "isdefined" true false o
    pure (boolVal w (← isDefined w heap cfg v k order)))
  | .isdefinedglobal,[m,k] => finish (do pure (boolVal w (← isDefinedGlobal w cfg m k none none)))
  | .isdefinedglobal,[m,k,b] => finish (do pure (boolVal w (← isDefinedGlobal w cfg m k (some b) none)))
  | .isdefinedglobal,[m,k,b,o] => finish (do pure (boolVal w (← isDefinedGlobal w cfg m k (some b) (some o))))
  | .ifelse,[cond,a,b] => finish (match asBool w cond with
    | some c => pure (if c then a else b)
    | none => typeError w "ifelse" (.dt w.wk.bool []) cond)
  | .sizeof,[v] => finish (do pure (intVal w (← sizeOf w heap v)))
  | .apply_type,.type_ t::as => finish (applyType w t as)
  | .getglobal,[.module_ m,.sym n] => finish (getGlobalByName w m n)
  | ._svec_len,[.svec vs] => finish (.ok (intVal w vs.length))
  | ._svec_ref,[.svec vs,i] => finish (match i with
    | .bits (.dt n []) 64 b =>
      if n != w.wk.int64 then typeError w "_svec_ref" (.dt w.wk.int64 []) i
      else if b.toInt < 1 then boundsError w (.svec vs) i
      else match vs[b.toNat-1]? with | some v => pure v | none => boundsError w (.svec vs) i
    | _ => typeError w "_svec_ref" (.dt w.wk.int64 []) i)
  | .compilerbarrier,[_order,v] => finish (.ok v)
  | .donotdelete,_ => finish (.ok (nothingVal w))
  | .memorynew,[t,n] => do let (v,h) ← memoryNew w heap cfg t n; pure (.value v h)
  | .memoryrefnew,_ => finish (memoryRefNew w heap cfg args)
  | .memoryrefoffset,[r] => finish (memoryRefOffset w heap r)
  | .memoryrefget,[r,o,b] => finish (memoryRefGet w heap cfg r o b)
  | .«memoryrefset!»,[r,x,o,b] => do let (v,h) ← memoryRefSet w heap cfg r x o b; pure (.value v h)
  | .memoryref_isassigned,[r,o,b] => finish (memoryRefIsAssigned w heap cfg r o b)
  | .pointerref,[p,i,a] => finish (pointerRef w heap cfg p i a)
  | .pointerset,[p,x,i,a] => do let (v,h) ← pointerSet w heap p x i a; pure (.value v h)
  | .add_ptr,[p,o] => finish (pointerOffset w "add_ptr" false p o)
  | .sub_ptr,[p,o] => finish (pointerOffset w "sub_ptr" true p o)
  | _,_ => finish (intrinsic w heap cfg op args site)

end J2L
