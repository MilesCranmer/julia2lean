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

/-- The 0-based index of the `value` field of `Core.Binding`. -/
def bindingValueIdx (w : World) : Option Nat :=
  match w.typenames[w.wk.binding]? with
  | some d => d.fieldNames.findIdx? (fun n => w.symbols[n]? == some "value")
  | none => none

/-- If global `g` was written during this run, return the value stored in its
`Core.Binding` object (`State.bindings`). -/
def writtenGlobal? (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (g : Nat) : Option Val :=
  match bindings.lookup g, bindingValueIdx w with
  | some a, some vi => match heap[a]? with
    | some obj => if (obj.unexported.lookup vi).isSome then none else (obj.fields[vi]?).bind id
    | none => none
  | _, _ => none

/-- src/module.c:jl_get_binding_partition__: the partition of a binding at `world`. -/
def activePartition (world : Nat) : List PartitionDef → Option PartitionDef
  | [] => none
  | p :: rest =>
    if world < p.minWorld then activePartition world rest
    else if world ≤ p.maxWorld then some p
    else none

/-- src/module.c:jl_walk_binding_inplace: the global that the imports of `g` lead to. -/
def importedFrom (w : World) : Nat → Nat → Result Nat
  | 0, _ => .gap "binding import chain deeper than exported globals"
  | fuel+1, g => match w.globals[g]? with
    | none => .gap "unexported binding"
    | some { binding := none, .. } => .ok g
    | some { binding := some b, .. } => match activePartition w.age b.partitions with
      | none => .gap "implicit import resolution"
      | some p =>
        if [3, 5, 6].contains (p.kind &&& 0xf) then match p.restriction with
          | .binding g' => importedFrom w fuel g'
          | _ => .gap "imported binding partition without target binding"
        else .ok g

/-- src/builtins.c:jl_f_getglobal. A missing exported value is a model gap. -/
def getGlobal (w : World) (g : Nat) : Result Val :=
  match w.globals[g]? with
  | some { value := some v, .. } => .ok v
  | some d => .gap ("unexported global: " ++ (w.symbols[d.name]?).getD "<symbol>")
  | none => .gap "missing global binding"

/-- src/builtins.c:jl_f_getglobal; src/module.c:jl_get_binding_value_in_world. Only a constant has a
recorded value, and it never changes. Any other global has a value here if this run wrote it. -/
def getGlobalByName (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (mod name : Nat) : Result Val :=
  let label := fun () => (w.modules[mod]?).getD "<module>" ++ "." ++ (w.symbols[name]?).getD "<symbol>"
  match w.globals.findEntry? (fun d => d.mod == mod && d.name == name) with
  | some (_, { value := some v, .. }) => .ok v
  | some (g, d) => do
    match writtenGlobal? w heap bindings (← importedFrom w (bindingFuel w) g) with
    | some v => pure v
    | none => if d.bound then .gap ("unexported global value: " ++ label ()) else undefVar w name (.module_ mod)
  | none => .gap ("unexported global binding: " ++ label ())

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

/-- src/datatype.c:jl_get_layout. Under `Config.alternateSharing`, types with
equal layouts share the first one's `t.layout` pointer. -/
def layoutPointer (w : World) (cfg : Config) (i : Nat) (layout : Option Val) : Val :=
  match layout with
  | none => ptrVal w (.raw 0)
  | some l =>
    let index := if cfg.alternateSharing then
      (w.dataTypes.findIdx? fun (_, info) => info.layout.any (egal l)).getD i
    else i
    ptrVal w (.addr (.layout index) ⟨1, 0⟩)

/-- src/builtins.c:jl_f_getfield. Only exported DataType metadata is observable. -/
def typeField (w : World) (cfg : Config) (t : JType) (symbol : Nat) : Result Val := checkedParameter <|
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
          | some (i, info) => .ok (layoutPointer w cfg i info.layout)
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
def typeNameField (w : World) (n : Nat) (field : String) : Result Val := checkedParameter do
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

/-- What field `k` of the object at heap address `a`, of type `t`, holds if `new` got no
value for it (src/cgutils.cpp:emit_new_struct): `none`, a NULL reference, or data stored
inline, whose bytes nothing has written. -/
def uninitializedField (fuel : Nat) (w : World) (cfg : Config) (a k : Nat) (t : JType) : Result (Option Val) := do
  match fuel with
  | 0 => .gap "field-layout depth exhausted"
  | fuel+1 =>
    if let .union ms := t then
      return ← if ← ms.allM (isBitsType fuel w) then .gap unwrittenGap else pure none
    match primitiveWidth w t with
    | some bits => do
      pure (some (.bits t bits (BitVec.ofNat bits (← (cellsRegion cfg a {}).load (8 * k) ((bits + 7) / 8)))))
    | none =>
      if !(← isBitsType fuel w t) then return none
      let values ← (← fieldTypes w t).mapM fun ft => do
        let some v ← uninitializedField fuel w cfg a k ft | .gap "undefined reference inside an isbits field"
        pure v
      pure (some (.struct_ t values))

/-- Field `i` of the object `o` at heap address `a`, `none` for a NULL reference. -/
def storedField (w : World) (cfg : Config) (a : Nat) (o : HeapObject) (i : Nat) : Result (Option Val) := do
  match ← o.field i with
  | some v => pure (some v)
  | none => match (← fieldTypes w o.ty)[i]? with
    | some t => uninitializedField (relationFuel w) w cfg a i t
    | none => pure none

/-- Whether reading a field gave a value. Data stored inline always counts as defined. -/
def fieldDefined (r : Result (Option Val)) : Result Bool :=
  match r with
  | .gap s => if s == unwrittenGap then .ok true else .gap s
  | r => do pure (← r).isSome

/-- src/datatype.c:jl_get_nth_field_checked. Read a resolved field index. -/
def fieldValue (w : World) (heap : Heap) (cfg : Config) (v : Val) (t : JType) (i : Nat) : Result Val := do
  match v with
  | .struct_ _ fs =>
    match fs[i]? with | some f => pure f | none => raise w w.wk.undefRefError []
  | .obj a => match heap[a]? with
    | none => .gap "invalid object address in field read"
    | some obj => match ← storedField w cfg a obj i with
      | some x => pure x
      | none => raise w w.wk.undefRefError []
  | .type_ valueType =>
    match t with
    | .dt n _ => match w.typenames[n]? with
      | some d => match d.fieldNames[i]? with
        | some name => typeField w cfg valueType name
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
def getField (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config) (v key : Val)
    (order : AtomicOrder := .unspecified) : Result Val := do
  if let .module_ m := v then
    match key with
    | .sym n => return ← getGlobalByName w heap bindings m n
    | _ => return ← typeError w "getfield" (.dt w.wk.symbol []) key
  let t ← typeOf w heap v
  let fields ← fieldTypes w t
  let i ← fieldIndex w "getfield" v t fields.length key
  checkFieldOrder w cfg "getfield" false t i order
  fieldValue w heap cfg v t i

/-- The result `r` of `getfield` with the argument `boundscheck`. Without the check, compiled code reads past the fields. -/
def withBoundscheck (w : World) (boundscheck : Bool) (r : Result Val) : Result Val :=
  match boundscheck, r with
  | false, .thrown (.struct_ (.dt n _) _) =>
    if n == w.wk.boundsError then .ub "getfield past the last field without a bounds check" else r
  | _, _ => r

/-- Julia 1.13.3, src/builtins.c:jl_egal compares strings by content. -/
def canonicalEgal (w : World) (heap : Heap) (cfg : Config) (a b : Val) : Result Bool :=
  match canonicalVal w heap cfg a, canonicalVal w heap cfg b with
  | some x, some y => .ok (egal x y)
  | _, _ => .gap unwrittenGap

mutual
  /-- src/builtins.c:95,162,310,529. `===` compares immutable fields and
  simple vectors recursively, including pointers and pointer-derived integers. -/
  def identical (w : World) (heap : Heap) (cfg : Config) (a b : Val) : Result Bool :=
    match a, b with
    | .pointer t p x, .pointer u q y =>
      if typeEgal [] t u true then addressEqual w heap cfg (.addr p x) (.addr q y) else .ok false
    | .pointer t p x, .bits u 64 b | .bits u 64 b, .pointer t p x =>
      if typeEgal [] t u true then addressEqual w heap cfg (.addr p x) (.raw b.toNat) else .ok false
    | .bits t n x, .bits u m y =>
      if n != m || !typeEgal [] t u true then .ok false
      else .ok (x.toNat == y.toNat)
    | .struct_ t xs, .struct_ u ys => do
      if ← sameType w t u (ofValues := true) then identicalFields w heap cfg xs ys else return false
    | .svec xs, .svec ys => identicalFields w heap cfg xs ys
    | .obj a, .obj b =>
      if a == b then .ok true
      else match sameEmptyMemory w heap a b with
        | true => .ok true
        | false => canonicalEgal w heap cfg (.obj a) (.obj b)
    | .type_ t, .type_ u => sameType w t u
    | _, _ => canonicalEgal w heap cfg a b
  termination_by structural a

  def identicalFields (w : World) (heap : Heap) (cfg : Config) (xs ys : List Val) : Result Bool :=
    match xs, ys with
    | [], [] => .ok true
    | x::xs, y::ys => do
      if ← identical w heap cfg x y then identicalFields w heap cfg xs ys else return false
    | _, _ => .ok false
  termination_by structural xs
end

inductive BuiltinAction where
  | value (value : Val) (heap : Heap)
  | call (f : Val) (args : List Val) (heap : Heap)
  /-- A C function's result, with the binding objects created so far (`State.bindings`). -/
  | foreign (value : Val) (heap : Heap) (bindings : List (Nat × Nat))

/-- src/gf.c:jl_method_error. World age and the argument tuple are Julia values. -/
def methodError (w : World) (heap : Heap) (f : Val) (args : List Val) : Result α := do
  if containsAddress f || containAddresses args then return ← .gap addressChoiceGap
  let tup ← tupleVal w heap args
  raise w w.wk.methodError [f,tup,uintVal w w.age]

/-- src/jltypes.c:jl_apply_modify_type: `Pair{ft, ft}`. -/
def pairType (w : World) (ft : JType) : Result JType :=
  if w.wk.pair != 0 then .ok (.dt w.wk.pair [.ty ft, .ty ft])
  else match w.typenames.findKey? (fun d => d.name == "Base.Pair") with
    | some n => .ok (.dt n [.ty ft, .ty ft])
    | none => .gap "missing Base.Pair type declaration"

inductive FieldWrite where
  | set
  | swap
  | replace (expected : Val) (failure : AtomicOrder)
  | setonce (failure : AtomicOrder)
  /-- The store of `modifyfield!`, whose function was given `old`. -/
  | modify (old : Val)

/-- src/datatype.c:modify_value, modify_bits store the result of the function given to `modifyfield!` and
its kin only where the old value still is. Otherwise that function changed the place, and Julia calls it
again, which is not modelled. -/
private def stillThere (w : World) (heap : Heap) (cfg : Config) (operation : String) (current old : Val) : Result Unit := do
  if !(← identical w heap cfg current old) then
    .gap (operation ++ " with a function that changes the value being updated")

/-- src/jltypes.c:jl_apply_cmpswap_type. `old` has the field's declared type,
even when its value has a more specific type. -/
private def cmpSwapResult (w : World) (heap : Heap) (ft : JType) (old : Val) (ok : Bool) : Result Val := do
  let names ← tupleVal w heap [.sym (← symbolId w "old"), .sym (← symbolId w "success")]
  let types := JType.dt w.wk.tuple [.ty ft, .ty (.dt w.wk.bool [])]
  pure (.struct_ (.dt w.wk.namedTuple [.val names, .ty types]) [old, boolVal w ok])

/-- src/builtins.c:jl_f_setfield, jl_f_swapfield, jl_f_replacefield, jl_f_setfieldonce and
src/datatype.c:swap_nth_field, replace_nth_field, set_nth_fieldonce. Only the desired value
must have the field type. No other task can intervene between the read and write. -/
def writeField (w : World) (heap : Heap) (cfg : Config) (op : FieldWrite) (v key x : Val)
    (order : AtomicOrder := .nonAtomic) : Result BuiltinAction := do
  let operation := match op with
    | .set => "setfield!"
    | .swap => "swapfield!"
    | .replace .. => "replacefield!"
    | .setonce .. => "setfieldonce!"
    | .modify _ => "modifyfield!"
  if let .module_ _ := v then return ← errorResult w "cannot assign variables in other modules"
  let t ← typeOf w heap v
  let n ← match t with | .dt n _ => pure n | _ => .gap "field write on non-DataType"
  let d ← match w.typenames[n]? with | some d => pure d | none => .gap "missing mutable type declaration"
  if d.kind == .special then return ← .gap "mutation of a native runtime object"
  if d.kind != .struct_ true then
    return ← errorResult w (operation ++ ": immutable struct of type " ++ shortTypeName d.name ++ " cannot be changed")
  match v with
  | .obj a => match heap[a]? with
    | none => .gap "invalid address in field write"
    | some obj =>
      let i ← fieldIndex w operation v t obj.fields.size key
      if d.constFields.contains (i+1) then
        let symbol ← match d.fieldNames[i]? with | some n => pure n | none => .gap "missing const field name"
        let name ← match w.symbols[symbol]? with | some s => pure s | none => .gap "missing const field symbol"
        return ← errorResult w (operation ++ ": const field ." ++ name ++ " of type " ++
          shortTypeName d.name ++ " cannot be changed")
      checkFieldOrder w cfg operation true t i order
      match op with
      | .replace _ failure | .setonce failure => checkFieldOrder w cfg operation false t i failure
      | _ => pure ()
      let fs ← fieldTypes w t
      let ft ← match fs[i]? with | some t => pure t | none => .gap "missing declared field type"
      if !(← isa w heap x ft) then return ← typeError w operation ft x
      let store := fun () => heap.set! a { obj with
        fields := obj.fields.set! i (some x), unexported := obj.unexported.filter (·.1 != i) }
      match op with
      | .set => pure (.value x (store ()))
      | .swap =>
        match ← storedField w cfg a obj i with
        | some old => pure (.value old (store ()))
        -- swap_nth_field exchanges first, so a catch block observes the new value.
        | none => pure (.call (.builtin .throw) [← exceptionVal w w.wk.undefRefError []] (store ()))
      | .replace expected _ =>
        let some old ← storedField w cfg a obj i | raise w w.wk.undefRefError []
        let ok ← identical w heap cfg old expected
        pure (.value (← cmpSwapResult w heap ft old ok) (if ok then store () else heap))
      | .setonce _ =>
        if ← fieldDefined (storedField w cfg a obj i) then pure (.value (boolVal w false) heap)
        else pure (.value (boolVal w true) (store ()))
      | .modify old =>
        let some current ← obj.field i | .gap "modifyfield! of a field that lost its value"
        stillThere w heap cfg operation current old
        pure (.value (nothingVal w) (store ()))
  | _ => .gap "mutable value was not allocated on heap"

/-- src/builtins.c:jl_f_replacefield. An omitted failure order inherits the
success order verbatim. `AtomicOrder` follows the ordering of src/julia_atomics.h. -/
private def replaceField (w : World) (heap : Heap) (cfg : Config) (v key expected x : Val)
    (successOrder failureOrder : Option Val := none) : Result BuiltinAction := do
  let success ← match successOrder with
    | none => pure AtomicOrder.nonAtomic
    | some o => atomicOrder w cfg "replacefield!" true true o
  let failure ← match failureOrder with
    | none => pure success
    | some o => atomicOrder w cfg "replacefield!" true false o
  if failure.ctorIdx > success.ctorIdx then return ← atomicError w cfg "invalid atomic ordering"
  writeField w heap cfg (.replace expected failure) v key x success

/-- src/builtins.c:jl_f_setfieldonce. -/
private def setFieldOnce (w : World) (heap : Heap) (cfg : Config) (v key x : Val)
    (successOrder failureOrder : Option Val := none) : Result BuiltinAction := do
  let success ← match successOrder with
    | none => pure AtomicOrder.nonAtomic
    | some o => atomicOrder w cfg "setfieldonce!" true true o
  let failure ← match failureOrder with
    | none => pure success
    | some o => atomicOrder w cfg "setfieldonce!" true false o
  if failure.ctorIdx > success.ctorIdx then return ← atomicError w cfg "invalid atomic ordering"
  writeField w heap cfg (.setonce failure) v key x success

/-- What `step` needs to launch a `modify` frame: the builtin `form` calls `op(old, rhs)`, then
`modifyStore` puts the result in `place`. -/
structure ModifyPlan where
  op : Val
  old : Val
  rhs : Val
  form : Builtin
  place : List Val
  pairTy : JType
  heap : Heap
  bindings : List (Nat × Nat)

/-- src/builtins.c:jl_f_modifyfield; src/datatype.c:modify_nth_field. Validate target,
ordering and read `old` before invoking `op(old, rhs)`. -/
def prepModifyField (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config)
    (v key f x : Val) (orderVal : Option Val := none) : Result ModifyPlan := do
  let operation := "modifyfield!"
  let order ← match orderVal with
    | none => pure AtomicOrder.nonAtomic
    | some o => atomicOrder w cfg operation true true o
  if let .module_ _ := v then return ← errorResult w "cannot assign variables in other modules"
  let t ← typeOf w heap v
  let n ← match t with | .dt n _ => pure n | _ => .gap "field write on non-DataType"
  let d ← match w.typenames[n]? with | some d => pure d | none => .gap "missing mutable type declaration"
  if d.kind == .special then return ← .gap "mutation of a native runtime object"
  if d.kind != .struct_ true then
    return ← errorResult w (operation ++ ": immutable struct of type " ++ shortTypeName d.name ++ " cannot be changed")
  match v with
  | .obj a => match heap[a]? with
    | none => .gap "invalid address in field write"
    | some obj =>
      let i ← fieldIndex w operation v t obj.fields.size key
      if d.constFields.contains (i+1) then
        let symbol ← match d.fieldNames[i]? with | some n => pure n | none => .gap "missing const field name"
        let name ← match w.symbols[symbol]? with | some s => pure s | none => .gap "missing const field symbol"
        return ← errorResult w (operation ++ ": const field ." ++ name ++ " of type " ++
          shortTypeName d.name ++ " cannot be changed")
      checkFieldOrder w cfg operation true t i order
      let fs ← fieldTypes w t
      let ft ← match fs[i]? with | some t => pure t | none => .gap "missing declared field type"
      let some old ← storedField w cfg a obj i | raise w w.wk.undefRefError []
      pure { op := f, old, rhs := x, form := .«modifyfield!», place := v :: key :: orderVal.toList,
             pairTy := ← pairType w ft, heap, bindings }
  | _ => .gap "mutable value was not allocated on heap"

/-- src/builtins.c:jl_f_memoryrefswap; src/genericmemory.c:jl_memoryrefswap. -/
def memoryRefSwap (w : World) (heap : Heap) (cfg : Config) (ref x order bc : Val) : Result BuiltinAction := do
  let op := "memoryrefswap!"
  let (elem, a, md, i, checked, _) ← memoryAccess w heap cfg op true true ref order bc
  if md.length == 0 then return ← emptyAccess w op a checked
  let heap' ← writeElement w heap op elem a md i x
  match readElement w cfg elem a md i with
  | .ok old => pure (.value old heap')
  | .thrown e => pure (.call (.builtin .throw) [e] heap')
  | .gap m => .gap m
  | .ub m => .ub m

/-- src/builtins.c:jl_f_memoryrefreplace; src/genericmemory.c:jl_memoryrefreplace. -/
def memoryRefReplace (w : World) (heap : Heap) (cfg : Config)
    (ref expected x successOrder failureOrder bc : Val) : Result BuiltinAction := do
  let op := "memoryrefreplace!"
  let (elem, a, md, i, checked, _) ← memoryDualAccess w heap cfg op ref successOrder failureOrder bc
  if md.length == 0 then return ← emptyAccess w op a checked
  if !(typeEgal [] elem (.dt w.wk.any [])) && !(← isa w heap x elem) then
    return ← typeError w op elem x
  let old ← readElement w cfg elem a md i
  let ok ← identical w heap cfg old expected
  let heap' ← if ok then writeElement w heap op elem a md i x else pure heap
  pure (.value (← cmpSwapResult w heap' elem old ok) heap')

/-- src/builtins.c:jl_f_memoryrefmodify; src/genericmemory.c:jl_memoryrefmodify. -/
def prepMemoryRefModify (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config)
    (ref f x order bc : Val) : Result ModifyPlan := do
  let op := "memoryrefmodify!"
  let (elem, a, md, i, checked, _) ← memoryAccess w heap cfg op true true ref order bc
  if md.length == 0 then return ← emptyAccess w op a checked
  let old ← readElement w cfg elem a md i
  pure { op := f, old, rhs := x, form := .«memoryrefmodify!», place := [ref, order, bc],
         pairTy := ← pairType w elem, heap, bindings }

/-- Validate `p` for `atomic_pointer*` (`src/julia.h:MAX_POINTERATOMIC_SIZE = 16`). -/
def atomicPointerCheck (w : World) (op : String) (p : Val) : Result JType := do
  let (ety, _, _) ← ptrArg w op p
  if !typeEgal [] ety (.dt w.wk.any []) then
    let (size, _, _) ← pointerStride w op ety
    if size &&& (size - 1) != 0 || size > 16 then
      return ← errorResult w (op ++ ": invalid pointer for atomic operation")
  pure ety

/-- src/runtime_intrinsics.c:jl_atomic_pointerref and src/julia.h:MAX_POINTERATOMIC_SIZE
on 64-bit systems. The read itself is the same as `pointerref` at index one. -/
private def atomicPointerRef (w : World) (heap : Heap) (cfg : Config) (p order : Val) : Result Val := do
  let op := "atomic_pointerref"
  let _ ← ptrArg w op p
  let _ ← atomicOrder w cfg op true false order
  let _ ← atomicPointerCheck w op p
  pointerRef w heap cfg p (intVal w 1) (intVal w 1) (atomic := true)

/-- src/runtime_intrinsics.c:jl_atomic_pointerset. Returns `p`. -/
def atomicPointerSet (w : World) (heap : Heap) (cfg : Config) (p x order : Val) : Result (Val × Heap) := do
  let op := "atomic_pointerset"
  let _ ← ptrArg w op p
  let _ ← atomicOrder w cfg op false true order
  let _ ← atomicPointerCheck w op p
  pointerSet w heap cfg p x (intVal w 1) (intVal w 1) (op := op) (atomic := true)

/-- src/runtime_intrinsics.c:jl_atomic_pointerswap. -/
private def atomicPointerSwap (w : World) (heap : Heap) (cfg : Config) (p x order : Val) : Result (Val × Heap) := do
  let op := "atomic_pointerswap"
  let _ ← ptrArg w op p
  let _ ← atomicOrder w cfg op true true order
  let _ ← atomicPointerCheck w op p
  let (_, heap') ← pointerSet w heap cfg p x (intVal w 1) (intVal w 1) (op := op) (atomic := true)
  let old ← pointerRef w heap cfg p (intVal w 1) (intVal w 1) (atomic := true)
  pure (old, heap')

/-- src/runtime_intrinsics.c:jl_atomic_pointerreplace. -/
private def atomicPointerReplace (w : World) (heap : Heap) (cfg : Config)
    (p expected x successOrder failureOrder : Val) : Result (Val × Heap) := do
  let op := "atomic_pointerreplace"
  let _ ← ptrArg w op p
  let succ ← atomicOrder w cfg op true true successOrder
  let fail ← atomicOrder w cfg op true false failureOrder
  if fail.ctorIdx > succ.ctorIdx then return ← atomicError w cfg "atomic_pointerreplace: invalid atomic ordering"
  let ety ← atomicPointerCheck w op p
  if !typeEgal [] ety (.dt w.wk.any []) && !(typeEgal [] (← typeOf w heap x) ety) then
    return ← typeError w op ety x
  let old ← pointerRef w heap cfg p (intVal w 1) (intVal w 1) (atomic := true)
  let ok ← identical w heap cfg old expected
  let heap' ← if ok then
      (·.2) <$> pointerSet w heap cfg p x (intVal w 1) (intVal w 1) (op := op) (atomic := true)
    else pure heap
  pure (← cmpSwapResult w heap' ety old ok, heap')

/-- src/runtime_intrinsics.c:jl_atomic_pointermodify. -/
def prepAtomicPointerModify (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config)
    (p f x order : Val) : Result ModifyPlan := do
  let op := "atomic_pointermodify"
  let _ ← ptrArg w op p
  let _ ← atomicOrder w cfg op true true order
  let ety ← atomicPointerCheck w op p
  let old ← pointerRef w heap cfg p (intVal w 1) (intVal w 1) (atomic := true)
  pure { op := f, old, rhs := x, form := .atomic_pointermodify, place := [p],
         pairTy := ← pairType w ety, heap, bindings }

/-- src/runtime_intrinsics.c:jl_atomic_fence. -/
def atomicFence (w : World) (cfg : Config) (order : Val) : Result Val := do
  let _ ← atomicOrder w cfg "fence" true true order
  pure (nothingVal w)

/-- src/builtins.c:jl_f_get_binding_type; src/module.c:jl_get_binding_type. -/
def getBindingType (w : World) (modVal varVal : Val) : Result Val := do
  let .module_ mod := modVal | typeError w "get_binding_type" (.dt w.wk.module_ []) modVal
  let .sym var := varVal | typeError w "get_binding_type" (.dt w.wk.symbol []) varVal
  let some (g, _) := w.globals.findEntry? (fun d => d.mod == mod && d.name == var)
    | return ← .gap ("unexported global binding: " ++ (w.modules[mod]?).getD "<module>" ++ "." ++ (w.symbols[var]?).getD "<symbol>")
  let any := Val.type_ (.dt w.wk.any [])
  match (w.globals[← importedFrom w (bindingFuel w) g]?).bind (·.binding) with
  | none => pure any
  | some b => match activePartition w.age b.partitions with
    | none => .gap "implicit import resolution"
    | some p =>
      if p.kind &&& 0xf != 2 then pure any else match p.restriction with
        | .value v => pure v
        | .none => pure any
        | .unexported r => .gap ("unexported binding type: " ++ r)
        | .binding _ => .gap "global binding partition with binding restriction"

/-- src/builtins.c:jl_f_setglobal and its kin check the orderings `order` and `failure`, then
src/module.c:jl_get_binding_wr, jl_check_binding_currently_writable: `mod.var` must be writable in the
current world. Returns its `Core.Binding` object, created on first use. -/
def writableBinding (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config)
    (op : String) (modVal varVal : Val) (order : AtomicOrder) (failure : AtomicOrder := order) :
    Result (Nat × Nat × Nat × Nat × JType × Heap × List (Nat × Nat)) := do
  let .module_ mod := modVal | typeError w op (.dt w.wk.module_ []) modVal
  let .sym var := varVal | typeError w op (.dt w.wk.symbol []) varVal
  if order == .nonAtomic then
    return ← atomicError w cfg (op ++ ": module binding cannot be written non-atomically")
  if failure == .nonAtomic then
    return ← atomicError w cfg (op ++ ": module binding cannot be accessed non-atomically")
  let modName := shortTypeName ((w.modules[mod]?).getD "<module>")
  let varName := (w.symbols[var]?).getD "<symbol>"
  let some (g, d) := w.globals.findEntry? (fun d => d.mod == mod && d.name == var)
    | return ← .gap ("unexported global binding: " ++ modName ++ "." ++ varName)
  let missing := "Global " ++ modName ++ "." ++ varName ++ " does not exist and cannot be assigned.\n" ++
    "Note: Julia 1.9 and 1.10 inadvertently omitted this error check (#56933).\n" ++
    "Hint: Declare it using `global " ++ varName ++ "` inside `" ++ modName ++ "` before attempting assignment."
  let ty ← match d.binding with
    | none => return ← errorResult w missing
    | some b => match activePartition w.age b.partitions with
      | none => return ← .gap "implicit import resolution"
      | some p =>
        let kind := p.kind &&& 0xf
        if kind == 2 then
          match p.restriction with
          | .value (.type_ t) => pure t
          | .none => pure (.dt w.wk.any [])
          | .unexported r => return ← .gap ("unexported binding type: " ++ r)
          | _ => return ← .gap "non-type binding restriction"
        else if kind == 8 then pure (.dt w.wk.any [])
        else if kind == 7 || kind == 9 then return ← errorResult w missing
        else if kind == 0 || kind == 1 || kind == 10 || kind == 11 then
          return ← errorResult w ("invalid assignment to constant " ++ modName ++ "." ++ varName ++
            ". This redefinition may be permitted using the `const` keyword.")
        else match p.restriction with
          | .binding g' => match w.globals[g']? with
            | some from_ =>
              let source := shortTypeName ((w.modules[from_.mod]?).getD "<module>") ++ "." ++ varName
              return ← errorResult w ("cannot assign a value to imported variable " ++ source ++
                (if from_.mod == mod then "" else " from module " ++ modName))
            | none => return ← .gap "unexported binding"
          | _ => return ← .gap "assignment to a constant that `using` brings in"
  let some (a, heap', bindings') ← bindingObject (bindingFuel w) w heap bindings true g
    | return ← .gap "failed to materialize Core.Binding"
  let some vi := bindingValueIdx w | return ← .gap "Core.Binding without value field"
  pure (mod, var, a, vi, ty, heap', bindings')

private def storeBindingValue (heap : Heap) (a vi : Nat) (x : Val) : Heap :=
  heap.modify a fun obj =>
    { obj with fields := obj.fields.set! vi (some x), unexported := obj.unexported.filter (·.1 != vi) }

/-- src/builtins.c:jl_f_setglobal; src/module.c:jl_checked_assignment. -/
def setGlobal (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config)
    (modVal varVal x : Val) (orderVal : Option Val := none) : Result BuiltinAction := do
  let op := "setglobal!"
  let order ← match orderVal with
    | none => pure AtomicOrder.release
    | some o => atomicOrder w cfg op false true o
  let (_, _, a, vi, ty, heap', bindings') ← writableBinding w heap bindings cfg op modVal varVal order
  if !(← isa w heap' x ty) then return ← typeError w op ty x
  pure (.foreign x (storeBindingValue heap' a vi x) bindings')

/-- src/builtins.c:jl_f_swapglobal; src/module.c:jl_checked_swap. -/
def swapGlobal (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config)
    (modVal varVal x : Val) (orderVal : Option Val := none) : Result (BuiltinAction × List (Nat × Nat)) := do
  let op := "swapglobal!"
  let order ← match orderVal with
    | none => pure AtomicOrder.release
    | some o => atomicOrder w cfg op true true o
  let (mod, var, a, vi, ty, heap', bindings') ← writableBinding w heap bindings cfg op modVal varVal order
  if !(← isa w heap' x ty) then return ← typeError w op ty x
  let some obj := heap'[a]? | return ← .gap "invalid Core.Binding address"
  let old ← obj.field vi
  let heap'' := storeBindingValue heap' a vi x
  match old with
  | some v => pure (.foreign v heap'' bindings', bindings')
  | none =>
    let e ← match w.typenames[w.wk.undefVarError]? with
      | some d =>
        if d.fieldTypes.length == 3 then exceptionVal w w.wk.undefVarError [.sym var, uintVal w w.age, .module_ mod]
        else if d.fieldTypes.length == 2 then exceptionVal w w.wk.undefVarError [.sym var, .module_ mod]
        else .gap "unsupported undefined-variable exception layout"
      | none => .gap "missing undefined-variable exception type"
    pure (.call (.builtin .throw) [e] heap'', bindings')

/-- src/builtins.c:jl_f_replaceglobal; src/module.c:jl_checked_replace. -/
def replaceGlobal (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config)
    (modVal varVal expected x : Val) (successVal failureVal : Option Val := none) : Result BuiltinAction := do
  let op := "replaceglobal!"
  let success ← match successVal with
    | none => pure AtomicOrder.release
    | some o => atomicOrder w cfg op true true o
  let failure ← match failureVal with
    | none => pure success
    | some o => atomicOrder w cfg op true false o
  if failure.ctorIdx > success.ctorIdx then return ← atomicError w cfg "invalid atomic ordering"
  let (mod, var, a, vi, ty, heap', bindings') ← writableBinding w heap bindings cfg op modVal varVal success failure
  if !(← isa w heap' x ty) then return ← typeError w op ty x
  let some obj := heap'[a]? | return ← .gap "invalid Core.Binding address"
  let some old ← obj.field vi | undefVar w var (.module_ mod)
  let ok ← identical w heap' cfg old expected
  let heap'' := if ok then storeBindingValue heap' a vi x else heap'
  pure (.foreign (← cmpSwapResult w heap'' ty old ok) heap'' bindings')

/-- src/builtins.c:jl_f_setglobalonce; src/module.c:jl_checked_assignonce. -/
def setGlobalOnce (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config)
    (modVal varVal x : Val) (successVal failureVal : Option Val := none) : Result BuiltinAction := do
  let op := "setglobalonce!"
  let success ← match successVal with
    | none => pure AtomicOrder.release
    | some o => atomicOrder w cfg op true true o
  let failure ← match failureVal with
    | none => pure success
    | some o => atomicOrder w cfg op true false o
  if failure.ctorIdx > success.ctorIdx then return ← atomicError w cfg "invalid atomic ordering"
  let (_, _, a, vi, ty, heap', bindings') ← writableBinding w heap bindings cfg op modVal varVal success failure
  if !(← isa w heap' x ty) then return ← typeError w op ty x
  let some obj := heap'[a]? | return ← .gap "invalid Core.Binding address"
  match ← obj.field vi with
  | none => pure (.foreign (boolVal w true) (storeBindingValue heap' a vi x) bindings')
  | some _ => pure (.foreign (boolVal w false) heap' bindings')

/-- src/builtins.c:jl_f_modifyglobal; src/module.c:jl_checked_modify. -/
def prepModifyGlobal (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config)
    (modVal varVal f x : Val) (orderVal : Option Val := none) : Result ModifyPlan := do
  let op := "modifyglobal!"
  let order ← match orderVal with
    | none => pure AtomicOrder.release
    | some o => atomicOrder w cfg op true true o
  let (mod, var, a, vi, ty, heap', bindings') ← writableBinding w heap bindings cfg op modVal varVal order
  let some obj := heap'[a]? | return ← .gap "invalid Core.Binding address"
  let some old ← obj.field vi | undefVar w var (.module_ mod)
  pure { op := f, old, rhs := x, form := .«modifyglobal!», place := [modVal, varVal],
         pairTy := ← pairType w ty, heap := heap', bindings := bindings' }

/-- The end of `form`, one of `modifyfield!`, `memoryrefmodify!`, `modifyglobal!` and
`atomic_pointermodify`: its function returned `new` for `old`. -/
private def modifyStore (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config)
    (form : Builtin) (old new : Val) (place : List Val) : Result BuiltinAction := do
  let op := form.name
  match form, place with
  | .«modifyfield!», [v, key] => writeField w heap cfg (.modify old) v key new
  | .«modifyfield!», [v, key, order] =>
    writeField w heap cfg (.modify old) v key new (← atomicOrder w cfg op true true order)
  | .«memoryrefmodify!», [ref, order, bc] =>
    let (elem, a, md, i, _, _) ← memoryAccess w heap cfg op true true ref order bc
    let heap' ← writeElement w heap op elem a md i new
    stillThere w heap cfg op (← readElement w cfg elem a md i) old
    pure (.value (nothingVal w) heap')
  | .atomic_pointermodify, [p] =>
    let (_, heap') ← pointerSet w heap cfg p new (intVal w 1) (intVal w 1) (op := op) (atomic := true)
    stillThere w heap cfg op (← pointerRef w heap cfg p (intVal w 1) (intVal w 1) (atomic := true)) old
    pure (.value (nothingVal w) heap')
  | .«modifyglobal!», [modVal, varVal] =>
    let (_, _, a, vi, ty, heap', bindings') ← writableBinding w heap bindings cfg op modVal varVal .release
    if !(← isa w heap' new ty) then return ← typeError w op ty new
    let some current ← (heap'[a]?).elim (.gap "invalid Core.Binding address") (·.field vi)
      | .gap "modifyglobal! of a global that lost its value"
    stillThere w heap' cfg op current old
    pure (.foreign (nothingVal w) (storeBindingValue heap' a vi new) bindings')
  | _, _ => .gap ("unmodelled arity: " ++ op)

/-- src/builtins.c:jl_f__compute_sparams. -/
def computeSparams (w : World) (heap : Heap) : List Val → Result Val
  | [] => .gap "_compute_sparams arity"
  | m :: rest => do
    let methodId ← if w.wk.method_ != 0 then pure w.wk.method_
      else match w.typenames.findKey? (fun d => d.name == "Core.Method") with
        | some n => pure n
        | none => .gap "missing Core.Method type declaration"
    let mt := JType.dt methodId []
    let obj ← match m with
      | .obj a => match heap[a]? with
        | some o => match o.ty with
          | .dt k _ => if k == methodId then pure o else typeError w "_compute_sparams" mt m
          | _ => typeError w "_compute_sparams" mt m
        | none => .gap "invalid heap address"
      | _ => typeError w "_compute_sparams" mt m
    let sig ← match ← namedField w obj "sig" with
      | some (.type_ t) => pure t
      | _ => .gap "Method without a signature type"
    match ← matchSignature w heap sig rest with
    | some sparams => pure (.svec sparams)
    | none => pure (.svec [])

/-- src/builtins.c:jl_f_isdefined and jl_f_isdefinedglobal on a module:
src/module.c:jl_boundp, following imports when `imports` holds. The ordering defaults to
`unordered`, and a non-atomic one is an error. -/
def moduleBound (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config) (m n : Nat)
    (imports : Bool) (order : AtomicOrder) : Result Bool := do
  if order == .nonAtomic then return ← atomicError w cfg "isdefined: module binding cannot be accessed non-atomically"
  match w.globals.findEntry? (fun d => d.mod == m && d.name == n) with
  | some (g, d) =>
    -- A global never loses its value.
    if (if imports then d.bound else d.boundHere) then return true
    let owner ← importedFrom w (bindingFuel w) g
    pure ((imports || owner == g) && (writtenGlobal? w heap bindings owner).isSome)
  | none => .gap "unexported global definedness"

/-- src/builtins.c:jl_f_isdefined. Nonexistent fields are false rather than bounds errors. -/
def isDefined (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config) (v key : Val)
    (order : AtomicOrder := .unspecified) : Result Bool := do
  if let .module_ m := v then
    match key with
    | .sym n => return ← moduleBound w heap bindings cfg m n true order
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
    match fieldValue w heap cfg v t i with
    | .ok _ => pure true
    | .thrown e@(.struct_ (.dt n _) _) =>
      if n == w.wk.undefRefError then pure false else .thrown e
    | .thrown e => .thrown e
    | .gap s => if s == unwrittenGap then pure true else .gap s
    | .ub s => .ub s
  | none =>
    if order == .unspecified then pure false
    else atomicError w cfg "isdefined: atomic ordering cannot be specified for nonexistent field"

/-- src/builtins.c:jl_f_isdefinedglobal. -/
def isDefinedGlobal (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config) (m key : Val)
    (allowImport order : Option Val) : Result Bool := do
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
  moduleBound w heap bindings cfg mod n imports order

/-- src/builtins.c:jl_f__apply_iterate: the values a Tuple, NamedTuple or SimpleVector
(field by field), or a `GenericMemory` or `Array` (element by element) splats into;
`none` for any other iterable, which Julia splats by calling `iterate`. -/
def splatDirect (w : World) (heap : Heap) (cfg : Config) (a : Val) : Result (Option (List Val)) :=
  match a with
  | .struct_ (.dt n _) fs => .ok (if n == w.wk.tuple || n == w.wk.namedTuple then some fs else none)
  | .svec fs => .ok (some fs)
  | .pointer t .. => if isPointerType w t then .ok none else .gap addressChoiceGap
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
    if containsAddress name || containsAddress lb || containsAddress ub then return ← .gap addressChoiceGap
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
for every translated method; unsupported native operations stay model gaps. `fuse` is
the choice for a `muladd` (`Config.fusedMuladd`), and `bindings` is `State.bindings`. -/
def builtin (w : World) (heap : Heap) (cfg : Config) (op : Builtin) (args : List Val)
    (fuse : Option Bool) (bindings : List (Nat × Nat)) : Result BuiltinAction := do
  if (LocalOp.builtin op).unsupported && cfg.localOnly then return ← .gap ("nonlocal builtin: " ++ op.name)
  let finish := fun r => r.bind (fun v => pure (BuiltinAction.value v heap))
  -- A type query or field projection need not inspect the payload of an
  -- unknown field. In particular, a view may expose just one field at a time.
  match op, args with
  | .«===», [_, _] | .typeof, [_] | .isa, [_, .type_ _] | .typeassert, [_, .type_ _]
  | .tuple, _ | .svec, _ | .memorynew, _ => pure ()
  | .getfield, _ :: rest | .getproperty, _ :: rest | ._svec_ref, _ :: rest =>
    if containAddresses rest then return ← .gap addressChoiceGap
  | _, _ =>
    if containAddresses args then return ← finish (intrinsic w heap cfg op args fuse)
  match op,args with
  | .«===»,[a,b] => finish (do pure (boolVal w (← identical w heap cfg a b)))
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
  | .throw_methoderror,f::as => methodError w heap f as
  | .tuple,as => finish (tupleVal w heap as)
  | .svec,as => finish (.ok (.svec as))
  | ._expr,head::as => do let (v,h) ← newExpr w heap cfg head as; pure (.value v h)
  | .getfield,[v,k] | .getproperty,[v,k] => finish (getField w heap bindings cfg v k)
  | .getfield,[v,k,b] | .getproperty,[v,k,b] =>
    match asBool w b with
    | some check => finish (withBoundscheck w check (getField w heap bindings cfg v k))
    | none => finish (do getField w heap bindings cfg v k (← atomicOrder w cfg "getfield" true false b))
  | .getfield,[v,k,o,b] | .getproperty,[v,k,o,b] => finish (do
    match o with
    | .sym _ => pure ()
    | _ => return ← typeError w "getfield" (.dt w.wk.symbol []) o
    let some check := asBool w b | typeError w "getfield" (.dt w.wk.bool []) b
    withBoundscheck w check (getField w heap bindings cfg v k (← atomicOrder w cfg "getfield" true false o)))
  | .modifyStore, .builtin form :: old :: new :: place => modifyStore w heap bindings cfg form old new place
  | .«setfield!»,[v,k,x] | .«setproperty!»,[v,k,x] => writeField w heap cfg .set v k x
  | .«setfield!»,[v,k,x,o] | .«setproperty!»,[v,k,x,o] =>
    writeField w heap cfg .set v k x (← atomicOrder w cfg "setfield!" false true o)
  | .«swapfield!»,[v,k,x] => writeField w heap cfg .swap v k x
  | .«swapfield!»,[v,k,x,o] =>
    writeField w heap cfg .swap v k x (← atomicOrder w cfg "swapfield!" true true o)
  | .«replacefield!»,[v,k,e,x] => replaceField w heap cfg v k e x
  | .«replacefield!»,[v,k,e,x,o] => replaceField w heap cfg v k e x (some o)
  | .«replacefield!»,[v,k,e,x,o,f] => replaceField w heap cfg v k e x (some o) (some f)
  | .«setfieldonce!»,[v,k,x] => setFieldOnce w heap cfg v k x
  | .«setfieldonce!»,[v,k,x,o] => setFieldOnce w heap cfg v k x (some o)
  | .«setfieldonce!»,[v,k,x,o,f] => setFieldOnce w heap cfg v k x (some o) (some f)
  | .nfields,[v] => finish (do
    let t ← typeOf w heap v
    pure (intVal w (← fieldTypes w t).length))
  | .fieldtype,[.type_ t,k] => finish (do
    let fs ← fieldTypes w t
    let i ← fieldIndex w "fieldtype" (.type_ t) t fs.length k
    match fs[i]? with | some f => pure (.type_ f) | none => .gap "missing field type")
  | .isdefined,[v,k] => finish (do pure (boolVal w (← isDefined w heap bindings cfg v k)))
  | .isdefined,[v,k,o] => finish (do
    let order ← atomicOrder w cfg "isdefined" true false o
    pure (boolVal w (← isDefined w heap bindings cfg v k order)))
  | .isdefinedglobal,[m,k] => finish (do pure (boolVal w (← isDefinedGlobal w heap bindings cfg m k none none)))
  | .isdefinedglobal,[m,k,b] => finish (do pure (boolVal w (← isDefinedGlobal w heap bindings cfg m k (some b) none)))
  | .isdefinedglobal,[m,k,b,o] =>
    finish (do pure (boolVal w (← isDefinedGlobal w heap bindings cfg m k (some b) (some o))))
  | .ifelse,[cond,a,b] => finish (match asBool w cond with
    | some c => pure (if c then a else b)
    | none => typeError w "ifelse" (.dt w.wk.bool []) cond)
  | .sizeof,[v] => finish (do pure (intVal w (← sizeOf w heap v)))
  | .apply_type,.type_ t::as => finish (applyType w t as cfg)
  | .getglobal,[.module_ m,.sym n] => finish (getGlobalByName w heap bindings m n)
  | .getglobal,[.module_ m,.sym n,o] => finish (do
    let ord ← atomicOrder w cfg "getglobal" true false o
    if ord == .nonAtomic then return ← atomicError w cfg "getglobal: module binding cannot be read non-atomically"
    getGlobalByName w heap bindings m n)
  | .get_binding_type,[m,k] => finish (getBindingType w m k)
  | ._compute_sparams,as => finish (computeSparams w heap as)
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
  | .«memoryrefswap!»,[r,x,o,b] => memoryRefSwap w heap cfg r x o b
  | .«memoryrefreplace!»,[r,e,x,o,f,b] => memoryRefReplace w heap cfg r e x o f b
  | .«memoryrefsetonce!»,[r,x,o,f,b] => do let (v,h) ← memoryRefSetOnce w heap cfg r x o f b; pure (.value v h)
  | .memoryref_isassigned,[r,o,b] => finish (memoryRefIsAssigned w heap cfg r o b)
  | .atomic_pointerref,[p,o] => finish (atomicPointerRef w heap cfg p o)
  | .atomic_pointerset,[p,x,o] => do let (v,h) ← atomicPointerSet w heap cfg p x o; pure (.value v h)
  | .atomic_pointerswap,[p,x,o] => do let (v,h) ← atomicPointerSwap w heap cfg p x o; pure (.value v h)
  | .atomic_pointerreplace,[p,e,x,o,f] => do let (v,h) ← atomicPointerReplace w heap cfg p e x o f; pure (.value v h)
  | .atomic_fence,[o] => finish (atomicFence w cfg o)
  | ._structtype, _ | ._abstracttype, _ | ._primitivetype, _ | .«_typebody!», _
  | .«_setsuper!», _ | ._equiv_typedef, _ | ._defaultctors, _ | ._import, _
  | ._using, _ | .declare_const, _ | .declare_global, _ =>
    .gap (op.name ++ ": top-level type, method or module definition is not modelled")
  | .finalizer, _ => .gap "finalizer: garbage-collector finalizers are not modelled"
  -- src/runtime_intrinsics.c:jl_cglobal returns the address of the C global
  -- with the requested element type. Each lookup aliases the same memory.
  | .cglobal,[.sym name,.type_ t] => do
    let some a := w.cGlobals.lookup name
      | return ← .gap ("unexported C global: " ++ (w.symbols[name]?).getD "<symbol>")
    let pt := JType.dt w.wk.ptr [.ty t]
    if !(← isConcrete w pt) then return ← errorResult w "cglobal: type argument not concrete"
    pure (.value ((Pointer.object a).val pt) heap)
  | .pointerref,[p,i,a] => finish (pointerRef w heap cfg p i a)
  | .pointerset,[p,x,i,a] => do let (v,h) ← pointerSet w heap cfg p x i a; pure (.value v h)
  | .add_ptr,[p,o] => finish (pointerOffset w cfg "add_ptr" false p o)
  | .sub_ptr,[p,o] => finish (pointerOffset w cfg "sub_ptr" true p o)
  | _,_ => finish (intrinsic w heap cfg op args fuse)

end J2L
