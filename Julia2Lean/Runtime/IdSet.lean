import Julia2Lean.Runtime.Builtins

namespace J2L
namespace IdentitySet

/-- src/builtins.c:jl_object_id_, jl_object_id__cold and immut_id_. A zero-size
immutable hashes to the complement of its type hash. Mutable structs allocated
during this call are outside the system image and hash their addresses
(`Config.addressChoice`). -/
def hash (w : World) (heap : Heap) (cfg : Config) (v : Val) : Result Nat := do
  let h ← match v with
    | .type_ t@(.dt ..) => pure (← typeInfo w t).objectId
    | .typeName n => pure ((w.typenames[n]?.bind (·.metadata)).bind (·.objectId))
    | .sym n => pure w.symbolObjectIds[n]?
    | .struct_ t [] => do
      let info ← typeInfo w t
      if (← layoutWord info 0) != 0 then return ← .gap "identity hash of a nonempty struct"
      pure (info.objectId.map fun h => (~~~(UInt64.ofNat h)).toNat)
    | .obj a => do
      -- src/builtins.c:jl_object_id_ uses the shared instance's real address.
      if (emptyMemoryType w heap a).isSome then return ← .gap emptyAddressGap
      let .dt n _ ← typeOf w heap v | return ← .gap "identity hash without a concrete type"
      if a < w.heap.length || (w.typenames[n]?.map (·.kind)) != some (.struct_ true) then
        return ← .gap "identity hash of a session or special object"
      pure (some (int64Hash (← cfg.addressNumber (.object a))))
    | .type_ t => .gap ("identity hash of type: " ++ typeLabel w 5 t)
    | .bits .. => .gap "identity hash of a primitive value"
    | .pointer t .. =>
      if isPointerType w t then .gap "identity hash of a primitive value"
      else .gap "identity hash of a pointer-derived value"
    | .struct_ .. => .gap "identity hash of a nonempty struct"
    | .tvar _ => .gap "identity hash of a TypeVar"
    | .str _ => .gap "identity hash of a String"
    | .svec _ => .gap "identity hash of a SimpleVector"
    | .module_ _ => .gap "identity hash of a Module"
    | .builtin b => .gap ("identity hash of builtin " ++ b.name)
  match h with
  | some h => pure h
  | none => .gap "unexported identity hash"

/-- The memory object passed to the identity-set C functions. -/
def memory (heap : Heap) (v : Val) : Result (Nat × HeapObject × MemoryData) := do
  let .obj a := v | .gap "identity set argument is not a memory object"
  let some (o, m) := memoryObject heap a | .gap "identity set argument has no memory"
  pure (a, o, m)

/-- src/idset.c: boxed key storage, including NULL slots. -/
def keyAt (heap : Heap) (keys : Val) (i : Nat) : Result (Option Val) := do
  let (_, _, m) ← memory heap keys
  let .boxed := m.storage | .gap "identity set keys are not boxed"
  if i ≥ m.length then return none
  pure (m.cells.refs[8 * i]?)

def setKey (heap : Heap) (keys : Val) (i : Nat) (v : Option Val) : Result Heap := do
  let (a, _, m) ← memory heap keys
  let .boxed := m.storage | .gap "identity set keys are not boxed"
  if i ≥ m.length then return ← .ub "identity set key write outside memory"
  setMemory heap a { m with cells := m.cells.setRef (8 * i) v }

/-- src/smallintset.c:jl_intref_acquire and jl_intset_release. -/
def width (w : World) (o : HeapObject) (m : MemoryData) : Result Nat := do
  let (_, elem) ← memoryParts w o.ty
  let some b := primitiveWidth w elem | .gap "identity set indices are not primitive"
  let .dt n [] := elem | .gap "identity set index type"
  let name := (w.typenames[n]?.map (·.name)).getD ""
  if !(["Core.UInt8", "Core.UInt16", "Core.UInt32"].contains name) then
    return ← .gap "identity set index memory is not UInt8, UInt16 or UInt32"
  if m.storage.elsize != b / 8 then return ← .gap "identity set index layout"
  pure b

def indexAt (w : World) (heap : Heap) (cfg : Config) (idxs : Val) (i : Nat) : Result Nat := do
  let (a, o, m) ← memory heap idxs
  let b ← width w o m
  if i ≥ m.length then return ← .ub "identity set index read outside memory"
  (memoryRegion cfg a m).load (i * (b / 8)) (b / 8)

def setIndex (w : World) (heap : Heap) (idxs : Val) (i v : Nat) : Result Heap := do
  let (a, o, m) ← memory heap idxs
  let b ← width w o m
  if i ≥ m.length then return ← .ub "identity set index write outside memory"
  setMemory heap a { m with cells := ← m.cells.store (i * (b / 8)) (b / 8) v }

def probeCount (size : Nat) : Nat := min size ((if size ≤ 1024 then 16 else size / 64) + 1)

/-- src/smallintset.c:jl_smallintset_lookup with src/idset.c:idset_eq. The
all-ones entry is a tombstone; zero ends the search. -/
def lookup (w : World) (heap : Heap) (cfg : Config) (keys idxs key : Val) (pop : Bool) : Result (Int × Heap) := do
  let (_, o, m) ← memory heap idxs
  if m.length == 0 then return (-1, heap)
  let b ← width w o m
  let start := (← hash w heap cfg key) &&& (m.length - 1)
  let mut slot := start
  for _ in [:probeCount m.length] do
    let v ← indexAt w heap cfg idxs slot
    if v == 0 then return (-1, heap)
    if v != 2^b - 1 then
      if let some x ← keyAt heap keys (v - 1) then
        if ← identical w heap cfg x key then
          let heap ← if pop then setIndex w heap idxs slot (2^b - 1) else pure heap
          let heap ← if pop then setKey heap keys (v - 1) none else pure heap
          return (Int.ofNat (v - 1), heap)
    slot := (slot + 1) &&& (m.length - 1)
    if slot == start then break
  pure (-1, heap)

/-- src/smallintset.c:smallintset_insert_. -/
def insertSlot (w : World) (heap : Heap) (cfg : Config) (keys idxs : Val) (v : Nat) : Result (Option Heap) := do
  let (_, _, m) ← memory heap idxs
  if m.length ≤ 1 then return none
  let some key ← keyAt heap keys (v - 1) | .gap "identity set hash of a NULL key"
  let start := (← hash w heap cfg key) &&& (m.length - 1)
  let (_, o, _) ← memory heap idxs
  let tombstone := 2^(← width w o m) - 1
  let mut slot := start
  for _ in [:probeCount m.length] do
    let old ← indexAt w heap cfg idxs slot
    if old == 0 || old == tombstone then return some (← setIndex w heap idxs slot v)
    slot := (slot + 1) &&& (m.length - 1)
    if slot == start then break
  pure none

/-- src/smallintset.c:jl_alloc_int_1d: choose the element width from the largest
stored index, allocate memory, and clear it. -/
def allocIndices (w : World) (heap : Heap) (cfg : Config) (np len : Nat) : Result (Val × Heap) := do
  if np ≥ 0x7fffffff then return ← .ub "identity set index exceeds the C assertion"
  let name := if np < 0xff then "Core.UInt8" else if np < 0xffff then "Core.UInt16" else "Core.UInt32"
  let some (t, _) := w.dataTypes.find? (fun (t, _) => match t with
    | .dt k [.val (.sym kind), .ty (.dt n []), _] =>
      k == w.wk.genericMemory && w.symbols[kind]? == some "not_atomic" &&
        (w.typenames[n]?.map (·.name)) == some name
    | _ => false) | .gap ("unexported identity set index memory: " ++ name)
  let (v, heap) ← memoryNew w heap cfg (.type_ t) (intVal w len)
  let (a, _, m) ← memory heap v
  let cells := (List.range (m.length * m.storage.elsize)).foldl (fun c i => writeLE c i 1 0) m.cells
  pure (v, ← setMemory heap a { m with cells })

/-- src/smallintset.c:smallintset_rehash. Failed probe placement doubles the
new table and restarts, retaining the old table's slot order. -/
def rehash (fuel : Nat) (w : World) (heap : Heap) (cfg : Config) (keys idxs : Val) (size np : Nat) : Result (Val × Heap) := do
  match fuel with
  | 0 => .gap "identity set rehash allocation limit"
  | fuel+1 =>
    let (_, o, old) ← memory heap idxs
    let b ← width w o old
    let mut entries := []
    let mut largest := np
    for i in [:old.length] do
      let v ← indexAt w heap cfg idxs i
      if v != 0 && v != 2^b - 1 then
        entries := v :: entries
        largest := max largest v
    let (new, heap) ← allocIndices w heap cfg (largest + 1) size
    let mut heap := heap
    for v in entries.reverse do
      match ← insertSlot w heap cfg keys new v with
      | some h => heap := h
      | none => return ← rehash fuel w heap cfg keys idxs (size * 2) np
    pure (new, heap)

/-- src/smallintset.c:jl_smallintset_insert. -/
def insert (fuel : Nat) (w : World) (heap : Heap) (cfg : Config) (keys idxs : Val) (i : Nat) : Result (Val × Heap) := do
  match fuel with
  | 0 => .gap "identity set insertion allocation limit"
  | fuel+1 =>
    let (_, o, m) ← memory heap idxs
    let (idxs, heap) ← if i + 1 ≥ 2^(← width w o m) - 1 then rehash 64 w heap cfg keys idxs m.length (i + 1) else pure (idxs, heap)
    match ← insertSlot w heap cfg keys idxs (i + 1) with
    | some h => pure (idxs, h)
    | none =>
      let (_, _, m) ← memory heap idxs
      let size := if m.length < 32 then 32 else if m.length ≥ 2^19 || m.length ≤ 2^8 then m.length * 2 else m.length * 4
      let (idxs, heap) ← rehash 64 w heap cfg keys idxs size 0
      insert fuel w heap cfg keys idxs i

/-- src/idset.c:jl_idset_put_key and idset_compact: trim NULL suffixes, compact
when full, grow at two-thirds occupancy, and write the signed index through newidx. -/
def putKey (w : World) (heap : Heap) (cfg : Config) (keys key p : Val) : Result (Val × Heap) := do
  let (_, o, m) ← memory heap keys
  let mut i := m.length
  for k in [:m.length] do
    if (← keyAt heap keys (m.length - 1 - k)).isSome then break
    i := i - 1
  let mut result := Int.ofNat i
  let mut heap := heap
  let mut keys := keys
  if i == m.length then
    let mut j := 0
    let mut moved := false
    for k in [:m.length] do
      if let some v ← keyAt heap keys k then
        if k != j then
          moved := true
          heap ← setKey heap keys j (some v)
          heap ← setKey heap keys k none
        j := j + 1
    i := j
    if moved then result := -(Int.ofNat j) - 1
    if i ≥ m.length / 3 * 2 then
      let len := if m.length < 4 then 4 else m.length * 3 / 2
      let (new, h) ← memoryNew w heap cfg (.type_ o.ty) (intVal w len)
      heap := h
      for k in [:i] do heap ← setKey heap new k (← keyAt heap keys k)
      keys := new
  heap ← setKey heap keys i (some key)
  let p := (← pointerArg w cfg p).val (.dt w.wk.ptr [.ty (.dt w.wk.int64 [])])
  let (_, h) ← pointerSet w heap cfg p (intVal w result) (intVal w 1) (intVal w 8)
  pure (keys, h)

end IdentitySet

/-- src/idset.c entry points, using Julia's key storage and small-integer hash table. -/
def cFunctionWithIdSet (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config)
    (name : String) (ret : JType) (args : List Val) : Result (Val × Heap × List (Nat × Nat)) := do
  if (LocalOp.foreign name).unsupported && cfg.localOnly then return ← .gap ("nonlocal foreign call: " ++ name)
  if containAddresses args then return ← .gap addressChoiceGap
  let (v, h) ← match name, args with
    | "jl_object_id", [key] => do pure (uintVal w (← IdentitySet.hash w heap cfg key), heap)
    | "jl_idset_peek_bp", [keys, idxs, key] => do
      let (i, h) ← IdentitySet.lookup w heap cfg keys idxs key false
      pure (intVal w i, h)
    | "jl_idset_pop", [keys, idxs, key] => do
      let (i, h) ← IdentitySet.lookup w heap cfg keys idxs key true
      pure (intVal w i, h)
    | "jl_idset_put_key", [keys, key, p] => IdentitySet.putKey w heap cfg keys key p
    | "jl_idset_put_idx", [keys, idxs, i] => do
      let i ← int64Arg w "jl_idset_put_idx" i
      if i ≥ 0 then IdentitySet.insert 64 w heap cfg keys idxs i.toNat
      else
        let (a, _, m) ← IdentitySet.memory heap idxs
        let mut h ← setMemory heap a { m with cells := (List.range m.extent).foldl (fun c k => writeLE c k 1 0) m.cells }
        let mut idxs := idxs
        for k in [:i.natAbs] do
          if (← IdentitySet.keyAt h keys k).isSome then
            let (v, next) ← IdentitySet.insert 64 w h cfg keys idxs k
            idxs := v
            h := next
        pure (idxs, h)
    | _, _ => return ← cFunction w heap bindings cfg name ret args
  pure (v, h, bindings)

end J2L
