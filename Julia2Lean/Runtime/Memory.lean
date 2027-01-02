import Julia2Lean.Runtime.Intrinsics
import Julia2Lean.Runtime.Strtod
import Julia2Lean.Runtime.Unicode
import Julia2Lean.Runtime.Crc32c

/-!
`GenericMemory`, `GenericMemoryRef`, raw pointers and the C functions that copy
memory (src/genericmemory.c, src/builtins.c, src/runtime_intrinsics.c).

A memory object keeps its elements the way Julia lays them out: a boxed element is a
reference in a pointer slot; any other element is bytes, with pointer slots for its
reference fields. So `unsafe_load`, `reinterpret` and `memmove` see the bytes Julia
would. Element sizes, field offsets and storage kinds are Julia's own layout data
exported in `World.dataTypes`.
-/

namespace J2L

/-- src/rtutils.c:jl_bounds_error. -/
def boundsError (w : World) (v i : Val) : Result α :=
  raise w w.wk.boundsError [v,i]

/-- The gap of a run without `Config.uninitializedByte` that needs such a byte. -/
def unwrittenGap : String := "reading memory that nothing has written"

/-- Read access to a region of memory by byte offset: the value of each byte, the
reference in each pointer slot and the address in each word that holds one
(`Cells.addresses`). `filled` says whether bytes that nothing has written have a value. -/
structure Region where
  byte : Nat → Nat
  filled : Bool
  ref : Nat → Option Val
  address : Nat → Option (Allocation × Offset)
  cfg : Config
  bytes : IdMap UInt8 := .empty

def Config.unwrittenByte (cfg : Config) (addr k : Nat) : Nat :=
  match cfg.uninitializedByte with
  | some f => f addr k % 256
  | none => 0

/-- src/genericmemory.c:_new_genericmemory_. Memory of a `zeroinit` type reads zero
where never written; other memory is uninitialized, a configuration choice keyed by
the address of the object that holds the data. -/
def memoryRegion (cfg : Config) (addr : Nat) (m : MemoryData) : Region :=
  { byte := fun k => match m.cells.bytes[k]? with
      | some b => b.toNat
      | none => if m.zeroinit then 0 else cfg.unwrittenByte (m.base addr) k
    filled := m.zeroinit || cfg.uninitializedByte.isSome
    ref := fun k => m.cells.refs[k]?
    address := fun k => m.cells.addresses[k]?
    cfg := { cfg with localOnly := false, assumeMemory := false }
    bytes := m.cells.bytes }

/-- The cells `c` of the object at heap address `addr`. -/
def cellsRegion (cfg : Config) (addr : Nat) (c : Cells) : Region :=
  { byte := fun k => match c.bytes[k]? with | some b => b.toNat | none => cfg.unwrittenByte addr k
    filled := cfg.uninitializedByte.isSome
    ref := fun k => c.refs[k]?
    address := fun k => c.addresses[k]?
    cfg := { cfg with localOnly := false, assumeMemory := false }
    bytes := c.bytes }

/-- `n` as `count` little-endian bytes from offset `base`. -/
def writeLE (c : Cells) (base count n : Nat) : Cells :=
  match count with
  | 0 => c
  | k+1 => writeLE { c with bytes := c.bytes.insert base (UInt8.ofNat (n % 256)) } (base+1) k (n / 256)

def readLE (r : Region) (base count : Nat) : Nat :=
  match count with
  | 0 => 0
  | k+1 => r.byte base + 256 * readLE r (base+1) k

/-- The offsets of the eight-byte words that overlap the `count` bytes at `base`.
References and addresses occupy whole words. -/
def wordsOf (base count : Nat) : List Nat :=
  if count == 0 then []
  else (List.range ((base % 8 + count + 7) / 8)).map fun i => base - base % 8 + 8 * i

def partialPointerGap : String := "reading or writing part of a reference or pointer stored in memory"

/-- `c` before raw bytes replace the `count` bytes at `base`, which ends the references
and addresses there. -/
def Cells.release (c : Cells) (base count : Nat) : Result Cells :=
  match c.refs, c.addresses with
  | .empty, .empty => .ok c
  | _, _ => (wordsOf base count).foldlM (init := c) fun c k =>
    if (c.refs[k]?).isNone && (c.addresses[k]?).isNone then Result.ok c
    else if base ≤ k && k + 8 ≤ base + count then
      Result.ok { c with refs := c.refs.set k none, addresses := c.addresses.set k none }
    else Result.gap partialPointerGap

/-- Store the number `n` as `count` raw bytes at `base`. -/
def Cells.store (c : Cells) (base count n : Nat) : Result Cells := do
  pure (writeLE (← c.release base count) base count n)

/-- Store the reference `v`, or NULL, in the word at `base`. -/
def Cells.setRef (c : Cells) (base : Nat) (v : Option Val) : Cells :=
  let c := if v.isNone && (c.bytes[base]?).isSome then writeLE c base 8 0 else c
  { c with
    refs := c.refs.set base v
    addresses := if (c.addresses[base]?).isSome then c.addresses.set base none else c.addresses }

/-- Record that the word at `base`, just stored, holds the `Ptr` value `p`. -/
def Cells.markAddress (c : Cells) (base : Nat) (p : Allocation × Offset) : Result Cells :=
  if base % 8 == 0 then .ok { c with addresses := c.addresses.insert base p }
  else .gap "a pointer stored at an address that is not a multiple of 8"

/-- Whether the `count` bytes at `base` are free of references and addresses. -/
def Region.plain (r : Region) (base count : Nat) : Bool :=
  let free := fun (k : Nat) => (r.ref k).isNone && (r.address k).isNone
  if 0 < count && base % 8 + count ≤ 8 then free (base - base % 8) else (wordsOf base count).all free

/-- The byte at `k` as a number. A stored pointer's bytes are those of its numeric address. -/
def Region.loadByte (r : Region) (k : Nat) : Result Nat :=
  match r.ref (k - k % 8), r.address (k - k % 8) with
  | none, none => if r.filled || (r.bytes[k]?).isSome then .ok (r.byte k) else .gap unwrittenGap
  | none, some (a, x) => do pure ((← r.cfg.addressNumber (.addr a x)) / 256 ^ (k % 8) % 256)
  | some _, _ => .gap "reading a reference stored in memory as a number"

private def allBytes (bytes : IdMap UInt8) (base count : Nat) : Bool :=
  match count with
  | 0 => true
  | k+1 => (bytes[base]?).isSome && allBytes bytes (base+1) k

/-- Whether the `count` bytes at `base` all have a value. -/
def Region.known (r : Region) (base count : Nat) : Bool := r.filled || allBytes r.bytes base count

/-- The `count` bytes at `base` as a little-endian number. -/
def Region.load (r : Region) (base count : Nat) : Result Nat :=
  match r.plain base count with
  | true =>
    if allBytes r.bytes base count then .ok (readLE (cellsRegion {} 0 { bytes := r.bytes }) base count)
    else if r.filled then .ok (readLE r base count)
    else .gap unwrittenGap
  | false => do
    let bytes ← (List.range count).mapM fun k => r.loadByte (base + k)
    pure (bytes.foldr (fun b n => b + 256 * n) 0)

/-- The value of the `Ptr` stored at `base`. -/
def Region.loadPointer (r : Region) (base : Nat) : Result Pointer :=
  match r.address base with
  | some (a, x) => .ok (.addr a x)
  | none => do r.cfg.numberPointer (← r.load base 8)

/-- The reference stored at `base`, `none` for NULL. Storage for references starts as NULL. -/
def Region.reference (r : Region) (base : Nat) : Result (Option Val) :=
  match r.ref base with
  | some v => .ok (some v)
  | none => do
    if (r.bytes[base]?).isNone then pure none
    else if (← r.load base 8) == 0 then pure none
    else .gap "reading a number stored in memory as a reference to an object"

def dataTypeFlags (info : DataTypeInfo) : Result Nat :=
  match info.flags with
  | .bits _ _ b => .ok b.toNat
  | _ => .gap "malformed DataType flags"

/-- src/datatype.c:jl_compute_field_offsets, as Julia computed it: how a value of the
concrete type `t` is stored inline. -/
def layoutOf (w : World) (fuel : Nat) (t : JType) : Result Layout :=
  match fuel with
  | 0 => .gap "inline layout nesting exhausted"
  | fuel+1 => match primitiveWidth w t with
    | some b => .ok (.bits t b)
    | none => do
      let info ← typeInfo w t
      let fts ← fieldTypes w t
      if info.fields.length != fts.length then return ← .gap "field layout does not match field types"
      let fields ← (info.fields.zip fts).mapM fun (d, ft) => do
        if d.isptr then return Layout.ref
        match ft with
        | .union ms => return .union d.size ms (← ms.mapM (layoutOf w fuel))
        | _ => layoutOf w fuel ft
      pure (.struct_ t (info.fields.map (·.offset)) fields)
termination_by structural fuel

/-- Trailing undefined reference fields are absent fields of a struct value
(`new` with fewer arguments); an undefined field before a defined one has no `Val`. -/
def definedPrefix : List (Option Val) → Option (List Val)
  | [] => some []
  | some v :: rest => (definedPrefix rest).map (v :: ·)
  | none :: rest => if rest.all Option.isNone then some [] else none

mutual
  /-- src/datatype.c:jl_new_bits. The value stored at `base`; `none` for a NULL
  reference. -/
  def decode (w : World) (r : Region) (base : Nat) (l : Layout) : Result (Option Val) :=
    match l with
    | .bits t width => match isPointerType w t with
      | false => do pure (some (.bits t width (BitVec.ofNat width (← r.load base ((width+7)/8)))))
      | true => do pure (some ((← r.loadPointer base).val t))
    | .ref => r.reference base
    | .struct_ t offsets fields => do
      match definedPrefix (← decodeFields w r base offsets fields) with
      | some vs => pure (some (.struct_ t vs))
      | none => .gap "undefined reference field before a defined field"
    | .union size _ members => do decodeMember w r base (← r.loadByte (base + size - 1)) members
  termination_by structural l

  def decodeFields (w : World) (r : Region) (base : Nat) (offsets : List Nat) (fs : List Layout) :
      Result (List (Option Val)) :=
    match fs, offsets with
    | [], _ => .ok []
    | l::fs, off::offs => do pure ((← decode w r (base+off) l) :: (← decodeFields w r base offs fs))
    | _::_, [] => .gap "field offsets do not match field layouts"
  termination_by structural fs

  def decodeMember (w : World) (r : Region) (base sel : Nat) (ms : List Layout) : Result (Option Val) :=
    match ms with
    | [] => .ub "isbits-union selector byte names no member"
    | l::ms => if sel == 0 then decode w r base l else decodeMember w r base (sel-1) ms
  termination_by structural ms
end

mutual
  /-- src/datatype.c:jl_assign_bits. Write the fields of `v` at `base`. The
  enclosing slot store clears padding before writing the fields. -/
  def encode (w : World) (heap : Heap) (base : Nat) (l : Layout) (v : Val) (c : Cells) : Result Cells :=
    match l with
    | .bits t width => match v with
      | .bits _ width' b =>
        if width == width' then c.store base ((width+7)/8) b.toNat
        else .gap "primitive value width does not match its layout"
      | .pointer _ a x => do
        if !isPointerType w t then return ← .gap addressChoiceGap
        (← c.store base 8 0).markAddress base (a, x)
      | _ => .gap "non-primitive value in a primitive slot"
    | .ref =>
      if containsAddress v then .gap addressChoiceGap
      else if base % 8 == 0 then .ok (c.setRef base (some v))
      else .gap "a reference stored at an address that is not a multiple of 8"
    | .struct_ _ offsets fields => match v with
      | .struct_ _ vs => encodeFields w heap base offsets fields vs c
      | _ => .gap "non-struct value in a struct slot"
    | .union size types members => do
      let t ← typeOf w heap v
      encodeMember w heap base size t v 0 types members c
  termination_by structural l

  def encodeFields (w : World) (heap : Heap) (base : Nat) (offsets : List Nat) (fs : List Layout)
      (vs : List Val) (c : Cells) : Result Cells :=
    match fs, offsets, vs with
    | [], _, _ => .ok c
    | l::fs, off::offs, v::vs => do encodeFields w heap base offs fs vs (← encode w heap (base+off) l v c)
    | l::fs, off::offs, [] =>
      let c := match l with
        | .ref => c.setRef (base+off) none
        | _ => c
      encodeFields w heap base offs fs [] c
    | _::_, [], _ => .gap "field offsets do not match field layouts"
  termination_by structural fs

  def encodeMember (w : World) (heap : Heap) (base size : Nat) (t : JType) (v : Val) (j : Nat)
      (types : List JType) (ms : List Layout) (c : Cells) : Result Cells :=
    match ms, types with
    | [], _ => .gap "value is not a member of the isbits union"
    | l::ms, m::types =>
      if typeEgal [] m t then do pure (writeLE (← encode w heap base l v c) (base+size-1) 1 j)
      else encodeMember w heap base size t v (j+1) types ms c
    | _::_, [] => .gap "union member types do not match member layouts"
  termination_by structural ms
end

mutual
  /-- The offsets of the bytes of the numbers in a layout without unions. `refOffsets` gives those of its references. -/
  def byteOffsets (l : Layout) : List Nat :=
    match l with
    | .bits _ n => List.range' 0 ((n + 7) / 8)
    | .struct_ _ offsets fields => byteOffsetsFields offsets fields
    | _ => []
  termination_by structural l

  def byteOffsetsFields (offsets : List Nat) (fs : List Layout) : List Nat :=
    match fs, offsets with
    | l :: fs, off :: offs => (byteOffsets l).map (off + ·) ++ byteOffsetsFields offs fs
    | _, _ => []
  termination_by structural fs
end

mutual
  /-- Byte offsets of the pointer slots of a layout, in increasing order. The first
  is Julia's `first_ptr`, which decides whether an element is assigned. -/
  def refOffsets (l : Layout) : List Nat :=
    match l with
    | .ref => [0]
    | .struct_ _ offsets fields => refOffsetsFields offsets fields
    | _ => []
  termination_by structural l

  def refOffsetsFields (offsets : List Nat) (fs : List Layout) : List Nat :=
    match fs, offsets with
    | l::fs, off::offs => (refOffsets l).map (off + ·) ++ refOffsetsFields offs fs
    | _, _ => []
  termination_by structural fs
end

/-- src/genericmemory.c:jl_memoryrefset and src/runtime_intrinsics.c:jl_pointerset
copy the value's padding too. Its contents are unspecified. Clear the space for
union fields here; `encodeMember` writes back the active fields and selector. -/
def padding (size : Nat) (l : Layout) : List Nat :=
  match l with
  | .ref => []
  | .bits _ n =>
    let written := (n + 7) / 8
    List.range' written (size - written)
  | _ =>
    let written := byteOffsets l
    let refs := refOffsets l
    (List.range size).filter fun k => !written.contains k && !refs.contains (k - k % 8)

def Cells.clearPadding (c : Cells) (base size : Nat) (l : Layout) : Cells :=
  { c with bytes := (padding size l).foldl (fun m k => m.set (base + k) none) c.bytes }

/-- After a padded store, an absent byte need no longer be an initial zero. -/
def ElementStorage.zeroAfterStore (st : ElementStorage) (zero : Bool) : Bool :=
  match st with
  | .boxed => zero
  | .inline n l => if (padding n l).isEmpty then zero else false
  | .union .. => false

/-- A `GenericMemoryRef` into isbits-union or zero-size elements holds the element
index; otherwise it holds the element's address. -/
def ElementStorage.byIndex : ElementStorage → Bool
  | .inline n _ => n == 0
  | .boxed => false
  | .union .. => true

/-- The address of the data of the memory object at heap address `a` and the size of an
element, or `none` if references into it hold indices. The kernel computes with numbers in
which no unknown occurs, so these do not mention the data. -/
def MemoryData.layout (md : MemoryData) (a : Nat) : Option (Nat × Nat) :=
  match md.storage, md.owner with
  | .inline 0 _, _ | .union .., _ => none
  | .inline (n+1) _, none => some (a, n+1)
  | .inline (n+1) _, some b => some (b, n+1)
  | .boxed, none => some (a, 8)
  | .boxed, some b => some (b, 8)

/-- src/genericmemory.c: `ptr_or_offset` holds a pointer for ordinary elements
and a raw element index for unions and zero-size elements. -/
def refPointer (md : MemoryData) (a i : Nat) : Pointer :=
  match md.layout a with
  | some (base, size) => .addr (.object base) ⟨size, i⟩
  | none => .raw i

/-- src/builtins.c:jl_f_memoryrefoffset. A reference built in element units
already has its index. Reinterpreted pointers may use another stride. -/
def refIndex (md : MemoryData) (a : Nat) (p : Val) : Result Nat :=
  match md.layout a, p with
  | some (base, size), .pointer _ (.object b) off =>
    if base != b then .gap "memory reference into another allocation"
    else if off.stride == size then .ok off.index
    else .ok (off.bytes / size)
  | none, .bits _ 64 i => .ok i.toNat
  | _, _ => .gap "invalid pointer or offset in a memory reference"

/-- The object at heap address `a` and its data. Memory whose data another object
holds (`owner`) sees that object's cells, initialization and write protection. -/
def memoryObject (heap : Heap) (a : Nat) : Option (HeapObject × MemoryData) :=
  match heap[a]? with
  | some o => o.memory.bind fun md => match md.owner with
    | none => some (o, md)
    | some b => (heap[b]?.bind (·.memory)).map fun d =>
      (o, { md with cells := d.cells, zeroinit := d.zeroinit, readOnly := d.readOnly })
  | none => none

/-- Store the cells of `m` (as `memoryObject` returned it, possibly modified) back where
they live: in the owner for owned memory. Writing a string literal's bytes is a gap. -/
def setMemory (heap : Heap) (a : Nat) (m : MemoryData) : Result Heap :=
  if m.readOnly then .gap "write to the bytes of a string literal"
  else match m.owner with
    | none => .ok (heap.modify a fun o => { o with memory := some m })
    | some b => .ok (heap.modify b fun o => { o with memory := o.memory.map ({ · with cells := m.cells }) })

/-- The kind symbol and element type of a `GenericMemory` or `GenericMemoryRef` type. -/
def memoryParts (w : World) (t : JType) : Result (Nat × JType) :=
  match t with
  | .dt n [.val (.sym kind), .ty elem, _] =>
    if n == w.wk.genericMemory || n == w.wk.genericMemoryRef then .ok (kind, elem)
    else .gap "not a memory type"
  | _ => .gap "not a memory type"

/-- src/genericmemory.c:jl_alloc_genericmemory: element storage and `zeroinit` from
the memory type's layout (element size, `arrayelem_isboxed`, `arrayelem_isunion`) and
its `DataType` flags. Atomic memory without per-element locks stores its elements the
same way; accessing atomic memory is a gap (`memoryAccess`). -/
def memoryStorage (w : World) (mtype : JType) : Result (ElementStorage × Bool) := do
  let (_, elem) ← memoryParts w mtype
  let info ← typeInfo w mtype
  let size ← layoutWord info 0
  let lflags ← layoutWord info 5
  let flags ← dataTypeFlags info
  if (lflags / 64) % 2 != 0 then return ← .gap "locked atomic GenericMemory"
  let storage ←
    if (lflags / 8) % 2 == 1 then pure ElementStorage.boxed
    else if (lflags / 16) % 2 == 1 then match elem with
      | .union ms => do
        pure (.union size ms (← ms.mapM fun m => if size == 0 then pure (.struct_ m [] []) else layoutOf w 64 m))
      | _ => .gap "isbits-union memory without a union element type"
    else if size == 0 then pure (.inline 0 (.struct_ elem [] []))
    else do pure (.inline size (← layoutOf w 64 elem))
  pure (storage, (flags / 16) % 2 == 1)

def int64Arg (w : World) (op : String) (v : Val) : Result Int :=
  match v with
  | .bits (.dt k []) 64 b => if k == w.wk.int64 then .ok b.toInt else typeError w op (.dt w.wk.int64 []) v
  | _ => typeError w op (.dt w.wk.int64 []) v

def boolArg (w : World) (op : String) (v : Val) : Result Bool :=
  match asBool w v with
  | some b => .ok b
  | none => typeError w op (.dt w.wk.bool []) v

/-- src/genericmemory.c and src/array.c: once the requested size is valid,
failure to obtain storage depends on the resources of the machine. -/
def outOfMemory (w : World) (cfg : Config) : Result α :=
  if cfg.assumeMemory then .gap outOfMemoryGap
  else match cfg.outOfMemoryException with
    | some k => raise w k []
    | none => .gap "missing OutOfMemoryError declaration"

/-- src/cgutils.cpp:emit_memorynew, which compiled code runs whenever the memory type
is known (as in Base's constructors); src/genericmemory.c:jl_alloc_genericmemory. The
size check is codegen's: it accepts 2^63 - 2 bytes, which the C builtin rejects. -/
def memoryNew (w : World) (heap : Heap) (cfg : Config) (t n : Val) : Result (Val × Heap) := do
  let op := "memorynew"
  if containsAddress t || containsAddress n then return ← .gap addressChoiceGap
  let mtype ← match t with
    | .type_ mt@(.dt k _) => if k == w.wk.genericMemory then pure mt else typeError w op (.dt w.wk.dataType []) t
    | _ => typeError w op (.dt w.wk.dataType []) t
  let nel ← match n with
    | .bits (.dt k []) 64 b => if k == w.wk.int64 then pure b.toInt else typeError w op (.dt w.wk.int64 []) n
    | _ => typeError w op (.dt w.wk.int64 []) n
  if !(← typeInfo w mtype).hasInstance then return ← .gap "GenericMemory type without an instance"
  let (storage, zeroinit) ← memoryStorage w mtype
  let fresh := fun (length : Nat) =>
    let a := heap.size
    let data : MemoryData := { storage, zeroinit, length }
    let obj : HeapObject :=
      { ty := mtype
        fields := #[some (intVal w length), some (ptrVal w (.object a))]
        memory := some data }
    Result.ok (Val.obj a, heap.push obj)
  -- Each fresh representative of DataType.instance is identical to the others
  -- (src/genericmemory.c:jl_alloc_genericmemory, src/cgutils.cpp:emit_memorynew).
  if nel == 0 then return ← fresh 0
  let count := nel.toNat
  let nbytes := count * storage.elsize + (match storage with | .union .. => count | _ => 0)
  if nel < 0 || (if storage.elsize == 0 then count else nbytes) > 2^63 - 2 then
    return ← raise w w.wk.argumentError [stringVal "invalid GenericMemory size: the number of elements is either negative or too large for system address width"]
  if nbytes > cfg.maxAllocation then
    return ← outOfMemory w cfg
  fresh count

/-- src/builtins.c:jl_f_memoryrefnew. Indices are converted to `size_t`, so index
arithmetic wraps modulo 2^64 exactly as in C. With bounds checking off, an
out-of-range index is undefined behaviour. -/
def memoryRefNew (w : World) (heap : Heap) (cfg : Config) (args : List Val) : Result Val := do
  let op := "memoryrefnew"
  let refType := fun (t : JType) => match t with
    | .dt _ ps => Result.ok (JType.dt w.wk.genericMemoryRef ps)
    | _ => .gap "memory object without a DataType"
  match args with
  | [m] => do match m with
    | .obj a => match memoryObject heap a with
      | some (o, md) => pure (.struct_ (← refType o.ty) [ptrVal w (refPointer md a 0), m])
      | none => typeError w op (typeNameWrapper w w.wk.genericMemory) m
    | _ => typeError w op (typeNameWrapper w w.wk.genericMemory) m
  | m :: i :: rest => do
    let idx ← int64Arg w op i
    let checked ← match rest with
      | [] => pure true
      | [bc] => boolArg w op bc
      | _ => return ← .gap "memoryrefnew arity"
    let k := ((idx - 1) % 2^64).toNat
    let outOfRange := fun (v : Val) => if checked then boundsError w v i
      else Result.ub "memoryrefnew: index out of bounds with bounds checking off"
    match m with
    | .obj a => match memoryObject heap a with
      | some (o, md) =>
        if k ≥ md.length then outOfRange m
        else pure (.struct_ (← refType o.ty) [ptrVal w (refPointer md a k), m])
      | none => typeError w op (typeNameWrapper w w.wk.genericMemoryRef) m
    | .struct_ rt@(.dt n _) [p, mem@(.obj a)] =>
      if n != w.wk.genericMemoryRef then typeError w op (typeNameWrapper w w.wk.genericMemoryRef) m
      else match memoryObject heap a with
        | some (_, md) => do
          let k' := ((← refIndex md a p) + k) % 2^64
          if k' ≥ md.length then outOfRange m
          else pure (.struct_ rt [ptrVal w (refPointer md a k'), mem])
        | none => .gap "GenericMemoryRef to a non-memory object"
    | _ => typeError w op (typeNameWrapper w w.wk.genericMemoryRef) m
  | [] => .gap "memoryrefnew arity"

/-- The memory object address and data a `GenericMemoryRef` points into, and the
element index. -/
def refTarget (w : World) (heap : Heap) (op : String) (ref : Val) : Result (JType × Nat × MemoryData × Nat) :=
  match ref with
  | .struct_ rt@(.dt n _) [p, .obj a] =>
    if n != w.wk.genericMemoryRef then typeError w op (typeNameWrapper w w.wk.genericMemoryRef) ref
    else match memoryObject heap a with
      | some (_, md) => do pure (rt, a, md, ← refIndex md a p)
      | none => .gap "GenericMemoryRef to a non-memory object"
  | _ => typeError w op (typeNameWrapper w w.wk.genericMemoryRef) ref

/-- src/builtins.c:jl_f_memoryrefoffset. Julia's argument check names the operation
`memoryrefoffest`. -/
def memoryRefOffset (w : World) (heap : Heap) (ref : Val) : Result Val := do
  let (_, _, _, i) ← refTarget w heap "memoryrefoffest" ref
  pure (intVal w (i + 1))

/-- src/builtins.c:jl_f_memoryrefget and its siblings: the argument and ordering
checks they share. Returns the element type, memory address, data, element index,
the bounds-check flag and whether the memory is atomic. -/
def memoryAccess (w : World) (heap : Heap) (cfg : Config) (op : String) (loading writing : Bool)
    (ref order bc : Val) : Result (JType × Nat × MemoryData × Nat × Bool × Bool) := do
  let (rt, a, md, i) ← refTarget w heap op ref
  let s ← match order with | .sym s => pure s | _ => typeError w op (.dt w.wk.symbol []) order
  let checked ← boolArg w op bc
  let (kind, elem) ← memoryParts w rt
  let kindName := w.symbols[kind]?
  if kindName == some "not_atomic" then
    if s != kind then
      let _ ← atomicOrder w cfg op loading writing order
      return ← atomicError w cfg (op ++ (if writing then ": non-atomic memory cannot be written atomically"
        else ": non-atomic memory cannot be accessed atomically"))
    pure (elem, a, md, i, checked, false)
  else if kindName == some "atomic" then
    let o ← atomicOrder w cfg op loading writing order
    if o == .nonAtomic then
      return ← atomicError w cfg (op ++ (if writing then ": atomic memory cannot be written non-atomically"
        else ": atomic memory cannot be accessed non-atomically"))
    pure (elem, a, md, i, checked, true)
  else .gap ("unmodelled GenericMemory kind: " ++ kindName.getD "?")

/-- src/builtins.c:jl_f_memoryrefreplace, jl_f_memoryrefsetonce: argument and
two-order checks for CAS-like memory operations. -/
def memoryDualAccess (w : World) (heap : Heap) (cfg : Config) (op : String)
    (ref successOrder failureOrder bc : Val) : Result (JType × Nat × MemoryData × Nat × Bool × Bool) := do
  let (rt, a, md, i) ← refTarget w heap op ref
  let sSucc ← match successOrder with | .sym s => pure s | _ => typeError w op (.dt w.wk.symbol []) successOrder
  let sFail ← match failureOrder with | .sym s => pure s | _ => typeError w op (.dt w.wk.symbol []) failureOrder
  let checked ← boolArg w op bc
  let (kind, elem) ← memoryParts w rt
  let kindName := w.symbols[kind]?
  if kindName == some "not_atomic" then
    if sFail != kind then return ← atomicError w cfg "invalid atomic ordering"
    if sSucc != kind then
      let _ ← atomicOrder w cfg op true true successOrder
      return ← atomicError w cfg (op ++ ": non-atomic memory cannot be written atomically")
    pure (elem, a, md, i, checked, false)
  else if kindName == some "atomic" then
    let succ ← atomicOrder w cfg op true true successOrder
    let fail ← atomicOrder w cfg op true false failureOrder
    if fail.ctorIdx > succ.ctorIdx then return ← atomicError w cfg "invalid atomic ordering"
    if succ == .nonAtomic then
      return ← atomicError w cfg (op ++ ": atomic memory cannot be written non-atomically")
    if fail == .nonAtomic then
      return ← atomicError w cfg (op ++ ": atomic memory cannot be accessed non-atomically")
    pure (elem, a, md, i, checked, true)
  else .gap ("unmodelled GenericMemory kind: " ++ kindName.getD "?")

/-- Accessing empty memory throws `BoundsError(mem, 1)`, or is undefined behaviour
with bounds checking off. -/
def emptyAccess (w : World) (op : String) (a : Nat) (checked : Bool) : Result α :=
  if checked then boundsError w (.obj a) (intVal w 1)
  else .ub (op ++ " on empty memory with bounds checking off")

/-- src/genericmemory.c:jl_memoryrefget, undefref_check: an element whose first
pointer slot is NULL is unassigned. -/
def loadElement (w : World) (r : Region) (base : Nat) (l : Layout) : Result Val := do
  if let k :: _ := refOffsets l then
    if (← r.reference (base + k)).isNone then return ← raise w w.wk.undefRefError []
  match ← decode w r base l with
  | some v => pure v
  | none => raise w w.wk.undefRefError []

/-- src/genericmemory.c:jl_memoryrefget after its access checks: element `i` of the
memory object at address `a` with element type `elem`. -/
def readElement (w : World) (cfg : Config) (elem : JType) (a : Nat) (md : MemoryData) (i : Nat) : Result Val :=
  let r := memoryRegion cfg a md
  match md.storage with
  | .boxed => do
    match ← r.reference (8 * i) with
    | some v => pure v
    | none => raise w w.wk.undefRefError []
  | .inline 0 _ => pure (.struct_ elem [])
  | .inline n l => loadElement w r (n * i) l
  | .union n types ms => do
    let sel ← r.loadByte (md.length * n + i)
    match types[sel]?, ms[sel]? with
    | some t, some l => if n == 0 then pure (.struct_ t []) else loadElement w r (n * i) l
    | _, _ => .ub "isbits-union selector byte names no member"

/-- src/builtins.c:jl_f_memoryrefget; src/genericmemory.c:jl_memoryrefget. -/
def memoryRefGet (w : World) (heap : Heap) (cfg : Config) (ref order bc : Val) : Result Val := do
  let (elem, a, md, i, checked, _) ← memoryAccess w heap cfg "memoryrefget" true false ref order bc
  if md.length == 0 then return ← emptyAccess w "memoryrefget" a checked
  readElement w cfg elem a md i

/-- `count` elements of a memory object from element `start` on, as
`jl_f__apply_iterate` reads a `GenericMemory` or an `Array` (no bounds check). -/
def memoryElements (w : World) (heap : Heap) (cfg : Config) (a start count : Nat) : Result (List Val) := do
  let some (o, md) := memoryObject heap a | return ← .gap "splatting a non-memory object"
  let (kind, elem) ← memoryParts w o.ty
  if w.symbols[kind]? != some "not_atomic" && w.symbols[kind]? != some "atomic" then
    return ← .gap "splatting unmodelled GenericMemory kind"
  if start + count > md.length then return ← .ub "splatting past the end of an array's memory"
  (List.range count).mapM fun j => readElement w cfg elem a md (start + j)

/-- src/genericmemory.c:jl_memoryrefset after its access checks: store `x` as element
`i` of the memory object at address `a` with element type `elem`, which `x` must be an
instance of. -/
def writeElement (w : World) (heap : Heap) (op : String) (elem : JType) (a : Nat)
    (md : MemoryData) (i : Nat) (x : Val) : Result Heap := do
  if containsAddress x then return ← .gap addressChoiceGap
  if !(typeEgal [] elem (.dt w.wk.any [])) && !(← isa w heap x elem) then
    return ← typeError w op elem x
  let cells ← match md.storage with
    | .boxed => pure (md.cells.setRef (8 * i) (some x))
    | .inline 0 _ => pure md.cells
    | .inline n l => encode w heap (n * i) l x (md.cells.clearPadding (n * i) n l)
    | .union n types ms => do
      let t ← typeOf w heap x
      match types.findIdx? (typeEgal [] · t) with
      | some j => do
        let c ← match ms[j]? with
          | some l => if n == 0 then pure md.cells else encode w heap (n * i) l x (md.cells.clearPadding (n * i) n l)
          | none => .gap "union member types do not match member layouts"
        pure (writeLE c (md.length * n + i) 1 j)
      | none => .gap "value is not a member of the isbits union"
  setMemory heap a { md with cells, zeroinit := md.storage.zeroAfterStore md.zeroinit }

/-- src/builtins.c:jl_f_memoryrefset; src/genericmemory.c:jl_memoryrefset. -/
def memoryRefSet (w : World) (heap : Heap) (cfg : Config) (ref x order bc : Val) : Result (Val × Heap) := do
  let op := "memoryrefset!"
  let (elem, a, md, i, checked, _) ← memoryAccess w heap cfg op false true ref order bc
  if md.length == 0 then return ← emptyAccess w op a checked
  pure (x, ← writeElement w heap op elem a md i x)

/-- The memory of a C global, with the words that hold an unexported pointer
(`opaqueBase`) recorded as addresses. -/
def markOpaquePointers (md : MemoryData) : MemoryData :=
  { md with cells := (List.range (md.extent / 8)).foldl (init := md.cells) fun c i =>
      let r := cellsRegion {} 0 c
      if !r.known (8 * i) 8 then c else
      let p := readLE r (8 * i) 8
      if isOpaque p then { c with addresses := c.addresses.insert (8 * i) (.session p, ⟨1, 0⟩) } else c }

/-- The session heap before the recorded calls (`World.heap`). Pass one allocates every
object at its address, so memory references and `isa` checks can look ahead; pass two
stores struct fields and writes each assigned element with `writeElement`, so elements
are encoded exactly as any store encodes them. -/
def initialHeap (w : World) : Result Heap := do
  let defs := w.heap.zipIdx
  let shell ← defs.mapM fun (d, a) => match d with
    | .struct_ ty fields => pure ({ ty, fields := (List.replicate fields.length none).toArray } : HeapObject)
    | .memory ty elems => do
      let (storage, zeroinit) ← memoryStorage w ty
      pure { ty
             fields := #[some (intVal w elems.length), some (ptrVal w (.object a))]
             memory := some { storage, zeroinit, length := elems.length } }
  let heap ← defs.foldlM (fun heap (d, a) => match d with
    | .struct_ _ fields => do
      let vals ← fields.mapM fun f => match f with
        | none => pure none
        | some (.val v) => pure (some v)
        | some (.memoryRef m i) => match memoryObject heap m with
          | some ({ ty := .dt _ ps, .. }, md) => pure (some (.struct_ (.dt w.wk.genericMemoryRef ps)
              [ptrVal w (refPointer md m (i - 1)), .obj m]))
          | _ => .gap "session memory reference to a non-memory object"
      pure (heap.modify a fun o => { o with fields := vals.toArray })
    | .memory ty elems => do
      let (_, elem) ← memoryParts w ty
      elems.zipIdx.foldlM (fun heap (e, i) => match e, memoryObject heap a with
        | none, _ => pure heap
        | some v, some (_, md) => writeElement w heap "session heap" elem a md i v
        | some _, none => .gap "session memory object missing") heap) shell.toArray
  pure (w.cGlobals.foldl (fun heap (_, a) =>
    heap.modify a fun o => { o with memory := o.memory.map markOpaquePointers }) heap)

/-- Whether element `i` of memory `md` at address `a` is currently assigned. -/
def elementAssigned (cfg : Config) (a : Nat) (md : MemoryData) (i : Nat) : Result Bool :=
  let r := memoryRegion cfg a md
  match md.storage with
  | .boxed => do pure (← r.reference (8 * i)).isSome
  | .inline n l => match refOffsets l with
    | k :: _ => do pure (← r.reference (n * i + k)).isSome
    | [] => pure true
  | .union .. => pure true

/-- src/builtins.c:jl_f_memoryref_isassigned. Empty memory has no assigned element. -/
def memoryRefIsAssigned (w : World) (heap : Heap) (cfg : Config) (ref order bc : Val) : Result Val := do
  let (_, a, md, i, _, _) ← memoryAccess w heap cfg "memoryref_isassigned" true false ref order bc
  if md.length == 0 then return boolVal w false
  pure (boolVal w (← elementAssigned cfg a md i))

/-- src/builtins.c:jl_f_memoryrefsetonce; src/genericmemory.c:jl_memoryrefsetonce. -/
def memoryRefSetOnce (w : World) (heap : Heap) (cfg : Config)
    (ref x successOrder failureOrder bc : Val) : Result (Val × Heap) := do
  let op := "memoryrefsetonce!"
  let (elem, a, md, i, checked, _) ← memoryDualAccess w heap cfg op ref successOrder failureOrder bc
  if md.length == 0 then return ← emptyAccess w op a checked
  if !(typeEgal [] elem (.dt w.wk.any [])) && !(← isa w heap x elem) then
    return ← typeError w op elem x
  if ← elementAssigned cfg a md i then pure (boolVal w false, heap)
  else pure (boolVal w true, ← writeElement w heap op elem a md i x)

/-- The array type of `Expr.args` (`Vector{Any}`, src/jltypes.c `jl_array_any_type`) and
the type of that array's `ref` field, read from the declared field types. -/
def exprArgsTypes (w : World) : Result (JType × JType) := do
  match ← fieldTypes w (.dt w.wk.expr []) with
  | [_, arr] => match ← fieldTypes w arr with
    | ref :: _ => pure (arr, ref)
    | [] => .gap "Array type without fields"
  | _ => .gap "Expr type without two fields"

/-- src/ast.c:jl_exprn and src/array.c:jl_alloc_vec_any: an `Expr` with head `head` and
a fresh `Vector{Any}` of `n` unassigned elements, whose memory holds exactly `n` and
whose `ref` points at the first. Returns the `Expr` and memory addresses. -/
def allocExpr (w : World) (heap : Heap) (cfg : Config) (head : Val) (n : Nat) : Result (Nat × Nat × Heap) := do
  let (arrT, refT) ← exprArgsTypes w
  let memT ← match refT with
    | .dt _ ps => pure (JType.dt w.wk.genericMemory ps)
    | _ => .gap "Array memory reference type is not a DataType"
  let (m, heap) ← memoryNew w heap cfg (.type_ memT) (intVal w n)
  let .obj ma := m | .gap "memorynew returned a non-object"
  let some (_, md) := memoryObject heap ma | .gap "Expr argument memory missing"
  let arr := heap.size
  let heap := heap.push
    { ty := arrT
      fields := #[some (.struct_ refT [ptrVal w (refPointer md ma 0), .obj ma]),
                  some (.struct_ (.dt w.wk.tuple [.ty (.dt w.wk.int64 [])]) [intVal w n])] }
  pure (heap.size, ma, heap.push { ty := .dt w.wk.expr [], fields := #[some head, some (.obj arr)] })

/-- `jl_array_ptr_set`: store `x` as element `i` of the `Vector{Any}` memory at `ma`. -/
def setExprArg (w : World) (heap : Heap) (ma i : Nat) (x : Val) : Result Heap :=
  match memoryObject heap ma with
  | some (_, md) => writeElement w heap "Expr" (.dt w.wk.any []) ma md i x
  | none => .gap "Expr argument memory missing"

/-- src/builtins.c:jl_f__expr: `Expr(head, args...)`. -/
def newExpr (w : World) (heap : Heap) (cfg : Config) (head : Val) (args : List Val) : Result (Val × Heap) := do
  let .sym _ := head | typeError w "Expr" (.dt w.wk.symbol []) head
  let (ex, ma, heap) ← allocExpr w heap cfg head args.length
  pure (.obj ex, ← args.zipIdx.foldlM (fun heap (x, i) => setExprArg w heap ma i x) heap)

/-- src/ast.c:jl_copy_ast: a deep copy of an `Expr` tree. Each node is allocated before
its arguments are copied into it, and an unassigned argument stays unassigned; any
other value is returned as it is. Copying a `CodeInfo`, `PhiNode` or `PhiCNode` (whose
arrays C also copies) is a gap. An acyclic tree is no deeper than the heap has
objects, so `fuel` is the heap size; on a cyclic tree C recurses until the stack
overflows. -/
def copyAst (w : World) (cfg : Config) : Nat → Heap → Val → Result (Val × Heap)
  | 0, _, _ => .gap "copyast of a cyclic Expr"
  | fuel+1, heap, v => do
    let t ← typeOf w heap v
    let .dt n _ := t | pure (v, heap)
    if ["Core.CodeInfo", "Core.PhiNode", "Core.PhiCNode"].contains ((w.typenames[n]?.map (·.name)).getD "") then
      return ← .gap ("copyast of a " ++ typeLabel w 3 t)
    if n != w.wk.expr then return (v, heap)
    let .obj a := v | .gap "Expr value not on the heap"
    let some o := heap[a]? | .gap "invalid heap address"
    let (some head, some (Val.obj arr)) := (← o.field 0, ← o.field 1)
      | .ub "copyast of an Expr with undefined fields"
    let some ao := heap[arr]? | .gap "invalid heap address"
    let (some ref, some (Val.struct_ _ [Val.bits _ 64 len])) := (← ao.field 0, ← ao.field 1)
      | .ub "copyast of an Expr whose arguments array has undefined fields"
    let (_, sa, smd, start) ← refTarget w heap "copyast" ref
    let l := len.toNat
    if start + l > smd.length then return ← .ub "copyast reading past the end of an Expr's arguments"
    let .boxed := smd.storage | .gap "Expr arguments not stored as references"
    let (ne, ma, heap) ← allocExpr w heap cfg head l
    let heap ← (List.range l).foldlM (fun heap i => do
      -- The source is read after earlier copies allocated, as in C; copies never write it.
      let some (_, smd) := memoryObject heap sa | .gap "Expr argument memory missing"
      match (memoryRegion cfg sa smd).ref (8 * (start + i)) with
      | none => pure heap
      | some x => do
        let (y, heap) ← copyAst w cfg fuel heap x
        setExprArg w heap ma i y) heap
    pure (.obj ne, heap)

/-- What an address points into, with the byte offset: a memory object's data, the
fields of a mutable object as the bytes Julia stores them in (`offsets` and `fields`
are its layout, and `unset` has the size of each data field that never got a value), or
the `DataTypeLayout` of an entry of `World.dataTypes` (read-only). -/
inductive Place where
  | memory (a : Nat) (md : MemoryData) (offset : Nat)
  | object (a : Nat) (bytes : Cells) (offsets : List Nat) (fields : List Layout)
      (unset : List (Option Nat)) (offset : Nat)
  | layout (bytes : Cells) (offset : Nat)

/-- src/datatype.c:jl_new_structv, jl_set_nth_field. The fields of the mutable object
`o` at heap address `a` (src/rtutils.c:jl_value_ptr), for an access
of `size` bytes at `off`. Bytes no field covers (padding, unused union payload) hold
values the model does not track, so accessing them is a gap, and so is any access to an
object with unexported fields (`HeapObject.unexported`). -/
def objectPlace (w : World) (heap : Heap) (a : Nat) (o : HeapObject) (off size : Nat) : Result Place := do
  match ← layoutOf w 64 o.ty with
  | .struct_ _ offsets fields =>
    if offsets.length != o.fields.size then return ← .gap "object fields do not match their layout"
    if !o.unexported.isEmpty then return ← .gap "pointer access to a mutable object with unexported fields"
    let info ← typeInfo w o.ty
    if off + size > (← layoutWord info 0) then return ← .ub "pointer access outside its object"
    let c ← ((offsets.zip fields).zip o.fields.toList).foldlM (init := ({} : Cells)) fun c ((fo, l), v) =>
      match v with
      | some v => encode w heap fo l v c
      | none => pure c
    let slots := refOffsetsFields offsets fields
    let unset := ((info.fields.zip fields).zip o.fields.toList).map fun ((d, l), v) =>
      if v.isNone && (refOffsets l).isEmpty then some d.size else none
    let covered := fun (k : Nat) => (c.bytes[k]?).isSome || slots.any (fun r => r ≤ k && k < r + 8) ||
      (offsets.zip unset).any fun (fo, size) => fo ≤ k && k < fo + size.getD 0
    if !((List.range size).all fun k => covered (off + k)) then
      return ← .gap "pointer access to bytes of a mutable object that no field holds"
    pure (.object a c offsets fields unset off)
  | _ => .gap "pointer into a mutable object without a struct layout"

/-- src/runtime_intrinsics.c:jl_pointerref, jl_pointerset. Resolve `size` bytes
within the pointer's allocation. A raw address far from NULL may point to memory
that a C function allocated outside the model. -/
def place (w : World) (heap : Heap) (p : Pointer) (size : Nat) (atomic : Bool := false) : Result Place := do
  match p with
  | .raw n => if n < 4096 then .ub "null pointer dereference" else .gap "pointer into unmodelled memory"
  | .addr (.session _) _ => .gap "pointer into unmodelled memory"
  | .addr (.layout i) offset =>
    let off := offset.bytes
    match w.dataTypes[i]? with
    | some (_, info) => match info.layout with
      | some lv@(.struct_ lt _) => do
        let c ← encode w #[] 0 (← layoutOf w 64 lt) lv {}
        if off + size > 20 then .gap "read past a DataTypeLayout" else pure (.layout c off)
      | _ => .ub "pointer into a DataType without a layout"
    | none => .ub "pointer past the exported DataType layouts"
  | .addr (.object a) offset =>
    let off := offset.bytes
    match memoryObject heap a, heap[a]? with
    | some (o, md), _ =>
      -- src/gc-common.c declares this flag _Atomic(int). Only the atomic
      -- load in base/gcutils.jl has a model under the no-pending-GC assumption.
      if !atomic && w.cGlobals.any (fun (s, addr) =>
          addr == a && w.symbols[s]? == some "jl_gc_have_pending_finalizers") then
        return ← .gap "non-atomic access to Julia's pending-finalizers flag"
      -- A `String`'s NUL byte follows its last element.
      let nul := if typeEgal [] o.ty (.dt w.wk.string []) then 1 else 0
      if off + size ≤ md.extent + nul then pure (.memory a md off)
      else .ub "pointer access outside its memory object"
    | none, some o =>
      if o.memory.isNone then objectPlace w heap a o off size
      else .ub "pointer into no live memory object"
    | none, none => .ub "pointer into no live memory object"

/-- The bytes at a place and the place's offset in them. -/
def Place.region (cfg : Config) : Place → Region × Nat
  | .memory a md off => (memoryRegion cfg a md, off)
  | .object a c _ _ _ off => (cellsRegion cfg a c, off)
  | .layout c off => (cellsRegion cfg 0 c, off)

/-- Store at a place the bytes `f` makes of the bytes there (given the place's offset):
into a memory object's data, or into a mutable object's fields, decoded back into
values. `op` names the operation for writes into Julia's type metadata. The bytes of a
`String` stay plain: they can never hold references or pointers. -/
def updatePlace (w : World) (heap : Heap) (cfg : Config) (op : String) (pl : Place) (f : Cells → Nat → Result Cells) :
    Result Heap := do
  match pl with
  | .memory a md off =>
    let cells ← f md.cells off
    let inString := (heap[md.base a]?).any fun o => typeEgal [] o.ty (.dt w.wk.string [])
    if inString && cells.refs.size + cells.addresses.size != 0 then
      return ← .gap "a reference or pointer stored in the bytes of a String"
    setMemory heap a { md with cells }
  | .object a c offsets fields unset off =>
    let c ← f c off
    let vs ← ((offsets.zip fields).zip unset).mapM fun ((fo, l), u) => match u with
      | some size =>
        if (List.range size).all fun k => (c.bytes[fo + k]?).isNone then pure none
        else decode w (cellsRegion cfg a c) fo l
      | none => decode w (cellsRegion cfg a c) fo l
    pure (heap.modify a fun o => { o with fields := vs.toArray })
  | .layout .. => .ub s!"{op} into Julia's type metadata"

/-- src/runtime_intrinsics.c:jl_pointerref. The element type, address and `Ptr` type. -/
def ptrArg (w : World) (op : String) (p : Val) : Result (JType × Pointer × JType) :=
  match p with
  | .pointer pt@(.dt n [.ty ety]) a off =>
    if n == w.wk.ptr then .ok (ety, .addr a off, pt) else typeError w op (typeNameWrapper w w.wk.ptr) p
  | .bits pt@(.dt n [.ty ety]) 64 b =>
    if n == w.wk.ptr then .ok (ety, .raw b.toNat, pt) else typeError w op (typeNameWrapper w w.wk.ptr) p
  | _ => typeError w op (typeNameWrapper w w.wk.ptr) p

/-- src/julia_internal.h:is_valid_intrinsic_elptr and the element stride
`LLT_ALIGN(jl_datatype_size(ety), jl_datatype_align(ety))` of pointer intrinsics. -/
def pointerStride (w : World) (op : String) (ety : JType) : Result (Nat × Nat × Layout) := do
  let invalid : Result (Nat × Nat × Layout) := errorResult w (op ++ ": invalid pointer")
  if !(← isConcrete w ety) then return ← invalid
  if let .dt n _ := ety then if n == w.wk.array then return ← invalid
  let info ← typeInfo w ety
  let size ← layoutWord info 0
  if (← layoutWord info 1) == 0 && (← layoutWord info 2) > 0 then return ← invalid
  let align ← layoutWord info 4
  let stride := if align == 0 then size else (size + align - 1) / align * align
  pure (size, stride, ← layoutOf w 64 ety)

/-- src/runtime_intrinsics.c:jl_pointerref. -/
def pointerRef (w : World) (heap : Heap) (cfg : Config) (p i align : Val) (atomic : Bool := false) : Result Val := do
  let op := "pointerref"
  let (ety, pv, _) ← ptrArg w op p
  let idx ← int64Arg w op i
  let _ ← int64Arg w op align
  if typeEgal [] ety (.dt w.wk.any []) then
    match ← place w heap (← cfg.movePointer pv ((idx - 1) * 8)) 8 atomic with
    | .layout .. => .ub "pointerref of a reference in a DataTypeLayout"
    | pl =>
      let (r, off) := pl.region cfg
      match ← r.reference off with
      | some v => pure v
      | none => .ub "pointerref of a NULL reference"
  else
    let (size, stride, l) ← pointerStride w op ety
    let (r, off) := (← place w heap (← cfg.movePointer pv ((idx - 1) * Int.ofNat stride)) size atomic).region cfg
    match ← decode w r off l with
    | some v => pure v
    | none => .gap "pointerref of a value with an undefined reference field"

def Place.forStore (size : Nat) (l : Layout) : Place → Place
  | .memory a md off => .memory a { md with zeroinit := (ElementStorage.inline size l).zeroAfterStore md.zeroinit } off
  | pl => pl

/-- src/runtime_intrinsics.c:jl_pointerset. -/
def pointerSet (w : World) (heap : Heap) (cfg : Config) (p x i align : Val)
    (op : String := "pointerset") (atomic : Bool := false) : Result (Val × Heap) := do
  let (ety, pv, _) ← ptrArg w op p
  let idx ← int64Arg w op i
  let _ ← int64Arg w op align
  let (stride, size, l) ← if typeEgal [] ety (.dt w.wk.any []) then pure (8, 8, Layout.ref)
    else do
      let (size, stride, l) ← pointerStride w op ety
      if !(typeEgal [] (← typeOf w heap x) ety) then return ← typeError w op ety x
      pure (stride, size, l)
  let q ← cfg.movePointer pv ((idx - 1) * Int.ofNat stride)
  let pl ← place w heap q size atomic
  pure (p, ← updatePlace w heap cfg op (pl.forStore size l) fun c off => do
    let c ← c.release off size
    encode w heap off l x (c.clearPadding off size l))

/-- src/runtime_intrinsics.c:jl_add_ptr, jl_sub_ptr: 64-bit wrapping address arithmetic. -/
def pointerOffset (w : World) (cfg : Config) (op : String) (subtract : Bool) (p o : Val) : Result Val := do
  let (_, pv, pt) ← ptrArg w op p
  let off ← match o with
    | .bits (.dt k []) 64 b => if k == w.wk.uint64 then pure b.toNat else typeError w op (.dt w.wk.uint64 []) o
    | _ => typeError w op (.dt w.wk.uint64 []) o
  pure ((← cfg.movePointer pv (if subtract then -Int.ofNat off else Int.ofNat off)).val pt)

/-- src/genericmemory.c:jl_genericmemory_copyto. C `memmove` of `n` bytes,
pointer slots included; overlapping ranges copy as if
through a temporary buffer. Never-written source bytes are copied as the values they
read as, so the destination holds the same bytes as the source; without such values,
the destination's bytes count as never written. References and stored pointers move as
whole words. -/
def moveBytes (w : World) (heap : Heap) (cfg : Config) (dst src : Pointer) (n : Nat) : Result Heap := do
  if n == 0 then return heap
  let (sr, soff) := (← place w heap src n).region cfg
  let bytes := (List.range n).map fun k => match sr.bytes[soff + k]? with
    | some b => some b
    | none => if sr.filled then some (UInt8.ofNat (sr.byte (soff + k))) else none
  let words := (wordsOf soff n).filter fun k => (sr.ref k).isSome || (sr.address k).isSome
  if words.any (fun k => k < soff || soff + n < k + 8) then return ← .gap partialPointerGap
  let slots := words.map fun k => (k - soff, sr.ref k, sr.address k)
  let target ← place w heap dst n
  if (target.region cfg).1.filled && bytes.any Option.isNone then return ← .gap unwrittenGap
  updatePlace w heap cfg "memmove" target fun c doff => do
    if !slots.isEmpty && doff % 8 != soff % 8 then return ← .gap partialPointerGap
    let c ← c.release doff n
    let c := { c with bytes := (bytes.zipIdx doff).foldl (fun m (b, k) => m.set k b) c.bytes }
    pure (slots.foldl (fun (c : Cells) (k, v, p) =>
      { c with
        refs := if v.isSome then c.refs.set (doff + k) v else c.refs
        addresses := if p.isSome then c.addresses.set (doff + k) p else c.addresses }) c)

/-- src/ccall.cpp. A primitive C argument other than a pointer, as an unsigned number. -/
def nativeArg (w : World) (v : Val) : Result Nat :=
  match v with
  | .bits t _ b =>
    if isPointerType w t then .gap "a pointer passed to a C function that takes a number" else .ok b.toNat
  | .pointer .. => .gap "a pointer passed to a C function that takes a number"
  | _ => .gap "unexpected C argument representation"

/-- src/ccall.cpp. A C argument that the function uses as an address. -/
def pointerArg (w : World) (cfg : Config) (v : Val) : Result Pointer :=
  match v with
  | .pointer t a off => if isPointerType w t then .ok (.addr a off) else .gap addressChoiceGap
  | .bits t _ b => if isPointerType w t then .ok (.raw b.toNat) else cfg.numberPointer b.toNat
  | _ => .gap "unexpected C argument representation"

/-- src/ccall.cpp. The address a C function returns, as the declared return type `ret`. -/
def pointerResult (w : World) (cfg : Config) (ret : JType) (p : Pointer) : Result Val :=
  if isPointerType w ret then .ok (p.val ret)
  else if ret == .dt w.wk.nothing [] then .ok (nothingVal w)
  else if cfg.addressChoice.isNone && (p matches .addr ..) &&
      (ret == .dt w.wk.int64 [] || ret == .dt w.wk.uint64 []) then .ok (p.val ret)
  else if primitiveWidth w ret == some 64 then do
    pure (.bits ret 64 (BitVec.ofNat 64 (← cfg.addressNumber p)))
  else .gap "C function that returns an address, declared with another return type"

/-- src/datatype.c:jl_stored_inline: the number of inline union members, 1 for an
inline `DataType`, 0 when values are boxed. -/
def storedInline (w : World) (t : JType) : Result Nat := do
  match t with
  | .union ms =>
    let inline ← ms.allM fun m => do
      let info ← typeInfo w m
      pure (info.storedInline && (← layoutWord info 2) == 0)
    pure (if inline && ms.length < 127 then ms.length else 0)
  | .dt .. => pure (if (← typeInfo w t).storedInline then 1 else 0)
  | _ => pure 0

/-- src/datatype.c:jl_uniontype_size: the payload size of an isbits union, or `none`
when a member is not stored inline free of references. -/
def unionSize (w : World) (ms : List JType) : Result (Option Nat) := do
  let sizes ← ms.mapM fun m => match m with
    | .dt .. => do
      let info ← typeInfo w m
      if info.storedInline && (← layoutWord info 2) == 0 then pure (some (← layoutWord info 0)) else pure none
    | _ => pure none
  pure (if sizes.all Option.isSome then some (sizes.foldl (fun a s => max a (s.getD 0)) 0) else none)

/-- src/builtins.c:jl_f_sizeof. -/
def sizeOf (w : World) (heap : Heap) (x : Val) : Result Nat := do
  let ofType := fun (t : JType) => match t with
    | .dt n _ => do
      let name := match w.typenames[n]? with | some d => shortTypeName d.name | none => "?"
      let info ← typeInfo w t
      match info.layout with
      | none =>
        if (w.typenames[n]?).any (·.kind == .abstract) then
          errorResult w ("Abstract type " ++ name ++ " does not have a definite size.")
        else errorResult w ("Argument is an incomplete " ++ name ++ " type and does not have a definite size.")
      | some _ =>
        -- jl_is_layout_opaque: no fields but references, as in every GenericMemory.
        if (← layoutWord info 1) == 0 && (← layoutWord info 2) > 0 then
          errorResult w ("Type " ++ name ++ " does not have a definite size.")
        else layoutWord info 0
    | _ => errorResult w "Argument is an abstract type and does not have a definite size."
  match x with
  | .type_ t@(.unionAll ..) | .type_ t@(.union ..) =>
    match (outerVars t).2 with
    | .union ms => match ← unionSize w ms with
      | some s => pure s
      | none => errorResult w "Argument is an abstract type and does not have a definite size."
    | body => ofType body
  | .type_ t@(.dt ..) => ofType t
  | .type_ .bottom => errorResult w "The empty type does not have a definite size since it does not have instances."
  | .str bytes => pure bytes.length
  | .sym s => pure ((w.symbols[s]?).getD "").utf8ByteSize
  | .svec vs => pure ((1 + vs.length) * 8)
  | v => do
    let t ← typeOf w heap v
    if typeEgal [] t (.dt w.wk.string []) then
      if let .obj a := v then if let some (_, md) := memoryObject heap a then return md.length
      return ← .gap "String without string data"
    let size ← layoutWord (← typeInfo w t) 0
    match v with
    | .obj a => match memoryObject heap a with
      | some (_, md) => pure ((size + match md.storage with | .union .. => 1 | _ => 0) * md.length)
      | none => pure size
    | _ => pure size

def stringType (w : World) : JType := .dt w.wk.string []

/-- src/array.c:jl_alloc_string. A fresh `String` holding `length` bytes from `cells`
and a NUL byte after them. -/
def pushString (w : World) (heap : Heap) (length : Nat) (cells : Cells) (readOnly : Bool) : Nat × Heap :=
  let data : MemoryData :=
    { storage := .inline 1 (.bits (.dt w.wk.uint8 []) 8), zeroinit := false, length,
      cells := writeLE cells length 1 0, readOnly }
  (heap.size, heap.push { ty := stringType w, fields := #[], memory := some data })

/-- src/array.c:jl_alloc_string: a `String` of `len` uninitialized bytes; length 0 is
the shared empty string. `sizeof(size_t) + len + 1` overflowing, or an allocation
above the limit, throws `OutOfMemoryError`. -/
def allocString (w : World) (heap : Heap) (cfg : Config) (len : Nat) : Result (Val × Heap) := do
  if len == 0 then return (.str [], heap)
  if len + 9 ≥ 2^64 || len + 1 > cfg.maxAllocation then
    return ← outOfMemory w cfg
  let (a, heap) := pushString w heap len {} false
  pure (.obj a, heap)

/-- Julia 1.13.3, src/builtins.c:jl_egal. Only non-strings keep their identity.
A string with an unwritten byte has no value to compare without a replay choice. -/
def canonicalObject (w : World) (heap : Heap) (cfg : Config) (a : Nat) : Option Val :=
  match memoryObject heap a with
  | some (o, md) =>
    if typeEgal [] o.ty (stringType w) then
      let r := memoryRegion cfg a md
      if r.known 0 md.length then
        some (.str ((List.range md.length).map fun k => UInt8.ofNat (r.byte k)))
      else none
    else some (.obj a)
  | none => some (.obj a)

/-- The bytes of a literal or a fully known heap string. -/
def stringBytes (w : World) (heap : Heap) (cfg : Config) (v : Val) : Option (List UInt8) :=
  match v with
  | .str bs => some bs
  | .obj a => match canonicalObject w heap cfg a with
    | some (.str bs) => some bs
    | _ => none
  | _ => none

/-- The heap address of a string's bytes (src/jlapi.c:jl_string_ptr, which does not
check its argument). A literal is a value here, so it gets a read-only `String` object
holding its bytes on every use. Replays with a chosen address layout can also
share equal literals, because Julia may keep one `String` or several. -/
def stringObject (w : World) (heap : Heap) (cfg : Config) (s : Val) : Result (Nat × Heap) :=
  match s with
  | .obj a => match heap[a]? with
    | some o => if typeEgal [] o.ty (stringType w) then .ok (a, heap) else .ub "string data of a non-String"
    | none => .ub "string data of a non-String"
  | .str bs =>
    let found := if cfg.addressChoice.isNone || cfg.alternateSharing then none else heap.findIdx? fun o => match o.memory with
      | some md => md.readOnly && md.length == bs.length &&
        (bs.zipIdx.all fun (b, k) => md.cells.bytes[k]? == some b)
      | none => false
    match found with
    | some a => .ok (a, heap)
    | none => .ok (pushString w heap bs.length (bs.zipIdx.foldl (fun c (b, k) => { c with bytes := c.bytes.insert k b }) {}) true)
  | _ => .ub "string data of a non-String"

mutual
  /-- `v` with each heap `String` it holds by value replaced by a literal of its bytes.
  src/builtins.c:jl_egal compares strings by content and immutable values field by
  field, so Julia's `===` is `egal` on canonical values. Mutable objects stay references. -/
  def canonicalVal (w : World) (heap : Heap) (cfg : Config) (v : Val) : Option Val :=
    match v with
    | .obj a => canonicalObject w heap cfg a
    | .struct_ t fs => (canonicalVals w heap cfg fs).map (.struct_ t)
    | .svec vs => (canonicalVals w heap cfg vs).map .svec
    | v => some v
  termination_by structural v

  def canonicalVals (w : World) (heap : Heap) (cfg : Config) (vs : List Val) : Option (List Val) :=
    match vs with
    | [] => some []
    | v :: rest => do return (← canonicalVal w heap cfg v) :: (← canonicalVals w heap cfg rest)
  termination_by structural vs
end

/-- The type a `ccall` returns: `Ref{T}` declares a boxed `T`. -/
def cReturnType (w : World) (ret : JType) : JType :=
  match ret with
  | .dt n [.ty t] => if (w.typenames[n]?).any (·.name == "Core.Ref") then t else ret
  | _ => ret

/-- src/genericmemory.c:jl_genericmemory_to_string. Memory whose data a `String` owns
gives back that string, shortened in place to `len`, when the old and new sizes are in
the same allocation class (`GC_MAX_SZCLASS`, 2024 bytes with the header); otherwise the
bytes are copied into a new string. -/
def memoryToString (w : World) (heap : Heap) (cfg : Config) (m : Val) (len : Nat) : Result (Val × Heap) := do
  let (ma, md) ← match m with
    | .obj a => match memoryObject heap a with
      | some (_, md) => pure (a, md)
      | none => .gap "jl_genericmemory_to_string on a non-memory object"
    | _ => .gap "jl_genericmemory_to_string on a non-memory object"
  -- `assert(len <= m->length)` is compiled out of release builds.
  if len > md.length then return ← .ub "jl_genericmemory_to_string past the memory's length"
  if len == 0 then return (.str [], heap)
  -- src/genericmemory.c:jl_genericmemory_to_string reads the requested prefix.
  if !(memoryRegion cfg ma md).known 0 len then return ← .gap unwrittenGap
  let small := fun (n : Nat) => n + 9 ≤ 2024
  if let some o := md.owner then
    if small md.length == small len then
      let some (_, sd) := memoryObject heap o | return ← .gap "memory owned by a missing string"
      let heap ← setMemory heap o { sd with cells := writeLE sd.cells len 1 0 }
      return (.obj o, heap.modify o fun x => { x with memory := x.memory.map ({ · with length := len }) })
  let (s, heap) ← allocString w heap cfg len
  match s with
  | .obj a => pure (s, ← moveBytes w heap cfg (.object a) (.object (md.base ma)) len)
  | _ => pure (s, heap)

def addressBytesGap : String := "a C function reading the bytes of a reference or pointer stored in memory"

/-- The bytes a C function reads at address `p`, `n` of which must be readable, and
`p`'s offset in them. -/
def bytesAt (w : World) (heap : Heap) (cfg : Config) (p : Pointer) (n : Nat) : Result (Region × Nat) := do
  let (r, off) := (← place w heap p n).region cfg
  if !r.plain off n then .gap addressBytesGap
  else if r.known off n then pure (r, off)
  else .gap unwrittenGap

/-- Julia 1.13.3, src/array.c:jl_cstr_to_string. C `strlen` counts the bytes at `p` before the
first NUL. Past a memory object's data only a `String`'s NUL is readable. -/
def cStrlen (w : World) (heap : Heap) (cfg : Config) (p : Pointer) : Result Nat := do
  match ← place w heap p 1 with
  | .memory a md off =>
    let r := memoryRegion cfg a md
    let inside := md.extent - off
    -- Without a replay choice, stop at the first absent byte too. The
    -- knowledge check below includes the terminator.
    let length ← if r.filled then pure ((List.range inside).findIdx fun k => r.byte (off + k) == 0)
      else pure ((List.range inside).findIdx fun k => (md.cells.bytes[off + k]?).getD 0 == 0)
    if !r.plain off (length + 1) then return ← .gap addressBytesGap
    if length == inside then discard (place w heap (← cfg.movePointer p (Int.ofNat inside)) 1)
    if !r.known off (length + 1) then return ← .gap unwrittenGap
    if length == inside && r.byte (off + length) != 0 then return ← .ub "strlen past the end of a String"
    pure length
  | _ => .gap "strlen of bytes outside a memory object"

/-- src/array.c:jl_pchar_to_string: a new `String` holding the `len` bytes at address `p`. -/
def copyString (w : World) (heap : Heap) (cfg : Config) (p : Pointer) (len : Nat) : Result (Val × Heap) := do
  let (s, heap) ← allocString w heap cfg len
  match s with
  | .obj a => pure (s, ← moveBytes w heap cfg (.object a) p len)
  | _ => pure (s, heap)

/-! ## Binding objects

src/module.c keeps one `Core.Binding` object per binding of a module and a chain of
`Core.BindingPartition` objects for it. The runtime creates them from the exported
`GlobalDef.binding` when Julia code first asks for one, and records them in
`State.bindings`, so each binding has one object, at one address, per run. -/

/-- The initial contents of a field of an object the runtime builds: a value, an integer
of the field's primitive type, undefined (NULL), or contents of the Julia session that
were not exported. -/
inductive FieldInit where
  | val (v : Val)
  | int (n : Nat)
  | undef
  | unexported (reason : String)

/-- The fields of an object of type `t` in the order its type declares them, each taken
by name from `inits`, and the unexported ones (`HeapObject.unexported`). A declared field
that `inits` does not name is a gap. -/
def namedFields (w : World) (t : JType) (inits : List (String × FieldInit)) :
    Result (Array (Option Val) × List (Nat × String)) := do
  let field : Nat × JType → Result (Option Val × Option String) := fun (n, ft) =>
    let name := (w.symbols[n]?).getD ""
    match inits.lookup name with
    | some (.val v) => .ok (some v, none)
    | some (.int k) => match primitiveWidth w ft with
      | some b => .ok (some (.bits ft b (BitVec.ofNat b k)), none)
      | none => .gap ("integer for a non-primitive field: " ++ typeLabel w 3 t ++ "." ++ name)
    | some .undef => .ok (none, none)
    | some (.unexported r) => .ok (none, some r)
    | none => .gap ("unmodelled field: " ++ typeLabel w 3 t ++ "." ++ name)
  let fields ← ((← fieldNames w t).zip (← fieldTypes w t)).mapM field
  pure ((fields.map (·.1)).toArray, fields.zipIdx.filterMap fun ((_, r), i) => r.map (i, ·))

/-- The field of `o` named `name`: `none` when it is undefined, a gap when its contents
were not exported. -/
def namedField (w : World) (o : HeapObject) (name : String) : Result (Option Val) := do
  match (← fieldNames w o.ty).findIdx? (fun n => w.symbols[n]? == some name) with
  | some i => o.field i
  | none => .gap ("no field " ++ name ++ " in " ++ typeLabel w 3 o.ty)

/-- The heap object `v` refers to, which must be an instance of type name `n`. -/
def objectOfType (w : World) (heap : Heap) (n : Nat) (v : Val) : Result HeapObject :=
  match v with
  | .obj a => match heap[a]? with
    | some o => match o.ty with
      | .dt m _ => if m == n then .ok o else .gap ("C argument of type " ++ typeLabel w 3 o.ty)
      | _ => .gap ("C argument of type " ++ typeLabel w 3 o.ty)
    | none => .gap "invalid heap address"
  | _ => .gap "C argument that is not a heap object"

/-- The address held by field `name` of `o`, `none` when the field is undefined. -/
def objectField (w : World) (o : HeapObject) (name : String) : Result (Option Nat) := do
  match ← namedField w o name with
  | none => pure none
  | some (.obj a) => pure (some a)
  | some _ => .gap ("field " ++ name ++ " does not hold a heap object")

/-- The integer held by field `name` of `o`. -/
def natField (w : World) (o : HeapObject) (name : String) : Result Nat := do
  match ← namedField w o name with
  | some (.bits _ _ b) => pure b.toNat
  | _ => .gap ("field " ++ name ++ " does not hold an integer")

/-- src/module.c:jl_new_globalref: the `GlobalRef` of `mod.name` whose `binding` is the
binding object at address `self`. -/
def globalRefVal (w : World) (mod name self : Nat) : Result Val := do
  let t := JType.dt w.wk.globalRef []
  let (fields, _) ← namedFields w t [("mod", .val (.module_ mod)), ("name", .val (.sym name)), ("binding", .val (.obj self))]
  match fields.toList.mapM id with
  | some vs => pure (.struct_ t vs)
  | none => .gap "GlobalRef with an undefined field"

/-- The address of the binding object of global `g`: the one this run created, else a new
one built from `GlobalDef.binding`, which `bindings` then records. The `Core.Binding` is
allocated and recorded before its partitions, so a partition that imports a binding
importing this one back finds it. A global whose module had no binding object gives
`none`, unless `alloc` asks for a new one, made as src/module.c:new_binding makes it (no
value, partitions or backedges, and zero flags). Each level of `fuel` follows one import
to a binding not yet recorded, so the number of exported globals plus one suffices. -/
def bindingObject (fuel : Nat) (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (alloc : Bool)
    (g : Nat) : Result (Option (Nat × Heap × List (Nat × Nat))) :=
  match fuel with
  | 0 => .gap "binding imports deeper than the exported globals"
  | fuel+1 => do
    if let some a := bindings.lookup g then return some (a, heap, bindings)
    let d ← match w.globals[g]? with
      | some d => pure d
      | none => .gap "unexported binding"
    let fresh : BindingDef := { flags := 0, hasValue := false, hasBackedges := false, partitions := [] }
    let some b := (if alloc then some (d.binding.getD fresh) else d.binding) | return none
    let t := JType.dt w.wk.binding []
    let a := heap.size
    let globalref ← globalRefVal w d.mod d.name a
    let object : FieldInit → Result HeapObject := fun partitions => do
      let (fields, unexported) ← namedFields w t [("globalref", .val globalref),
        ("value", if b.hasValue then .unexported "non-constant global value" else .undef),
        ("partitions", partitions),
        ("backedges", if b.hasBackedges then .unexported "binding backedges" else .undef),
        ("flags", .int b.flags)]
      pure { ty := t, fields, unexported }
    let heap := heap.push (← object .undef)
    let bindings := (g, a) :: bindings
    let pt := JType.dt w.wk.bindingPartition []
    -- Built from the end of the chain, so each partition's `next` already exists.
    let (first, heap, bindings) ← b.partitions.foldrM (init := ((none : Option Nat), heap, bindings))
      fun p (next, heap, bindings) => do
        let (restriction, heap, bindings) ← match p.restriction with
          | .none => pure (FieldInit.undef, heap, bindings)
          | .value v => pure (.val v, heap, bindings)
          | .unexported r => pure (.unexported ("unexported partition restriction: " ++ r), heap, bindings)
          | .binding g' => do
            match ← bindingObject fuel w heap bindings false g' with
            | some (a', heap, bindings) => pure (.val (.obj a'), heap, bindings)
            | none => .gap "partition restriction to a binding without an exported object"
        let (fields, unexported) ← namedFields w pt [("restriction", restriction),
          ("min_world", .int p.minWorld), ("max_world", .int p.maxWorld),
          ("next", match next with | some n => .val (.obj n) | none => .undef), ("kind", .int p.kind)]
        pure (some heap.size, heap.push { ty := pt, fields, unexported }, bindings)
    match first with
    | some f => pure (some (a, heap.set! a (← object (.val (.obj f))), bindings))
    | none => pure (some (a, heap, bindings))
termination_by structural fuel

/-- `fuel` for `bindingObject`. -/
def bindingFuel (w : World) : Nat := w.globals.size + 1

/-- src/module.c:jl_get_binding_partition__: from the partition at `start`, pass the
partitions that begin after `world` (the chain runs from the newest `min_world` to the
oldest) and return the next one if its `max_world` reaches `world`. Otherwise Julia
resolves an implicit import and inserts a partition for `world`
(src/module.c:jl_get_binding_partition_), which is not modelled. Each step visits another
heap object, so the heap's size is enough `fuel`. -/
def partitionAt (w : World) (heap : Heap) (world fuel : Nat) (start : Option Nat) : Result Nat :=
  match fuel, start with
  | _, none => .gap "implicit import resolution"
  | 0, some _ => .gap "binding partition chain longer than the heap"
  | fuel+1, some p => do
    let o ← objectOfType w heap w.wk.bindingPartition (.obj p)
    if world < (← natField w o "min_world") then partitionAt w heap world fuel (← objectField w o "next")
    else if world ≤ (← natField w o "max_world") then pure p
    else .gap "implicit import resolution"
termination_by structural fuel

/-- The global id of the binding `name` of module `m` (module and symbol ids). -/
def globalIdOf (w : World) (m name : Nat) : Result Nat :=
  match w.globals.findKey? (fun d => d.mod == m && d.name == name) with
  | some g => .ok g
  | none => .gap "unexported binding"

/-- C11 §7.24.4: a nonzero `memcmp` result has the sign of the first byte
difference. Julia's `base/strings/string.jl` uses the result as a `Cint`. -/
def memcmpResult (sizes : MemcmpSizes) (n : Nat) (diff : BitVec 32) : BitVec 32 :=
  match sizes with
  | none => diff
  | some size =>
    if diff.toInt < 0 then BitVec.ofNat 32 (4294967295 - (size n true).val)
    else if diff.toInt > 0 then BitVec.ofNat 32 ((size n false).val + 1)
    else 0

/-- Resolve the part of a foreign result that depends on this call's position
in the run, once `heapCFunction` has read the operands. -/
def foreignResult (sizes : MemcmpSizes) (n : Nat) (name : String) (v : Val) : Val :=
  if name == "memcmp" then
    match v with
    | .bits t 32 diff => .bits t 32 (memcmpResult sizes n diff)
    | _ => v
  else v

/-- Models of the C functions that Julia code calls with `ccall` other than the ones on
binding objects (`cFunction`), given the declared return type `ret`. Each is the C
function's documented behaviour on the runtime's memory. -/
def heapCFunction (w : World) (heap : Heap) (cfg : Config) (name : String) (ret : JType) (args : List Val) : Result (Val × Heap) :=
  let pointer := pointerResult w cfg ret
  match name, args with
  -- src/crc32c.c:jl_crc32c: CRC32C of `n` bytes, continuing from the input checksum.
  | "jl_crc32c", [crc, p, n] => do
    let seed := UInt32.ofNat (← nativeArg w crc)
    let n ← nativeArg w n
    if n == 0 then return (.bits ret 32 (BitVec.ofNat 32 seed.toNat), heap)
    let (r, off) ← bytesAt w heap cfg (← pointerArg w cfg p) n
    let crc := Crc32c.checksum (fun i => UInt8.ofNat (r.byte (off + i))) n seed
    pure (.bits ret 32 (BitVec.ofNat 32 crc.toNat), heap)
  -- `memchr` and `memrchr` return the address of the first (last) byte of the `n` at
  -- `p` equal to `c` converted to `unsigned char`, or NULL.
  | "memchr", [p, c, n] | "memrchr", [p, c, n] => do
    let (p, c, n) := (← pointerArg w cfg p, (← nativeArg w c) % 256, ← nativeArg w n)
    if n == 0 then return (← pointer (.raw 0), heap)
    let (r, off) ← bytesAt w heap cfg p n
    let indices := if name == "memchr" then List.range n else (List.range n).reverse
    let q ← match indices.find? fun k => r.byte (off + k) == c with
      | some k => cfg.movePointer p (Int.ofNat k)
      | none => pure (.raw 0)
    pure (← pointer q, heap)
  -- src/rtutils.c:jl_try_substrtod. The `len` bytes at `str + offset` are parsed in
  -- place when the byte after them ends a number (NUL, space or comma), else from a
  -- NUL-terminated copy. The parse fails on a range error, on no conversion, or when
  -- anything but white space follows the number.
  | "jl_try_substrtod", [s, offset, len] => do
    let bstr ← cfg.movePointer (← pointerArg w cfg s) (Int.ofNat (← nativeArg w offset))
    let len ← nativeArg w len
    let (r, o) ← bytesAt w heap cfg bstr (len + 1)
    let pend := r.byte (o + len)
    let inPlace := pend == 0 || Strtod.isSpace pend || pend == 44
    let blank := fun (k : Nat) => Strtod.isSpace (r.byte (o + k))
    -- In place, `strtod` skips white space past the substring into the rest of the string.
    if inPlace && Strtod.isSpace pend && (List.range len).all blank then
      return ← .gap "strtod skipping white space past the substring"
    let buf := ((List.range len).map (fun k => r.byte (o + k)) ++ [if inPlace then pend else 0]).toArray
    let (bits, stop, range) ← match Strtod.strtod buf with
      | .ok v => pure v
      | .error e => .gap e
    let parsed := !range && stop != 0 && (List.range (len - stop)).all (blank <| stop + ·)
    let f64 := Val.bits (.dt w.wk.float64 []) 64 (BitVec.ofNat 64 bits)
    pure (.struct_ ret [boolVal w parsed, f64], heap)
  -- src/genericmemory.c:ijl_genericmemory_owner returns `jl_genericmemory_owner` of
  -- src/julia.h, which in Julia 1.13.3 is the memory object itself.
  | "jl_genericmemory_owner", [m] => pure (m, heap)
  -- src/jltypes.c:jl_has_free_typevars: whether a type mentions a TypeVar that no
  -- UnionAll inside it binds; a TypeVar itself is free, and other values have none.
  | "jl_has_free_typevars", [v] =>
    let free := match v with
      | .type_ t => freeType t != []
      | .tvar _ => true
      | _ => false
    pure (.bits ret 32 (BitVec.ofNat 32 (if free then 1 else 0)), heap)
  -- src/jltypes.c:jl_type_unionall: `body where v`. `v where v` is `v`'s upper bound, and
  -- a body that does not mention `v` is returned unchanged. Wrapping a `Vararg` (a
  -- deprecation that prints a warning) is not modelled.
  | "jl_type_unionall", [.tvar v, body] =>
    match body with
    | .tvar x => pure (if x.id == v.id then .type_ v.upper else body, heap)
    | .type_ (.var i) => pure (if i == v.id then .type_ v.upper else body, heap)
    | .type_ (.vararg ..) => .gap "UnionAll wrapping a Vararg"
    | .type_ t => pure (if (freeType t).contains v.id then .type_ (.unionAll v t) else body, heap)
    | _ => typeArgError w "UnionAll" body
  -- src/module.c:jl_is_const: whether the binding `m.s`, imports followed, is constant
  -- in the current world. Code cannot declare globals in this fragment, so the
  -- session's answer holds for every replayed call.
  | "jl_is_const", [.module_ m, .sym n] =>
    match w.globals.findEntry? (fun d => d.mod == m && d.name == n) with
    | some (_, d) => pure (.bits ret 32 (BitVec.ofNat 32 (if d.constant then 1 else 0)), heap)
    | none => .gap "unexported global constness"
  -- src/subtype.c:jl_types_equal: equal types (bound variables renamed) at once, else
  -- `a <: b` and then `b <: a`, with a `DataType` moved right of a non-concrete type
  -- first. The fast paths `obviously_unequal` and `jl_obvious_subtype` are taken as
  -- giving the full relation's answer (DESIGN.md, section 3.3).
  | "jl_types_equal", [.type_ a, .type_ b] => do
    let int := fun (b : Bool) => Val.bits ret 32 (BitVec.ofNat 32 (if b then 1 else 0))
    if typeEgal [] a b then return (int true, heap)
    let swap ← match a with
      | .dt .. => do pure !(← isConcrete w b)
      | _ => pure false
    let (a, b) := if swap then (b, a) else (a, b)
    if !(← isSubtype w a b) then return (int false, heap)
    pure (int (← isSubtype w b a), heap)
  -- utf8proc (Unicode.lean): properties of the codepoint passed as a 32-bit pattern.
  | "utf8proc_category", [c] => do pure (.bits ret 32 (BitVec.ofNat 32 (Unicode.category (← nativeArg w c))), heap)
  | "utf8proc_charwidth", [c] => do pure (.bits ret 32 (BitVec.ofNat 32 (Unicode.charwidth (← nativeArg w c))), heap)
  | "utf8proc_toupper", [c] => do
    pure (.bits ret 32 (BitVec.ofNat 32 (Unicode.caseMap UnicodeData.uppercase (← nativeArg w c))), heap)
  | "utf8proc_tolower", [c] => do
    pure (.bits ret 32 (BitVec.ofNat 32 (Unicode.caseMap UnicodeData.lowercase (← nativeArg w c))), heap)
  | "utf8proc_totitle", [c] => do
    pure (.bits ret 32 (BitVec.ofNat 32 (Unicode.caseMap UnicodeData.titlecase (← nativeArg w c))), heap)
  -- src/flisp/julia_extensions.c:jl_id_start_char and jl_id_char on a `uint32_t` codepoint.
  | "jl_id_start_char", [c] => do pure (.bits ret 32 (BitVec.ofNat 32 (if Unicode.idStartChar (← nativeArg w c) then 1 else 0)), heap)
  | "jl_id_char", [c] => do pure (.bits ret 32 (BitVec.ofNat 32 (if Unicode.idChar (← nativeArg w c) then 1 else 0)), heap)
  -- utf8proc.c:utf8proc_grapheme_break_stateful updates the `int32` state at `s`; with
  -- a NULL state, and in `utf8proc_grapheme_break`, it is `grapheme_break_simple`.
  | "utf8proc_grapheme_break_stateful", [c1, c2, s] => do
    let (c1, c2, s) := (← nativeArg w c1, ← nativeArg w c2, ← pointerArg w cfg s)
    let bool := fun (b : Bool) => Val.bits ret 8 (if b then 1 else 0)
    if ← equalToNumber w heap s 0 then return (bool (Unicode.graphemeBreakSimple (Unicode.boundclass c1) (Unicode.boundclass c2)), heap)
    let (r, o) ← bytesAt w heap cfg s 4
    let (permitted, state) := Unicode.graphemeBreakStateful c1 c2 (readLE r o 4)
    pure (bool permitted, ← updatePlace w heap cfg "utf8proc_grapheme_break_stateful" (← place w heap s 4)
      fun c off => c.store off 4 (state % 2^32))
  | "utf8proc_grapheme_break", [c1, c2] => do
    let b := Unicode.graphemeBreakSimple (Unicode.boundclass (← nativeArg w c1)) (Unicode.boundclass (← nativeArg w c2))
    pure (.bits ret 8 (if b then 1 else 0), heap)
  -- src/rtutils.c:431 returns its argument: the address of a mutable object
  -- (`pointer_from_objref`), or the object at an address (`unsafe_pointer_to_objref`).
  | "jl_value_ptr", [x] => do
    let toPointer := isPointerType w ret || primitiveWidth w ret == some 64
    let mutableAt := fun (a : Nat) => (heap[a]?).any (·.memory.isNone)
    if toPointer then
      if let .obj a := x then
        if mutableAt a then return (← pointer (.object a), heap)
        if cfg.addressChoice.isSome then return ← .gap "address of a GenericMemory or String object"
      if cfg.addressChoice.isSome then return ← .gap "address of a value without an identity"
      if let .type_ t := x then
        if !(← storedOnce w t) then return ← .gap "address of a type that Julia can make more than once"
      pure (← pointer (← sessionPointer w x), heap)
    else
      match (← pointerArg w cfg x).location with
      | some (.object a, 0) =>
        if mutableAt a then pure (.obj a, heap)
        else .gap "object at an address that holds no mutable object"
      | _ => .gap "object at an address that is not a heap object's"
  | "strlen", [p] => do pure (.bits ret 64 (BitVec.ofNat 64 (← cStrlen w heap cfg (← pointerArg w cfg p))), heap)
  | "jl_alloc_string", [n] => do allocString w heap cfg (← nativeArg w n)
  | "jl_pchar_to_string", [p, n] => do copyString w heap cfg (← pointerArg w cfg p) (← nativeArg w n)
  | "jl_cstr_to_string", [p] => do
    let p ← pointerArg w cfg p
    copyString w heap cfg p (← cStrlen w heap cfg p)
  | "jl_string_ptr", [s] => do
    let (a, heap) ← stringObject w heap cfg s
    pure (← pointer (.object a), heap)
  -- src/symbol.c:jl_symbol_name: the symbol's name as NUL-terminated bytes Julia never
  -- frees or changes, modelled as a read-only `String` holding them.
  | "jl_symbol_name", [.sym n] => do
    let name ← match w.symbols[n]? with | some s => pure s | none => .gap "missing symbol name"
    let (a, heap) ← stringObject w heap cfg (.str name.toUTF8.data.toList)
    pure (← pointer (.object a), heap)
  | "jl_string_to_genericmemory", [s] => do
    let mtype := cReturnType w ret
    -- Heap strings are never empty: `jl_alloc_string(0)` is the empty literal.
    if s matches .str [] then return ← memoryNew w heap cfg (.type_ mtype) (intVal w 0)
    let (a, heap) ← stringObject w heap cfg s
    let len : Nat := match memoryObject heap a with | some (_, md) => md.length | none => 0
    let (storage, zeroinit) ← memoryStorage w mtype
    pure (.obj heap.size, heap.push
      { ty := mtype
        fields := #[some (intVal w len), some (ptrVal w (.object a))]
        memory := some { storage, zeroinit, length := len, owner := some a } })
  | "jl_genericmemory_to_string", [m, n] => do memoryToString w heap cfg m (← nativeArg w n)
  -- src/julia_threads.h: no other task can receive a wake event or release a
  -- lock while this task waits. Stop at the first suspension on contention.
  | "jl_cpu_wake", [] => pure (nothingVal w, heap)
  | "jl_cpu_suspend", [] => .gap "CPU suspension waiting for another task"
  -- src/interpreter.c:jl_eval_globalref, src/module.c:jl_get_globalref_value.
  -- Only the session world's resolved constant bindings have exported values.
  | "jl_eval_globalref", [.struct_ (.dt n []) [.module_ m, .sym key, .obj _], age] => do
    if n != w.wk.globalRef || (← nativeArg w age) != w.age then
      return ← .gap "jl_eval_globalref outside the exported world"
    let g ← globalIdOf w m key
    match w.globals[g]? with
    | some { value := some v, .. } => pure (v, heap)
    | _ => .gap "jl_eval_globalref without an exported binding value"
  -- src/gf.c: calls run in the recorded world, the newest one, outside any pure callback.
  | "jl_get_world_counter", [] | "jl_get_tls_world_age", [] => pure (uintVal w w.age, heap)
  -- src/gc-common.c (release build): disable increments the inhibition count and
  -- enable decrements it. With one task, no GC and no pending finalizers on entry,
  -- neither can run a finalizer. Reads of the count remain a gap.
  | "jl_gc_disable_finalizers_internal", [] | "jl_gc_enable_finalizers_internal", [] =>
    pure (nothingVal w, heap)
  | "memmove", [dst, src, n] | "memcpy", [dst, src, n] => do
    let dst ← pointerArg w cfg dst
    pure (← pointer dst, ← moveBytes w heap cfg dst (← pointerArg w cfg src) (← nativeArg w n))
  | "memset", [p, c, n] => do
    let n ← nativeArg w n
    let byte := (← nativeArg w c) % 256
    let p ← pointerArg w cfg p
    if n == 0 then return (← pointer p, heap)
    pure (← pointer p, ← updatePlace w heap cfg "memset" (← place w heap p n) fun c off => do
      let c ← c.release off n
      pure ((List.range n).foldl (fun (c : Cells) k => { c with bytes := c.bytes.insert (off + k) (UInt8.ofNat byte) }) c))
  | "memcmp", [x, y, n] => do
    let n ← nativeArg w n
    let (rx, ox) ← if n == 0 then pure (cellsRegion cfg 0 {}, 0) else bytesAt w heap cfg (← pointerArg w cfg x) n
    let (ry, oy) ← if n == 0 then pure (cellsRegion cfg 0 {}, 0) else bytesAt w heap cfg (← pointerArg w cfg y) n
    -- `foreignResult` chooses the magnitude from the call number.
    let diff := ((List.range n).find? fun k => rx.byte (ox + k) != ry.byte (oy + k)).map
      fun k => Int.ofNat (rx.byte (ox + k)) - Int.ofNat (ry.byte (oy + k))
    pure (int32Val w (diff.getD 0), heap)
  | "jl_genericmemory_copyto", [dest, destp, src, srcp, n] => do
    let (d, dobj, dmd, s, sobj, smd) ← match dest, src with
      | .obj d, .obj s => match memoryObject heap d, memoryObject heap s with
        | some (dobj, dmd), some (sobj, smd) => pure (d, dobj, dmd, s, sobj, smd)
        | _, _ => .gap "jl_genericmemory_copyto on non-memory objects"
      | _, _ => .gap "jl_genericmemory_copyto on non-memory objects"
    if !(typeEgal [] dobj.ty sobj.ty) then
      return ← raise w w.wk.argumentError [stringVal "jl_genericmemory_copyto requires source and dest to have same type"]
    let n ← nativeArg w n
    let dp ← pointerArg w cfg destp
    let sp ← pointerArg w cfg srcp
    match dmd.storage with
    | .union elsz .. => do
      -- src/genericmemory.c:jl_genericmemory_copyto. Both pointers hold element
      -- indices. The selector bytes move before the payload.
      if n == 0 then return (nothingVal w, heap)
      let dp ← cfg.addressNumber dp
      let sp ← cfg.addressNumber sp
      let heap ← moveBytes w heap cfg (.object d (dmd.length * elsz + dp)) (.object s (smd.length * elsz + sp)) n
      pure (nothingVal w, ← moveBytes w heap cfg (.object d (elsz * dp)) (.object s (elsz * sp)) (n * elsz))
    | storage => pure (nothingVal w, ← moveBytes w heap cfg dp sp (n * storage.elsize))
  | "jl_stored_inline", [.type_ t] => do pure (int32Val w (← storedInline w t), heap)
  | _, _ => .gap ("foreign call: " ++ name)

/-- Models of the C functions that Julia code calls with `ccall`, given the declared
return type `ret`. The ones on binding objects create those on first use and record them
in `bindings` (`State.bindings`); the others are `heapCFunction`. -/
def cFunction (w : World) (heap : Heap) (bindings : List (Nat × Nat)) (cfg : Config) (name : String)
    (ret : JType) (args : List Val) : Result (Val × Heap × List (Nat × Nat)) :=
  match name, args with
  -- src/module.c:jl_get_module_binding: the binding object of `m.s`; when the module has
  -- none, a new one (new_binding) if `alloc` is nonzero, else NULL. A NULL returned as a
  -- Julia object reference (src/ccall.cpp passes it on unchecked) has no value here.
  | "jl_get_module_binding", [.module_ m, .sym n, alloc] => do
    match ← bindingObject (bindingFuel w) w heap bindings ((← nativeArg w alloc) != 0) (← globalIdOf w m n) with
    | some (a, heap, bindings) => pure (.obj a, heap, bindings)
    | none => match ret with
      | .dt p _ => if p == w.wk.ptr then pure (.bits ret 64 0, heap, bindings) else .gap "NULL binding returned as a Julia object"
      | _ => .gap "NULL binding returned as a Julia object"
  -- src/module.c:jl_module_globalref: the `globalref` field of the binding object of `m.s`,
  -- which jl_get_module_binding creates if needed.
  | "jl_module_globalref", [.module_ m, .sym n] => do
    match ← bindingObject (bindingFuel w) w heap bindings true (← globalIdOf w m n) with
    | some (a, heap, bindings) => do
      match ← namedField w (← objectOfType w heap w.wk.binding (.obj a)) "globalref" with
      | some r => pure (r, heap, bindings)
      | none => .gap "binding object without a GlobalRef"
    | none => .gap "jl_module_globalref without a binding object"
  -- src/module.c:jl_get_binding_partition: the partition of binding `b` for `world`.
  | "jl_get_binding_partition", [b, world] => do
    let o ← objectOfType w heap w.wk.binding b
    pure (.obj (← partitionAt w heap (← nativeArg w world) heap.size (← objectField w o "partitions")), heap, bindings)
  -- src/module.c:jl_get_binding_partition_with_hint: the partition of `b` for an older
  -- `world`, walking on from `prev`, the partition found for a newer one.
  | "jl_get_binding_partition_with_hint", [b, prev, world] => do
    let _ ← objectOfType w heap w.wk.binding b
    let p ← objectOfType w heap w.wk.bindingPartition prev
    pure (.obj (← partitionAt w heap (← nativeArg w world) heap.size (← objectField w p "next")), heap, bindings)
  -- src/module.c:jl_bpart_get_restriction_value: the partition's `restriction`; NULL
  -- throws `UndefRefError`.
  | "jl_bpart_get_restriction_value", [p] => do
    match ← namedField w (← objectOfType w heap w.wk.bindingPartition p) "restriction" with
    | some v => pure (v, heap, bindings)
    | none => raise w w.wk.undefRefError []
  -- src/julia_internal.h:jl_bpart_get_kind: the kind bits (`PARTITION_MASK_KIND`) of the
  -- partition's `kind`.
  | "jl_bpart_get_kind", [p] => do
    let kind ← natField w (← objectOfType w heap w.wk.bindingPartition p) "kind"
    pure (.bits ret 8 (BitVec.ofNat 8 (kind % 16)), heap, bindings)
  -- src/module.c:jl_is_binding_deprecated, should_depwarn: whether the partition of the
  -- binding object of `m.s` for the current world has `PARTITION_FLAG_DEPRECATED` (0x20,
  -- src/julia.h); 0 when the module has no binding object for `s`.
  | "jl_is_binding_deprecated", [.module_ m, .sym n] => do
    let int := fun (b : Bool) => Val.bits ret 32 (BitVec.ofNat 32 (if b then 1 else 0))
    match ← bindingObject (bindingFuel w) w heap bindings false (← globalIdOf w m n) with
    | none => pure (int false, heap, bindings)
    | some (a, heap, bindings) => do
      let o ← objectOfType w heap w.wk.binding (.obj a)
      let p ← partitionAt w heap w.age heap.size (← objectField w o "partitions")
      let kind ← natField w (← objectOfType w heap w.wk.bindingPartition (.obj p)) "kind"
      pure (int (kind.testBit 5), heap, bindings)
  | _, _ => do
    let (v, heap) ← heapCFunction w heap cfg name ret args
    pure (v, heap, bindings)

end J2L
