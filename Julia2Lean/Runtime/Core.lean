import Julia2Lean.Runtime.Eq

namespace J2L

/-- How a value of a concrete type is stored inline (src/datatype.c: jl_new_bits,
jl_assign_bits): a primitive of `width` bits as little-endian bytes, a struct as its
fields at their byte offsets, a reference field as a pointer slot, and an isbits-union
field of `size` bytes as the payload with a selector byte in its last byte, which
numbers the member in `types` order. The lists are parallel (not pairs) so that
recursion over a layout is structural. -/
inductive Layout where
  | bits (t : JType) (width : Nat)
  | struct_ (t : JType) (offsets : List Nat) (fields : List Layout)
  | ref
  | union (size : Nat) (types : List JType) (members : List Layout)
  deriving Inhabited

/-- The contents of a memory region: initialized bytes, and the references held in
pointer slots, both keyed by byte offset. An absent byte was never written; an absent
slot is a NULL reference. `addresses` holds each stored `Ptr` that points at an object,
keyed by the offset of its eight-byte word: those bytes spell an address,
so reading them as numbers depends on where Julia places the object. -/
structure Cells where
  bytes : IdMap UInt8 := .empty
  refs : IdMap Val := .empty
  addresses : IdMap (Allocation × Offset) := .empty
  deriving Inhabited

/-- src/genericmemory.c: how a `GenericMemory` stores element `i`, from the
`arrayelem` bits of its type's layout. `inline`: `elsize` bytes at `i * elsize`.
`boxed`: a pointer slot at `8 * i`. `union`: the payload at `i * elsize` and the
selector byte at `length * elsize + i`. -/
inductive ElementStorage where
  | inline (elsize : Nat) (layout : Layout)
  | boxed
  | union (elsize : Nat) (types : List JType) (members : List Layout)
  deriving Inhabited

/-- The data of a `GenericMemory` object, or the bytes of a `String` (inline `UInt8`
elements; `length` is the string's length word, and its NUL byte follows the last
element). `zeroinit` says all absent bytes are known zeros. It starts at the memory
type's `zeroinit` flag and a store with unspecified padding clears it.
`owner` is the heap address whose data holds the
elements instead, as for the `Memory{UInt8}` that `jl_string_to_genericmemory` wraps
around a `String`'s bytes; its own `cells` are then unused. `readOnly` marks the bytes
the runtime gave a string literal (`jl_string_ptr`): literals are immutable values here,
so writing them is a gap. -/
structure MemoryData where
  storage : ElementStorage
  zeroinit : Bool
  length : Nat
  cells : Cells := {}
  owner : Option Nat := none
  readOnly : Bool := false
  deriving Inhabited

/-- The heap address holding the data of the object at `a`. -/
def MemoryData.base (md : MemoryData) (a : Nat) : Nat := md.owner.getD a

/-- src/datatype.c:jl_new_structv. Each allocated object has an address and
independently defined fields. References to the same address share mutations.
A `GenericMemory` or `String` also holds its data in `memory`. `unexported` lists the
fields (0-based, with a reason) whose contents in the Julia session were not exported,
such as the value of a non-constant global in a binding object: reading one is a gap,
and writing it replaces it. -/
structure HeapObject where
  ty : JType
  fields : Array (Option Val)
  memory : Option MemoryData := none
  unexported : List (Nat × String) := []
  deriving Inhabited

abbrev Heap := Array HeapObject

/-- src/runtime_intrinsics.c: a `Ptr` can hold an arbitrary number, including
NULL, or point into an allocation whose numeric address is unknown. -/
inductive Pointer where
  | raw (n : Nat)
  | addr (place : Allocation) (offset : Offset)
  deriving Repr, DecidableEq

def Pointer.object (a : Nat) (bytes : Nat := 0) : Pointer := .addr (.object a) ⟨1, bytes⟩

def Pointer.val (p : Pointer) (ty : JType) : Val :=
  match p with
  | .raw n => .bits ty 64 (BitVec.ofNat 64 n)
  | .addr a x => .pointer ty a x

/-- The translator writes the `i`-th distinct pointer of the session's C globals that it
does not export as `opaqueBase + 16 * i`. The bytes of this constant do not occur in a run
of small integer fields, so `initialHeap` recognises the words that hold one. -/
def opaqueBase : Nat := 0x15a5a5a0000
def isOpaque (p : Nat) : Bool := opaqueBase ≤ p && p < opaqueBase + 2^16

/-- src/rtutils.c:431, base/pointer.jl:299-303. `jl_value_ptr` returns the
object itself. The translator uses multiples of 16 for opaque C pointers;
other residues distinguish identities in the session's separate tables.
The header of a `Memory` or `String` is distinct from its data pointer.
Literal strings lack an identity, so their header token permits only null tests. -/
def literalHeader : Nat := opaqueBase + 1

/-- Whether `t` is `Ptr{T}` for some `T`. -/
def isPointerType (w : World) (t : JType) : Bool :=
  match t with
  | .dt n [.ty _] => n == w.wk.ptr
  | _ => false

/-- The `World.dataTypes` entry of `t` and its index. -/
def dataTypeInfo (w : World) (t : JType) : Option (Nat × DataTypeInfo) :=
  go 0 w.dataTypes
where
  go (i : Nat) : List (JType × DataTypeInfo) → Option (Nat × DataTypeInfo)
    | [] => none
    | (s, info)::rest => if typeEgal [] s t then some (i, info) else go (i+1) rest

/-- A readable type name for gap messages, e.g. `Core.GenericMemory{…, Core.Int64, …}`;
a `TypeVar` prints as `#id`. -/
def typeLabel (w : World) (fuel : Nat) (t : JType) : String :=
  match fuel with
  | 0 => "…"
  | fuel+1 => match t with
    | .dt n ps => ((w.typenames[n]?).map (·.name)).getD "?" ++ (if ps.isEmpty then "" else
        "{" ++ ", ".intercalate (ps.map fun p => match p with | .ty t => typeLabel w fuel t | _ => "…") ++ "}")
    | .union ts => "Union{" ++ ", ".intercalate (ts.map (typeLabel w fuel)) ++ "}"
    | .unionAll (.mk i ..) b => typeLabel w fuel b ++ " where #" ++ toString i
    | .var i => "#" ++ toString i
    | .bottom => "Union{}"
    | _ => "…"
termination_by structural fuel

inductive Result (α : Type) where
  | ok (value : α)
  | thrown (exception : Val)
  | ub (message : String)
  | gap (message : String)
  deriving Inhabited

namespace Result

def bind (r : Result α) (f : α → Result β) : Result β :=
  match r with
  | .ok x => f x
  | .thrown e => .thrown e
  | .ub s => .ub s
  | .gap s => .gap s

instance : Monad Result where
  pure := .ok
  bind := bind

end Result

/-- Field `i` (0-based) of `o`: `none` when it is undefined, a gap when its contents were
not exported. -/
def HeapObject.field (o : HeapObject) (i : Nat) : Result (Option Val) :=
  match o.unexported.lookup i with
  | some reason => .gap reason
  | none => .ok ((o.fields[i]?).bind id)

/-- A model gap and undefined behavior are distinct from Julia returning or throwing. -/
inductive Outcome where
  | returned (value : Val)
  | threw (exception : Val)
  | ub (message : String)
  | gap (message : String)
  | outOfFuel
  deriving Repr, DecidableEq

/-- src/builtins.c:jl_get_atomic_order. Unspecified is the implicit read order. -/
inductive AtomicOrder where
  | unspecified | nonAtomic | unordered | monotonic | acquire | release | acqRel | seqCst
  deriving DecidableEq, Inhabited

/-- The gap of a run without `Config.addressChoice` that needs a numeric address. -/
def addressChoiceGap : String :=
  "the result depends on where Julia places an object in memory, which differs from run to run"

def sessionPointer (w : World) (v : Val) : Result Pointer := do
  let (tag, i) ← match v with
    | .sym i => pure (2, i)
    | .typeName i => pure (3, i)
    | .module_ i => pure (4, i)
    | .tvar (.mk i ..) => pure (5, i)
    | .obj i => pure (6, i)
    | .type_ (.dt i []) => pure (7, i)
    | .type_ t => match w.dataTypes.findIdx? (fun (s, _) => typeEgal [] s t) with
      | some i => pure (8, i)
      | none => .gap "address of a type without recorded metadata"
    | .str _ => pure (1, 0)
    | _ => .gap "address of a value without an identity"
  return .addr (.session (opaqueBase + 16 * i + tag)) ⟨1, 0⟩

mutual
  /-- Tuples and simple vectors may carry a pointer-derived integer across calls.
  It cannot escape through a result, a type parameter, a store or a C call. -/
  def containsAddress (v : Val) : Bool :=
    match v with
    | .pointer (.dt _ []) .. => true
    | .struct_ _ vs | .svec vs => containAddresses vs
    | _ => false
  termination_by structural v

  def containAddresses (vs : List Val) : Bool :=
    match vs with
    | [] => false
    | x :: xs => containsAddress x || containAddresses xs
  termination_by structural vs
end

def ElementStorage.elsize : ElementStorage → Nat
  | .inline n _ => n
  | .boxed => 8
  | .union n _ _ => n

/-- Bytes the memory object's data occupies: elements, then union selector bytes. -/
def MemoryData.extent (m : MemoryData) : Nat :=
  m.length * m.storage.elsize + (match m.storage with | .union .. => m.length | _ => 0)

def typeInfo (w : World) (t : JType) : Result DataTypeInfo :=
  match dataTypeInfo w t with
  | some (_, info) => .ok info
  | none => .gap ("unexported DataType metadata: " ++ typeLabel w 3 t)

/-- Field `k` of a `Base.DataTypeLayout`: size, nfields, npointers, first_ptr,
alignment, flags. -/
def layoutWord (info : DataTypeInfo) (k : Nat) : Result Nat :=
  match info.layout with
  | some (.struct_ _ fs) => match fs[k]? with
    | some (.bits _ _ b) => .ok b.toNat
    | _ => .gap "malformed DataType layout"
  | _ => .gap "DataType without a layout"

abbrev Location := Allocation × Int

def Pointer.location : Pointer → Option Location
  | .addr place off => some (place, Int.ofNat off.bytes)
  | .raw _ => none

/-- base/pointer.jl:18,65-88; src/genericmemory.c:30-68; src/datatype.c:626-628.
Even empty memory has a non-null data pointer. Include one past the last byte.
For a layout we know the 20-byte header (src/julia.h:618-628); the size of
an opaque session allocation is unknown. -/
def inAllocation (w : World) (heap : Heap) (loc : Location) : Bool :=
  let (a, x) := loc
  if x == 0 then true else if x < 0 then false else
  match a with
  | .session _ => false
  | .layout _ => x ≤ 20
  | .object i =>
    match heap[i]? with
    | some { memory := some md, .. } => x.toNat ≤ md.extent
    | some o => match (typeInfo w o.ty).bind (layoutWord · 0) with
      | .ok n => x.toNat ≤ n
      | _ => false
    | none => false

/-- base/pointer.jl:310-315; src/jlapi.c:jl_string_ptr. In an execution without
chosen addresses, `stringObject` gives each use of a literal its own allocation.
Two pointers into that same allocation have a fixed difference even for a string. -/
def offsetDifference (w : World) (heap : Heap) (a b : Location) : Result Int := do
  if a.1 != b.1 || !inAllocation w heap a || !inAllocation w heap b then
    return ← .gap addressChoiceGap
  if a.1 == .session literalHeader then return ← .gap addressChoiceGap
  return a.2 - b.2

inductive TargetArch where
  | aarch64 | x86_64 | unknown
  deriving DecidableEq, Inhabited

/-- src/intrinsics.cpp:generic_cast. These inputs identify one frozen conversion;
the chosen result may be any bit pattern of the destination primitive type. -/
structure FloatIntInput where
  arch : TargetArch
  target : JType
  width : Nat
  sourceWidth : Nat
  bits : Nat
  signed : Bool

/-- Operations whose models may look outside the objects of one call.
See src/builtins.c, src/interpreter.c and src/ccall.cpp. -/
inductive LocalOp where
  | builtin (op : Builtin)
  | foreign (name : String)
  | copyast

def LocalOp.unsupported : LocalOp → Bool
  | .builtin op => match op with
    | .«modifyfield!» | .«memoryrefmodify!» | .«modifyglobal!» | .atomic_pointermodify
    | .«setglobal!» | .«swapglobal!» | .«replaceglobal!» | .«setglobalonce!» | .modifyStore
    | .«swapfield!» | .«replacefield!» | .«setfieldonce!» | .«memoryrefswap!»
    | .«memoryrefreplace!» | .«memoryrefsetonce!» | .atomic_pointerref
    | .atomic_pointerswap | .atomic_pointerreplace | ._expr => true
    | _ => false
  | .foreign name => match name with
    | "jl_genericmemory_owner" | "jl_genericmemory_copyto" | "jl_stored_inline"
    | "memmove" | "memcpy" | "memset" | "memcmp" | "jl_get_world_counter" | "jl_get_tls_world_age"
    | "jl_types_equal" | "jl_has_free_typevars" | "jl_type_unionall" | "jl_is_const"
    | "jl_gc_disable_finalizers_internal" | "jl_gc_enable_finalizers_internal" | "jl_cpu_wake"
    | "jl_string_ptr" | "jl_alloc_string" | "jl_string_to_genericmemory" | "jl_genericmemory_to_string"
    -- Julia 1.13.3, base/strings/{search,string,unicode}.jl and src/flisp/julia_extensions.c.
    | "memchr" | "memrchr" | "jl_pchar_to_string" | "utf8proc_grapheme_break"
    | "utf8proc_category" | "utf8proc_charwidth" | "utf8proc_toupper" | "utf8proc_tolower"
    | "utf8proc_totitle" | "jl_id_start_char" | "jl_id_char" => false
    | _ => true
  | .copyast => true

/-- C fixes only the sign of `memcmp` (Julia 1.13.3, base/strings/string.jl;
C11 §7.24.4). Choose the magnitude minus one, indexed by the call number and
the sign. The most negative `Cint` has no positive counterpart. -/
abbrev MemcmpSizes := Option (Nat → (negative : Bool) → Fin (if negative then 2147483648 else 2147483647))

structure Config where
  elideBounds : Bool := false
  /-- Whether `muladd` at choice number `n`, counted from 0 and called at `site`, rounds
  once, as `fma` does, or twice. A site is the frame stack of the call: the method id and
  program counter of each frame, innermost first. Julia leaves the choice to the compiler:
  LLVM fuses a multiply and an add only when nothing else uses the product, so a
  `muladd(x, y, z)` whose `x*y` is also computed nearby stays unfused
  (`Base.Math.pow_body`), and copies of one call, such as the passes of an unrolled loop,
  can differ. `none` makes `muladd` a gap. -/
  fusedMuladd : Option (Nat → List (Nat × Nat) → Bool) := none
  /-- Indexed by the same counter as `fusedMuladd`. `none` replays the byte difference. -/
  memcmpSizes : MemcmpSizes := none
  /-- The sign and payload of the NaN that floating-point operation number `n` of a run
  returns, if it returns one. LLVM leaves both unspecified (LangRef, "Behavior of
  Floating-Point NaN values") each time an operation runs, so its optimizations change
  them, for example by rewriting `(-x)/y` as `-(x/y)`, and two runs of `x + y` on the
  same NaNs can differ. Only `neg`, `abs` and `copysign` are exact. `none` keeps the
  bits of the target's instruction. -/
  nanChoice : Option (Nat → Bool × Nat) := none
  /-- The number of the operation that runs, for `nanChoice` (`Config.forCall`). -/
  nanNumber : Nat := 0
  negativeDefaultNaN : Bool := false
  atomicException : Option Nat := none
  outOfMemoryException : Option Nat := none
  targetArch : TargetArch := .unknown
  /-- Hardware FMA support for `(Float32, Float64)` on the target CPU
  (`src/runtime_intrinsics.c:jl_have_fma`). -/
  haveFma : Option (Bool × Bool) := none
  floatToIntChoice : Option (FloatIntInput → Nat) := none
  /-- The value of byte `offset` of never-written memory in the object at heap address
  `addr`. Julia leaves such memory uninitialized, and data fields for which `new` gets no
  value, so any byte is allowed; `none` makes reading one a gap (`unwrittenGap`). -/
  uninitializedByte : Option (Nat → Nat → Nat) := none
  /-- The largest allocation in bytes that succeeds; larger ones throw
  `OutOfMemoryError`. The real limit depends on the machine. -/
  maxAllocation : Nat := 2^41
  /-- Where objects lie in memory, which differs from run to run of Julia. A seed picks
  one placement (`AddressLayout.start`), used for every number made from a pointer and
  for the identity hash of every mutable struct the call allocates; seeds `2k` and `2k+1`
  place any two objects in opposite orders. `none` keeps the address symbolic. -/
  addressChoice : Option Nat := none
  /-- src/builtins.c:310 and base/pointer.jl:310 compare bits. Different
  allocations may reuse storage. Without a placement, `none` leaves equality
  across allocations open, including when one pointer is one past the end. -/
  addressEquality : Option (Location → Location → Bool) := none
  /-- The bytes that a method in `World.textMethods` returns for its arguments, if they are plain values
  (`turnsIntoText`). `none` runs the method. -/
  text : Option (Nat → List Val → List UInt8) := none
  /-- Limit a call to operations that do not observe the caller's heap layout
  or stack, for proofs about individual methods (src/interpreter.c). -/
  localOnly : Bool := false
  /-- Imports can assume that Julia has enough memory. A replay observes
  `OutOfMemoryError` instead (src/gc-common.c). -/
  assumeMemory : Bool := false
  deriving Inhabited

def outOfMemoryGap : String := "allocation exceeds the available memory"

def Config.forWorld (w : World) : Config :=
  { negativeDefaultNaN := w.arch == "x86_64"
    -- Code for a CPU with FMA instructions fuses where it can, and so does the C runtime.
    fusedMuladd := if w.arch == "aarch64" then some fun _ _ => true else w.haveFma.map fun (_, double) _ _ => double
    targetArch := if w.arch == "aarch64" then .aarch64 else if w.arch == "x86_64" then .x86_64 else .unknown
    haveFma := w.haveFma.orElse fun _ => if w.arch == "aarch64" then some (true, true) else none
    atomicException := w.typenames.findKey? (fun d => d.name == "Core.ConcurrencyViolationError")
    outOfMemoryException := w.typenames.findKey? (fun d => d.name == "Core.OutOfMemoryError") }

/-- src/support/hashing.c:int64hash, which src/support/hashing.h:inthash applies to
addresses on 64-bit targets. -/
def int64Hash (key : Nat) : Nat :=
  let x := UInt64.ofNat key
  let x := (~~~x) + (x <<< 21)
  let x := (x ^^^ (x >>> 24)) * 265
  let x := (x ^^^ (x >>> 14)) * 21
  let x := x ^^^ (x >>> 28)
  (x + (x <<< 31)).toNat

/-! ## Placements of objects in memory

A placement divides user-space addresses from `base` on into `slotCount` windows and
gives each object, and each `DataType` layout, a window of its own. The seed permutes the
windows (`slot * multiplier + shift`, reversed for an odd seed) and moves each object
inside its window by a multiple of the alignment Julia guarantees every object of its
kind: 8 bytes for heap objects (src/julia_internal.h:jl_gc_szclass_align8 gives strings
no more) and 4 for layouts (src/datatype.c:jl_get_layout). -/

namespace AddressLayout

def base : Nat := 2^42
def windowSize : Nat := 2^26
def slotCount : Nat := 2^20
/-- Heap object `a` has slot `a` below this; layout `i` has slot `slotCount - 1 - i`. -/
def objectSlots : Nat := slotCount - 2^15

def multiplier (seed : Nat) : Nat := int64Hash (seed / 2) % (slotCount / 2) * 2 + 1
def shift (seed : Nat) : Nat := int64Hash (seed / 2) / slotCount % slotCount
def mirror (seed n count : Nat) : Nat := if seed % 2 == 0 then n else count - 1 - n

/-- The address of what has slot `slot`. -/
def start (seed slot : Nat) : Nat :=
  let window := mirror seed ((slot * multiplier seed + shift seed) % slotCount) slotCount
  let moved := mirror seed (int64Hash (int64Hash (seed / 2) + slot) % 1024) 1024
  base + windowSize * window + (if slot < objectSlots then 8 else 4) * moved

/-- The slot whose window is `window`. Newton's iteration doubles the number of correct low
bits of the multiplier's inverse, which starts at 3 and must reach the 20 of `slotCount`. -/
def slotAt (seed window : Nat) : Nat :=
  let m := multiplier seed
  let inverse := (List.range 3).foldl (fun x _ => x * (slotCount + 2 - m * x % slotCount) % slotCount) m
  (mirror seed window slotCount + slotCount - shift seed) * inverse % slotCount

end AddressLayout

/-- Whether this placement gives every use of a string constant an address of its own, and
types with equal layouts one layout address. Julia fixes neither for the model: the
runtime does not know which equal constants are one object, or which layouts
src/datatype.c:jl_get_layout found in its cache. -/
def Config.alternateSharing (cfg : Config) : Bool :=
  match cfg.addressChoice with
  | some seed => seed / 2 % 2 == 1
  | none => false

def sessionAddressGap : String :=
  "a numeric address the Julia session did not record"

/-- The number Julia code reads from a `Ptr` whose value is `p`. -/
def Config.addressNumber (cfg : Config) (p : Pointer) : Result Nat :=
  let limit := "the address of an object outside the chosen placement"
  match p, cfg.addressChoice with
  | .raw n, _ => .ok n
  | .addr (.session _) _, _ => .gap sessionAddressGap
  | _, none => .gap addressChoiceGap
  | .addr (.object a) x, some seed =>
    if a < AddressLayout.objectSlots then
      .ok ((AddressLayout.start seed a + x.bytes) % 2^64)
    else .gap limit
  | .addr (.layout i) x, some seed =>
    if i < AddressLayout.slotCount - AddressLayout.objectSlots then
      .ok ((AddressLayout.start seed (AddressLayout.slotCount - 1 - i) + x.bytes) % 2^64)
    else .gap limit

/-- src/genericmemory.c:jl_alloc_genericmemory and jl_string_to_genericmemory
return the type's instance for zero elements. The translator rejects other empty
buffers, such as those made by jl_ptr_to_genericmemory. -/
def emptyMemoryType (w : World) (heap : Heap) (a : Nat) : Option JType := do
  let some o := heap[a]? | none
  let .dt n _ := o.ty | none
  guard (n == w.wk.genericMemory)
  let some md := o.memory | none
  guard (md.length == 0)
  return o.ty

def sameEmptyMemory (w : World) (heap : Heap) (a b : Nat) : Bool :=
  match emptyMemoryType w heap a, emptyMemoryType w heap b with
  | some t, some u => typeEgal [] t u true
  | _, _ => false

/-- Two representatives of the same instance cannot be placed independently. -/
def emptyAlias (w : World) (heap : Heap) (p q : Pointer) : Bool :=
  match p, q with
  | .addr (.object a) _, .addr (.object b) _ => a != b && sameEmptyMemory w heap a b
  | _, _ => false

def emptyAddressGap : String := "the address of a shared empty memory"

/-- src/builtins.c:310,529; base/pointer.jl:18,310. A plain nonzero number
might equal a real address. Within one allocation compare byte displacements,
even if the references use different element sizes. -/
def addressEqual (w : World) (heap : Heap) (cfg : Config) (p q : Pointer) : Result Bool := do
  if emptyAlias w heap p q then return ← .gap emptyAddressGap
  if cfg.addressChoice.isSome then return (← cfg.addressNumber p) == (← cfg.addressNumber q)
  match p.location, q.location with
  | none, none => return p == q
  | some a, none | none, some a =>
    if (p == .raw 0 || q == .raw 0) && inAllocation w heap a then return false
    .gap addressChoiceGap
  | some a, some b =>
    if a.1 == b.1 then return (← offsetDifference w heap a b) == 0
    let some eq := cfg.addressEquality | return ← .gap addressChoiceGap
    return eq a b

def equalToNumber (w : World) (heap : Heap) (p : Pointer) (n : Nat) : Result Bool :=
  if n == 0 then addressEqual w heap {} p (.raw 0) else .gap addressChoiceGap

/-- src/runtime_intrinsics.c: a number becomes a pointer into a known allocation
only when the runtime has chosen a placement for this execution. -/
def Config.numberPointer (cfg : Config) (n : Nat) : Result Pointer := do
  let some seed := cfg.addressChoice | return .raw n
  if AddressLayout.base ≤ n && n < AddressLayout.base + AddressLayout.windowSize * AddressLayout.slotCount then
    let slot := AddressLayout.slotAt seed ((n - AddressLayout.base) / AddressLayout.windowSize)
    let offset := (n + 2^64 - AddressLayout.start seed slot) % 2^64
    if slot < AddressLayout.objectSlots then return .object slot offset
    if offset < 64 then return .addr (.layout (AddressLayout.slotCount - 1 - slot)) ⟨1, offset⟩
  return .raw n

/-- src/runtime_intrinsics.c:jl_add_ptr, jl_sub_ptr. A byte displacement can
wrap around zero and back without losing the allocation it came from. -/
def Config.movePointer (cfg : Config) (p : Pointer) (delta : Int) : Result Pointer :=
  if delta == 0 then .ok p
  else
    let moved := fun (n : Nat) => ((Int.ofNat n + delta) % 2^64).toNat
    match p with
    | .raw n => cfg.numberPointer (moved n)
    | .addr place x => .ok (.addr place ⟨1, moved x.bytes⟩)

/-- src/jltypes.c:jl_datatype_type field order: the metadata field of a `DataType`,
`UnionAll` or `TypeVar` that symbol `symbol` names. Looked up by the symbol's name,
so the runtime never searches the whole symbol table. -/
def typeFieldRole (w : World) (symbol : Nat) : Option Nat :=
  (w.symbols[symbol]?).bind (fun s => ["parameters", "super", "types", "abstract", "mutable",
    "size", "instance", "name", "var", "body", "lb", "ub", "flags", "layout"].idxOf? s)

/-- src/builtins.c:jl_get_atomic_order: the ordering that symbol `symbol` names. -/
def atomicOrderOf (w : World) (symbol : Nat) : Option AtomicOrder :=
  (w.symbols[symbol]?).bind (fun s => [("not_atomic",AtomicOrder.nonAtomic),("unordered",.unordered),
    ("monotonic",.monotonic),("acquire",.acquire),("release",.release),
    ("acquire_release",.acqRel),("sequentially_consistent",.seqCst)].lookup s)

def TVar.id : TVar → Nat | .mk i .. => i
def TVar.name : TVar → Nat | .mk _ n .. => n
def TVar.lower : TVar → JType | .mk _ _ l _ => l
def TVar.upper : TVar → JType | .mk _ _ _ u => u

def boolVal (w : World) (b : Bool) : Val := .bits (.dt w.wk.bool []) 8 (if b then 1 else 0)
def intVal (w : World) (i : Int) : Val := .bits (.dt w.wk.int64 []) 64 (BitVec.ofInt 64 i)
def uintVal (w : World) (n : Nat) : Val := .bits (.dt w.wk.uint64 []) 64 (BitVec.ofNat 64 n)
def nothingVal (w : World) : Val := .struct_ (.dt w.wk.nothing []) []
def stringVal (s : String) : Val := .str s.toUTF8.data.toList
def int32Val (w : World) (i : Int) : Val := .bits (.dt w.wk.int32 []) 32 (BitVec.ofInt 32 i)
/-- A `Ptr{Cvoid}` holding address `p`. -/
def ptrVal (w : World) (p : Pointer) : Val :=
  p.val (.dt w.wk.ptr [.ty (.dt w.wk.nothing [])])

/-- Unqualify an exported type name without non-reducing string search. -/
def shortTypeName (name : String) : String :=
  String.ofList ((name.toList.foldl (fun acc c => if c == '.' then [] else c::acc) []).reverse)

def asBool (w : World) : Val → Option Bool
  | .bits (.dt n []) 8 b => if n == w.wk.bool then some (b.toNat != 0) else none
  | _ => none

def asNat : Val → Option Nat
  | .bits _ _ b => some b.toNat
  | _ => none

/-- Symbol lookup is used only to construct or describe error values. -/
def symbolId (w : World) (name : String) : Result Nat :=
  match w.symbols.findKey? (· == name) with
  | some n => .ok n
  | none => .gap ("missing error symbol: " ++ name)

/-- src/rtutils.c:jl_error, jl_type_error_rt; src/gf.c:jl_method_error.
Field counts are checked against the exported declaration, so the runtime never
manufactures an exception with the wrong layout. -/
def exceptionVal (w : World) (name : Nat) (fields : List Val) : Result Val :=
  if containAddresses fields then .gap addressChoiceGap else
  match w.typenames[name]? with
  | none => .gap "missing exception type"
  | some d =>
    if d.fieldTypes.length == fields.length then .ok (.struct_ (.dt name []) fields)
    else .gap ("unsupported exception layout: " ++ d.name)

def raise (w : World) (name : Nat) (fields : List Val) : Result α :=
  (exceptionVal w name fields).bind Result.thrown

def errorResult (w : World) (s : String) : Result α :=
  raise w w.wk.errorException [stringVal s]

def typeError (w : World) (operation : String) (expected : JType) (got : Val)
    (context : String := "") : Result α := do
  let sym ← symbolId w operation
  raise w w.wk.typeError [.sym sym, stringVal context, .type_ expected, got]

def typeArgError (w : World) (operation : String) (got : Val) (context : String := "") : Result α :=
  typeError w operation w.wk.typeUniverse got context

/-- src/rtutils.c:jl_atomic_error. The exception has Julia's actual exported layout. -/
def atomicError (w : World) (cfg : Config) (message : String) : Result α :=
  match cfg.atomicException with
  | some n => raise w n [stringVal message]
  | none => .gap "missing concurrency-violation exception declaration"

/-- src/builtins.c:jl_get_atomic_order_checked. Validate the operation's direction. -/
def atomicOrder (w : World) (cfg : Config) (operation : String)
    (loading storing : Bool) (value : Val) : Result AtomicOrder :=
  match value with
  | .sym n =>
    match atomicOrderOf w n with
    | none => atomicError w cfg "invalid atomic ordering"
    | some o =>
      let valid := match o with
        | .nonAtomic | .seqCst => true
        | .unordered => loading != storing
        | .monotonic => loading || storing
        | .acquire => loading
        | .release => storing
        | .acqRel => loading && storing
        | .unspecified => false
      if valid then .ok o else atomicError w cfg "invalid atomic ordering"
  | _ => typeError w operation (.dt w.wk.symbol []) value

end J2L
