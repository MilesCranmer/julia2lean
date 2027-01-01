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
slot is a NULL reference. `addresses` holds each stored `Ptr` that points at an object
(`isAddress`), keyed by the offset of its eight-byte word: those bytes spell an address,
so reading them as numbers depends on where Julia places the object. -/
structure Cells where
  bytes : IdMap UInt8 := .empty
  refs : IdMap Val := .empty
  addresses : IdMap Nat := .empty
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
element). `zeroinit` is the memory type's `zeroinit` flag: Julia zero-fills such memory
and leaves other memory uninitialized. `isInstance` marks the shared empty memory of its
type (`DataType.instance`). `owner` is the heap address whose data window holds the
elements instead, as for the `Memory{UInt8}` that `jl_string_to_genericmemory` wraps
around a `String`'s bytes; its own `cells` are then unused. `readOnly` marks the bytes
the runtime gave a string literal (`jl_string_ptr`): literals are immutable values here,
so writing them is a gap. -/
structure MemoryData where
  storage : ElementStorage
  zeroinit : Bool
  length : Nat
  isInstance : Bool
  cells : Cells := {}
  owner : Option Nat := none
  readOnly : Bool := false
  deriving Inhabited

/-- The heap address whose window holds the data of the object at `a`. -/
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

/-- Addresses for the pointers Julia code can observe. The data of the memory
object at heap address `a`, or the fields of the mutable object there (the address
`pointer_from_objref` gives), start at `memoryAddress a` and must fit in a window of
`memoryWindow` bytes; the layout of entry `i` of `World.dataTypes` is at
`layoutAddress i`. These regions distinguish allocations, even when Julia reuses storage.
These values only identify what a `Ptr` points at. Julia's real addresses differ from
run to run, so the number a program sees comes from `Config.addressNumber`. -/
def memoryWindow : Nat := 2^41
def layoutBase : Nat := 2^62
def memoryAddress (a : Nat) : Nat := (a + 1) * memoryWindow
def layoutAddress (i : Nat) : Nat := layoutBase + 64 * i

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

/-- How far before an object a pointer still counts as pointing at that object, as in
`pointer(a) - 1 + i`. -/
def pointerSlack : Nat := 2^13

/-- What the value of a `Ptr` stands for. -/
inductive Pointee where
  /-- A number the program made, such as `C_NULL`. -/
  | raw
  /-- Something in the Julia session that was not exported (`opaqueBase`). -/
  | session
  /-- `offset` bytes from `memoryAddress a`. -/
  | object (a : Nat) (offset : Int)
  /-- `offset` bytes from `layoutAddress i`. -/
  | layout (i offset : Nat)

def pointee (p : Nat) : Pointee :=
  if isOpaque p then .session
  else if p + pointerSlack < memoryWindow || 2^63 ≤ p then .raw
  else if layoutBase ≤ p then .layout ((p - layoutBase) / 64) ((p - layoutBase) % 64)
  else
    let a := (p + pointerSlack) / memoryWindow - 1
    .object a (Int.ofNat p - Int.ofNat (memoryAddress a))

/-- Whether the value `p` of a `Ptr` stands for an address rather than a plain number. -/
def isAddress (p : Nat) : Bool :=
  match pointee p with
  | .raw => false
  | _ => true

/-- Whether `t` is `Ptr{T}` for some `T`. -/
def isPointerType (w : World) (t : JType) : Bool :=
  match t with
  | .dt n [.ty _] => n == w.wk.ptr
  | _ => false

/-- The heap object and byte offset that address `p` points into, if any. -/
def memoryOfAddress (p : Nat) : Option (Nat × Nat) :=
  if memoryWindow ≤ p && p < layoutBase then some (p / memoryWindow - 1, p % memoryWindow) else none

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

def sessionPointer (w : World) (v : Val) : Result Nat := do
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
  let p := opaqueBase + 16 * i + tag
  if !isOpaque p then return ← .gap "too many opaque session objects"
  return p

mutual
  /-- Tuples and simple vectors may carry a pointer-derived integer across calls.
  It cannot escape through a result, a type parameter, a store or a C call. -/
  def containsAddress (v : Val) : Bool :=
    match v with
    | .address .. => true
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

/-- What a pointer names, independent of the address Julia chose for it. -/
inductive Allocation where
  | object (index : Nat)
  | layout (index : Nat)
  | session (index : Nat)
  deriving DecidableEq

abbrev Location := Allocation × Int

def location (p : Nat) : Option Location :=
  match pointee p with
  | .object a x => some (.object a, x)
  | .layout i x => some (.layout i, x)
  | .session => some (.session p, 0)
  | .raw => none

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

/-- base/pointer.jl:310-315; src/jlapi.c:291. The model interns equal string
literals by content. Two uses need not refer to the same Julia allocation. -/
def offsetDifference (w : World) (heap : Heap) (a b : Location) : Result Int := do
  if a.1 != b.1 || !inAllocation w heap a || !inAllocation w heap b then
    return ← .gap addressChoiceGap
  if a.1 == .session literalHeader then return ← .gap addressChoiceGap
  if let .object i := a.1 then
    if ((heap[i]?).bind (·.memory)).any (·.readOnly) then return ← .gap addressChoiceGap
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

structure Config where
  elideBounds : Bool := false
  /-- Whether the `n`-th `muladd` of a run, counted from 0 and called at `site`, rounds
  once, as `fma` does, or twice. A site is the frame stack of the call: the method id and
  program counter of each frame, innermost first. Julia leaves the choice to the compiler:
  LLVM fuses a multiply and an add only when nothing else uses the product, so a
  `muladd(x, y, z)` whose `x*y` is also computed nearby stays unfused
  (`Base.Math.pow_body`), and copies of one call, such as the passes of an unrolled loop,
  can differ. `none` makes `muladd` a gap. -/
  fusedMuladd : Option (Nat → List (Nat × Nat) → Bool) := none
  /-- The sign and payload of a NaN that floating-point intrinsic `op` of width `n`
  returns, given the bits the target's instruction gives. LLVM leaves both unspecified
  (LangRef, "Behavior of Floating-Point NaN values"), so its optimizations change them,
  for example by rewriting `(-x)/y` as `-(x/y)`; only `neg`, `abs` and `copysign` are
  exact. `none` keeps the instruction's bits. -/
  nanChoice : Option (Builtin → Nat → Nat → Bool × Nat) := none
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
  `OutOfMemoryError`. The real limit depends on the machine. Values above
  `memoryWindow` (2 TiB) act as `memoryWindow`, the default. -/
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
  deriving Inhabited

/-- src/builtins.c:310,529; base/pointer.jl:18,310. A plain nonzero number
might be a real address, even when it happens to equal an internal pointer word. -/
def addressEqual (w : World) (heap : Heap) (cfg : Config) (p q : Nat) : Result Bool := do
  match location p, location q with
  | none, none => return p == q
  | some a, none | none, some a =>
    if (p == 0 || q == 0) && inAllocation w heap a then return false
    .gap addressChoiceGap
  | some a, some b =>
    if a.1 == b.1 then return (← offsetDifference w heap a b) == 0
    let some eq := cfg.addressEquality | return ← .gap addressChoiceGap
    return eq a b

def equalToNumber (w : World) (heap : Heap) (p n : Nat) : Result Bool :=
  if n == 0 then addressEqual w heap {} p 0 else .gap addressChoiceGap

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
def Config.addressNumber (cfg : Config) (p : Nat) : Result Nat :=
  let limit := "the address of an object past the first million, or past 64 MiB into an object"
  match pointee p, cfg.addressChoice with
  | .raw, _ => .ok p
  | .session, _ => .gap sessionAddressGap
  | _, none => .gap addressChoiceGap
  | .object a offset, some seed =>
    if a < AddressLayout.objectSlots && offset < Int.ofNat (AddressLayout.windowSize - pointerSlack) then
      .ok (Int.ofNat (AddressLayout.start seed a) + offset).toNat
    else .gap limit
  | .layout i offset, some seed =>
    if i < AddressLayout.slotCount - AddressLayout.objectSlots then
      .ok (AddressLayout.start seed (AddressLayout.slotCount - 1 - i) + offset)
    else .gap limit

/-- The value of the `Ptr` that Julia code makes from the number `n`; the inverse of
`Config.addressNumber`. -/
def Config.numberPointer (cfg : Config) (n : Nat) : Result Nat :=
  let unknown := "a pointer made from a number that is not the address of an object in this call"
  match pointee n, cfg.addressChoice with
  | .raw, none => .ok n
  | .session, _ => .gap sessionAddressGap
  | _, none => .gap addressChoiceGap
  | kind, some seed =>
    if AddressLayout.base ≤ n && n < AddressLayout.base + AddressLayout.windowSize * AddressLayout.slotCount then
      let slot := AddressLayout.slotAt seed ((n - AddressLayout.base) / AddressLayout.windowSize)
      let offset := Int.ofNat n - Int.ofNat (AddressLayout.start seed slot)
      if slot < AddressLayout.objectSlots then .ok (Int.ofNat (memoryAddress slot) + offset).toNat
      else if 0 ≤ offset && offset < 64 then
        .ok (layoutAddress (AddressLayout.slotCount - 1 - slot) + offset.toNat)
      else .gap unknown
    else match kind with
      | .raw => .ok n
      | _ => .gap unknown

/-- The value of a `Ptr` moved by `delta` bytes: 64-bit wrapping arithmetic on addresses.
Without a chosen placement a pointer can only move around the object it points at. -/
def Config.movePointer (cfg : Config) (p : Nat) (delta : Int) : Result Nat :=
  if delta == 0 then .ok p
  else
    let moved := fun (address : Nat) => ((Int.ofNat address + delta) % 2^64).toNat
    match cfg.addressChoice with
    | some _ => do cfg.numberPointer (moved (← cfg.addressNumber p))
    | none => match pointee p, pointee (moved p) with
      | .raw, .raw => .ok (moved p)
      | .session, _ | _, .session => .gap sessionAddressGap
      | .object a _, .object b _ => if a == b then .ok (moved p) else .gap addressChoiceGap
      | .layout i _, .layout j _ => if i == j then .ok (moved p) else .gap addressChoiceGap
      | _, _ => .gap addressChoiceGap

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
def ptrVal (w : World) (p : Nat) : Val :=
  .bits (.dt w.wk.ptr [.ty (.dt w.wk.nothing [])]) 64 (BitVec.ofNat 64 p)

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
