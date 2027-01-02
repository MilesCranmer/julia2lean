import Julia2Lean.IdMap

/-!
# Julia lowered IR, types and values as Lean data

This file is the interface between the translator (`translator/translate.jl`) and
the runtime (`Julia2Lean/Runtime/`). The translator writes Lean files that build a
`World` out of these constructors; the runtime executes it. Nothing here has
behaviour; every rule of Julia's semantics lives in the runtime.

Conventions:
* Every index taken from a Julia `CodeInfo` (`SSAValue`, `SlotNumber`, statement
  labels of `GotoNode`/`GotoIfNot`/`EnterNode`) is 1-based, exactly as in Julia.
* Identifiers are interned by the translator. A type-name id is a key of
  `World.typenames`, a symbol id of `World.symbols`, a global id of
  `World.globals`, a method id of `World.methods`, a module id of
  `World.modules` (all `IdMap`s, see `Julia2Lean/IdMap.lean`). A `TypeVar` id is
  unique per Julia `TypeVar` object; the runtime allocates fresh ids starting at
  `World.nextTVar`.
-/

namespace J2L

/-- Julia 1.13.3's builtin functions (`Core.Builtin`) and intrinsics
(`Core.IntrinsicFunction`), spelled exactly as in Julia. -/
inductive Builtin where
  | «<:» | «===» | «_abstracttype» | «_apply_iterate» | «_call_in_world»
  | «_call_in_world_total» | «_call_latest» | «_compute_sparams» | «_defaultctors»
  | «_equiv_typedef» | «_expr» | «_import» | «_primitivetype» | «_setsuper!»
  | «_structtype» | «_svec_len» | «_svec_ref» | «_typebody!» | «_typevar»
  | «_using» | «abs_float» | «add_float» | «add_float_fast» | «add_int»
  | «add_ptr» | «and_int» | «applicable» | «apply_type» | «ashr_int»
  | «atomic_fence» | «atomic_pointermodify» | «atomic_pointerref»
  | «atomic_pointerreplace» | «atomic_pointerset» | «atomic_pointerswap»
  | «bitcast» | «bswap_int» | «ceil_llvm» | «cglobal» | «checked_sadd_int»
  | «checked_sdiv_int» | «checked_smul_int» | «checked_srem_int»
  | «checked_ssub_int» | «checked_uadd_int» | «checked_udiv_int»
  | «checked_umul_int» | «checked_urem_int» | «checked_usub_int»
  | «compilerbarrier» | «copysign_float» | «ctlz_int» | «ctpop_int» | «cttz_int»
  | «current_scope» | «declare_const» | «declare_global» | «div_float»
  | «div_float_fast» | «donotdelete» | «eq_float» | «eq_float_fast» | «eq_int»
  | «fieldtype» | «finalizer» | «flipsign_int» | «floor_llvm» | «fma_float»
  | «fpext» | «fpiseq» | «fptosi» | «fptoui» | «fptrunc» | «get_binding_type»
  | «getfield» | «getglobal» | «getproperty» | «have_fma» | «ifelse»
  | «invoke» | «invoke_in_world» | «invokelatest» | «isa» | «isdefined»
  | «isdefinedglobal» | «le_float» | «le_float_fast» | «llvmcall» | «lshr_int»
  | «lt_float» | «lt_float_fast» | «max_float» | «max_float_fast» | «memorynew»
  | «memoryref_isassigned» | «memoryrefget» | «memoryrefmodify!» | «memoryrefnew»
  | «memoryrefoffset» | «memoryrefreplace!» | «memoryrefset!»
  | «memoryrefsetonce!» | «memoryrefswap!» | «min_float» | «min_float_fast»
  | «modifyfield!» | «modifyglobal!» | «mul_float» | «mul_float_fast»
  | «mul_int» | «muladd_float» | «ne_float» | «ne_float_fast» | «ne_int»
  | «neg_float» | «neg_float_fast» | «neg_int» | «nfields» | «not_int»
  | «or_int» | «pointerref» | «pointerset» | «replacefield!» | «replaceglobal!»
  | «rint_llvm» | «sdiv_int» | «setfield!» | «setfieldonce!» | «setglobal!»
  | «setglobalonce!» | «setproperty!» | «sext_int» | «shl_int» | «sitofp»
  | «sizeof» | «sle_int» | «slt_int» | «sqrt_llvm» | «sqrt_llvm_fast»
  | «srem_int» | «sub_float» | «sub_float_fast» | «sub_int» | «sub_ptr»
  | «svec» | «swapfield!» | «swapglobal!» | «throw» | «throw_methoderror»
  | «trunc_int» | «trunc_llvm» | «tuple» | «typeassert» | «typeof»
  | «udiv_int» | «uitofp» | «ule_int» | «ult_int» | «urem_int» | «xor_int»
  | «zext_int»
  /-- The end of `modifyfield!` and its kin. It is not a Julia function, so no translated code names it. -/
  | modifyStore
  deriving Repr, DecidableEq, Inhabited

/-- The exact Julia name of a builtin or intrinsic; reduces in the kernel. -/
def Builtin.name : Builtin → String
  | .«<:» => "<:" | .«===» => "===" | ._abstracttype => "_abstracttype"
  | ._apply_iterate => "_apply_iterate" | ._call_in_world => "_call_in_world"
  | ._call_in_world_total => "_call_in_world_total" | ._call_latest => "_call_latest"
  | ._compute_sparams => "_compute_sparams" | ._defaultctors => "_defaultctors"
  | ._equiv_typedef => "_equiv_typedef" | ._expr => "_expr" | ._import => "_import"
  | ._primitivetype => "_primitivetype" | .«_setsuper!» => "_setsuper!"
  | ._structtype => "_structtype" | ._svec_len => "_svec_len" | ._svec_ref => "_svec_ref"
  | .«_typebody!» => "_typebody!" | ._typevar => "_typevar" | ._using => "_using"
  | .abs_float => "abs_float" | .add_float => "add_float" | .add_float_fast => "add_float_fast"
  | .add_int => "add_int" | .add_ptr => "add_ptr" | .and_int => "and_int"
  | .applicable => "applicable" | .apply_type => "apply_type" | .ashr_int => "ashr_int"
  | .atomic_fence => "atomic_fence" | .atomic_pointermodify => "atomic_pointermodify"
  | .atomic_pointerref => "atomic_pointerref" | .atomic_pointerreplace => "atomic_pointerreplace"
  | .atomic_pointerset => "atomic_pointerset" | .atomic_pointerswap => "atomic_pointerswap"
  | .bitcast => "bitcast" | .bswap_int => "bswap_int" | .ceil_llvm => "ceil_llvm"
  | .cglobal => "cglobal" | .checked_sadd_int => "checked_sadd_int"
  | .checked_sdiv_int => "checked_sdiv_int" | .checked_smul_int => "checked_smul_int"
  | .checked_srem_int => "checked_srem_int" | .checked_ssub_int => "checked_ssub_int"
  | .checked_uadd_int => "checked_uadd_int" | .checked_udiv_int => "checked_udiv_int"
  | .checked_umul_int => "checked_umul_int" | .checked_urem_int => "checked_urem_int"
  | .checked_usub_int => "checked_usub_int" | .compilerbarrier => "compilerbarrier"
  | .copysign_float => "copysign_float" | .ctlz_int => "ctlz_int"
  | .ctpop_int => "ctpop_int" | .cttz_int => "cttz_int"
  | .current_scope => "current_scope" | .declare_const => "declare_const"
  | .declare_global => "declare_global" | .div_float => "div_float"
  | .div_float_fast => "div_float_fast" | .donotdelete => "donotdelete"
  | .eq_float => "eq_float" | .eq_float_fast => "eq_float_fast" | .eq_int => "eq_int"
  | .fieldtype => "fieldtype" | .finalizer => "finalizer" | .flipsign_int => "flipsign_int"
  | .floor_llvm => "floor_llvm" | .fma_float => "fma_float" | .fpext => "fpext"
  | .fpiseq => "fpiseq" | .fptosi => "fptosi" | .fptoui => "fptoui"
  | .fptrunc => "fptrunc" | .get_binding_type => "get_binding_type"
  | .getfield => "getfield" | .getglobal => "getglobal" | .getproperty => "getproperty"
  | .have_fma => "have_fma" | .ifelse => "ifelse" | .invoke => "invoke"
  | .invoke_in_world => "invoke_in_world" | .invokelatest => "invokelatest"
  | .isa => "isa" | .isdefined => "isdefined" | .isdefinedglobal => "isdefinedglobal"
  | .le_float => "le_float" | .le_float_fast => "le_float_fast" | .llvmcall => "llvmcall"
  | .lshr_int => "lshr_int" | .lt_float => "lt_float" | .lt_float_fast => "lt_float_fast"
  | .max_float => "max_float" | .max_float_fast => "max_float_fast"
  | .memorynew => "memorynew" | .memoryref_isassigned => "memoryref_isassigned"
  | .memoryrefget => "memoryrefget" | .«memoryrefmodify!» => "memoryrefmodify!"
  | .memoryrefnew => "memoryrefnew" | .memoryrefoffset => "memoryrefoffset"
  | .«memoryrefreplace!» => "memoryrefreplace!" | .«memoryrefset!» => "memoryrefset!"
  | .«memoryrefsetonce!» => "memoryrefsetonce!" | .«memoryrefswap!» => "memoryrefswap!"
  | .min_float => "min_float" | .min_float_fast => "min_float_fast"
  | .«modifyfield!» => "modifyfield!" | .«modifyglobal!» => "modifyglobal!"
  | .mul_float => "mul_float" | .mul_float_fast => "mul_float_fast"
  | .mul_int => "mul_int" | .muladd_float => "muladd_float" | .ne_float => "ne_float"
  | .ne_float_fast => "ne_float_fast" | .ne_int => "ne_int" | .neg_float => "neg_float"
  | .neg_float_fast => "neg_float_fast" | .neg_int => "neg_int" | .nfields => "nfields"
  | .not_int => "not_int" | .or_int => "or_int" | .pointerref => "pointerref"
  | .pointerset => "pointerset" | .«replacefield!» => "replacefield!"
  | .«replaceglobal!» => "replaceglobal!" | .rint_llvm => "rint_llvm"
  | .sdiv_int => "sdiv_int" | .«setfield!» => "setfield!"
  | .«setfieldonce!» => "setfieldonce!" | .«setglobal!» => "setglobal!"
  | .«setglobalonce!» => "setglobalonce!" | .«setproperty!» => "setproperty!"
  | .sext_int => "sext_int" | .shl_int => "shl_int" | .sitofp => "sitofp"
  | .sizeof => "sizeof" | .sle_int => "sle_int" | .slt_int => "slt_int"
  | .sqrt_llvm => "sqrt_llvm" | .sqrt_llvm_fast => "sqrt_llvm_fast"
  | .srem_int => "srem_int" | .sub_float => "sub_float" | .sub_float_fast => "sub_float_fast"
  | .sub_int => "sub_int" | .sub_ptr => "sub_ptr" | .svec => "svec"
  | .«swapfield!» => "swapfield!" | .«swapglobal!» => "swapglobal!" | .throw => "throw"
  | .throw_methoderror => "throw_methoderror" | .trunc_int => "trunc_int"
  | .trunc_llvm => "trunc_llvm" | .tuple => "tuple" | .typeassert => "typeassert"
  | .typeof => "typeof" | .udiv_int => "udiv_int" | .uitofp => "uitofp"
  | .ule_int => "ule_int" | .ult_int => "ult_int" | .urem_int => "urem_int"
  | .xor_int => "xor_int" | .zext_int => "zext_int" | .modifyStore => "the store of a modify builtin"

/-- What a pointer names, independent of the address Julia chose for it. -/
inductive Allocation where
  | object (index : Nat)
  | layout (index : Nat)
  | session (index : Nat)
  deriving Repr, DecidableEq

/-- src/genericmemory.c: keep a memory reference in element units until a
byte address is needed. Ordinary byte offsets have stride 1. -/
structure Offset where
  stride : Nat
  index : Nat
  deriving Repr, DecidableEq

/-- src/runtime_intrinsics.c:jl_add_ptr. Address arithmetic wraps at 64 bits. -/
def Offset.bytes (o : Offset) : Nat := o.stride * o.index % 2^64

mutual

/-- A Julia type, as a value of `Type`. -/
inductive JType where
  /-- A `DataType`: type name applied to parameters, abstract or concrete.
  Tuple types use `World.wk.tuple` with one parameter per element; a trailing
  `Vararg` element is a `vararg` type. `Type{T}` uses `World.wk.type_`. -/
  | dt (name : Nat) (params : List TParam)
  /-- `Union{...}` with at least two members, as Julia normalized it. -/
  | union (members : List JType)
  /-- `body where v`. -/
  | unionAll (v : TVar) (body : JType)
  /-- An occurrence of the type variable with this id. -/
  | var (id : Nat)
  /-- `Union{}`. -/
  | bottom
  /-- `Vararg`, `Vararg{T}` or `Vararg{T,N}`; only valid as the last tuple parameter. -/
  | vararg (elt : Option JType) (count : Option TParam)

/-- A type parameter: a type, or a value Julia accepts as a type parameter
(an isbits value, a `Symbol`, or a tuple of those). -/
inductive TParam where
  | ty (t : JType)
  | val (v : Val)

/-- A Julia `TypeVar` object: identity, name (symbol id), lower and upper bound. -/
inductive TVar where
  | mk (id : Nat) (name : Nat) (lb : JType) (ub : JType)

/-- A Julia value. -/
inductive Val where
  /-- An instance of a primitive type (`Int64`, `UInt8`, `Bool`, `Float64`, `Char`,
  `Ptr{T}`, ...): its type and its bits. `w` is `8 * sizeof(ty)`. -/
  | bits (ty : JType) (w : Nat) (b : BitVec w)
  /-- An instance of an immutable composite type: tuples, `Complex`, `Rational`,
  `nothing`, the singleton instance of a function type, and so on. Field values in
  declaration order. -/
  | struct_ (ty : JType) (fields : List Val)
  /-- A reference to a heap object (mutable struct, `Memory`, `Array`, `Core.Box`).
  Empty `Memory` objects of one type represent its shared instance
  (src/genericmemory.c:jl_alloc_genericmemory). -/
  | obj (addr : Nat)
  /-- A type used as a value (`Int64`, `Rational`, `Union{Int8,UInt8}`, ...). -/
  | type_ (t : JType)
  /-- A `TypeVar` used as a value. -/
  | tvar (v : TVar)
  /-- A `Symbol` (symbol id). -/
  | sym (id : Nat)
  /-- A `String`, as its UTF-8 bytes. Strings are `===` when their bytes are equal. -/
  | str (bytes : List UInt8)
  /-- A `Core.SimpleVector`. -/
  | svec (elems : List Val)
  /-- A builtin function or intrinsic. -/
  | builtin (b : Builtin)
  /-- A `Module` (module id). -/
  | module_ (id : Nat)
  /-- A `Core.TypeName`: the name `World.typenames[id]` shared by a family of types, such
  as `Rational` for every `Rational{T}`. Two are `===` exactly when their ids are equal. -/
  | typeName (id : Nat)
  /-- A pointer into an allocation, or the Int64 or UInt64 obtained by
  bitcasting it (base/boot.jl). Plain numbers such as `C_NULL` use `bits`. -/
  | pointer (ty : JType) (place : Allocation) (offset : Offset)

end

instance : Inhabited JType := ⟨.bottom⟩
instance : Inhabited TParam := ⟨.ty .bottom⟩
instance : Inhabited TVar := ⟨.mk 0 0 .bottom .bottom⟩
instance : Inhabited Val := ⟨.sym 0⟩

deriving instance Repr for JType, TParam, TVar, Val

/-- An operand of a lowered-IR expression. -/
inductive Arg where
  /-- `SSAValue(i)`: the value of statement `i`. -/
  | ssa (i : Nat)
  /-- `SlotNumber(i)` (also `Core.Argument(i)`); slot 1 is `#self#`. -/
  | slot (i : Nat)
  /-- `GlobalRef(mod, name)`, resolved to its `World.globals` entry. -/
  | global_ (g : Nat)
  /-- A literal, or the value inside a `QuoteNode`. -/
  | lit (v : Val)
  /-- An operand the translator cannot export: a literal such as a quoted `Expr` (mutable,
  so Julia shares one object across evaluations), or a nested expression that lowering
  keeps for codegen, such as the `(name, library)` tuple of `cglobal`. Evaluating it is a
  model gap that carries `reason`. -/
  | untranslated (reason : String)
  deriving Inhabited

/-- A value-producing lowered-IR expression (the right-hand side of a statement). -/
inductive Rhs where
  /-- A bare operand. -/
  | arg (a : Arg)
  /-- `Expr(:call, f, args...)`. -/
  | call (f : Arg) (args : List Arg)
  /-- `Expr(:new, T, args...)`. -/
  | new_ (ty : Arg) (args : List Arg)
  /-- `Expr(:splatnew, T, tuple)`. -/
  | splatnew (ty : Arg) (tup : Arg)
  /-- `Expr(:static_parameter, i)`, 1-based. -/
  | staticParam (i : Nat)
  /-- `Expr(:the_exception)`. -/
  | theException
  /-- `Expr(:isdefined, SlotNumber(i))`. -/
  | isdefinedSlot (i : Nat)
  /-- `Expr(:isdefined, GlobalRef)`. -/
  | isdefinedGlobal (g : Nat)
  /-- `Expr(:isdefined, Expr(:static_parameter, i))`, 1-based. -/
  | isdefinedStaticParam (i : Nat)
  /-- `Expr(:boundscheck)` (`none`) or `Expr(:boundscheck, b)`. -/
  | boundscheck (b : Option Bool)
  /-- `Expr(:foreigncall, ...)`: target symbol, library name if given, the declared
  return type (it may mention the method's static parameters), and the operands that
  are passed (the C arguments, without the GC roots). -/
  | foreigncall (name : String) (lib : Option String) (ret : JType) (args : List Arg)
  /-- `Expr(:gc_preserve_begin, args...)`. -/
  | gcPreserveBegin (args : List Arg)
  /-- `Expr(:gc_preserve_end, token)`. -/
  | gcPreserveEnd (token : Arg)
  /-- `Expr(:copyast, x)`. -/
  | copyast (a : Arg)
  /-- Any other expression head, kept by name so the runtime can report it. The
  translator never drops a statement. -/
  | other (head : String)
  deriving Inhabited

/-- A lowered-IR statement. Statement `i`'s value is `SSAValue(i)`. -/
inductive Stmt where
  /-- Evaluate `r`; its value becomes this statement's SSA value. -/
  | eval (r : Rhs)
  /-- `slot = r`; the value also becomes this statement's SSA value. -/
  | assign (slot : Nat) (r : Rhs)
  /-- `GotoNode(dest)`. -/
  | goto (dest : Nat)
  /-- `GotoIfNot(cond, dest)`. -/
  | gotoIfNot (cond : Arg) (dest : Nat)
  /-- `ReturnNode(v)`. -/
  | ret (v : Arg)
  /-- `ReturnNode()` with no value: unreachable. -/
  | unreachable
  /-- `NewvarNode(slot)`: the slot becomes undefined. -/
  | newvar (slot : Nat)
  /-- `EnterNode(catchDest[, scope])`; `catchDest = 0` means no handler. -/
  | enter (catchDest : Nat) (scope : Option Arg)
  /-- `Expr(:leave, tokens...)`; tokens are the SSA values of `enter` statements
  (or `nothing`, kept as `lit`). -/
  | leave (tokens : List Arg)
  /-- `Expr(:pop_exception, token)`. -/
  | popException (token : Arg)
  /-- `nothing`, `LineNumberNode`, `Expr(:meta)`, `Expr(:loopinfo)`. -/
  | nop
  deriving Inhabited

/-- A method body: Julia's lowered `CodeInfo` (`Base.uncompressed_ir(method)`). -/
structure CodeInfo where
  /-- Statement `i` is `code[i-1]`. -/
  code : IdMap Stmt
  /-- `inbounds[i-1]` is the `IR_FLAG_INBOUNDS` bit of statement `i`'s `ssaflags`. -/
  inbounds : Array Bool
  /-- Slot `i` is named `slotNames[i-1]` (symbol id). -/
  slotNames : Array Nat
  propagateInbounds : Bool
  deriving Inhabited

/-- A method in the method table. -/
structure MethodDef where
  /-- `string(method)`, e.g. `"hash(x::Real, h::UInt64) @ Base hashing.jl:139"`. -/
  name : String
  /-- `method.sig`, including the function type as the first tuple element. -/
  sig : JType
  nargs : Nat
  isva : Bool
  /-- Number of static parameters (`length(method.sparam_syms)`). -/
  nsparams : Nat
  /-- The method is visible in worlds `minWorld ≤ w ≤ maxWorld`. -/
  minWorld : Nat
  maxWorld : Nat
  /-- Ids of methods whose signature intersects this one and for which Julia's
  `Base.morespecific(this.sig, that.sig)` is true, or that it replaced. -/
  moreSpecificThan : List Nat
  /-- The lowered body; `none` when this method's body was not translated (calling
  it is a model gap, never a Julia outcome) or is `@generated`. -/
  body : Option CodeInfo
  /-- For a method with a `@generated` body: the lowered code compiled Julia runs for
  each translated specialization (`Core.Compiler.retrieve_code_info`: the generator's
  expansion, or the fallback body when Julia may not call the generator), keyed by the
  specialization's argument types. -/
  staged : List (JType × CodeInfo) := []
  deriving Inhabited

/-- What kind of type a type name declares. -/
inductive TypeKind where
  | abstract
  | primitive (bits : Nat)
  | struct_ (mutable : Bool)
  /-- A type the runtime implements natively (`Tuple`, `DataType`, `String`,
  `Symbol`, `Core.SimpleVector`, `GenericMemory`, ...). -/
  | special
  deriving Repr, DecidableEq, Inhabited

/-- The fields of a Julia `Core.TypeName` that its declaration does not determine, as
Julia holds them (`src/julia.h:jl_typename_t`). -/
structure TypeNameMeta where
  /-- `name` and `singletonname` (symbol ids) and `module` (module id). -/
  symbol : Nat
  singletonName : Nat
  module_ : Nat
  /-- The `flags` byte: bit 0 `abstract`, bit 1 `mutabl`, bit 2 `mayinlinealloc`. -/
  flags : Nat
  maxMethods : Nat
  constpropHeuristic : Nat
  concreteOnly : Bool
  /-- src/builtins.c:jl_object_id_ reads the type name's cached hash. -/
  objectId : Option Nat := none
  deriving Inhabited

/-- A Julia `TypeName`: one declared type constructor such as `Rational`. -/
structure TypeNameDef where
  /-- Fully qualified name, e.g. `"Base.Rational"`, `"Main.CanaryFrac"`. -/
  name : String
  /-- The type parameters of the declaration, outermost first (`Rational`:
  `T <: Integer`). -/
  params : List TVar
  /-- The declared supertype, in terms of `params` (`Any` for `Any`). -/
  super : JType
  kind : TypeKind
  /-- Field names (symbol ids) and declared field types in terms of `params`. -/
  fieldNames : List Nat
  fieldTypes : List JType
  /-- 1-based indices of fields declared `const`, from Julia's type metadata. -/
  constFields : List Nat
  /-- 1-based indices of fields declared `@atomic`, from Julia's type metadata. -/
  atomicFields : List Nat
  /-- Number of leading fields `new` must initialize (`length(fieldnames) -
  n_uninitialized`). -/
  nInitialized : Nat
  /-- `none` when the translator did not export it; reading those fields is a gap. -/
  metadata : Option TypeNameMeta := none
  deriving Inhabited

/-- One field of a struct's memory layout (src/julia.h, `jl_fielddesc32_t`): whether
the field holds a reference, its size in bytes, and its byte offset. -/
structure FieldDesc where
  isptr : Bool
  size : Nat
  offset : Nat
  deriving Repr, Inhabited

/-- What Julia's runtime stores for one `DataType` object (src/julia.h,
`jl_datatype_t`), as the translator read it. -/
structure DataTypeInfo where
  /-- The `flags` field (`UInt16`: isconcretetype, isbitstype, zeroinit, ...). -/
  flags : Val
  /-- `unsafe_load` of the `layout` pointer, a `Base.DataTypeLayout`; `none` when
  the pointer is NULL (abstract types and other types without a layout). -/
  layout : Option Val
  /-- The field descriptors stored after the layout, one per field. -/
  fields : List FieldDesc
  /-- Whether the `instance` field is set: the singleton of a field-less type, or
  the shared empty memory of a `GenericMemory` type. -/
  hasInstance : Bool
  /-- src/builtins.c:jl_object_id for this exported DataType object. -/
  objectId : Option Nat := none
  /-- `jl_stored_inline` of this type (src/datatype.c): whether arrays store its
  values inline. It depends on the type name's `mayinlinealloc` flag. -/
  storedInline : Bool
  deriving Inhabited

/-- The `restriction` of a binding partition (src/julia.h:jl_binding_partition_t): what
it holds depends on the partition's kind. -/
inductive Restriction where
  /-- Undefined (NULL), as for `PARTITION_KIND_GUARD`, `FAILED`, `DECLARED` and
  `UNDEF_CONST`. -/
  | none
  /-- A value: the constant of a `CONST`, `CONST_IMPORT` or `IMPLICIT_CONST` partition,
  the type restriction of a `GLOBAL` one. -/
  | value (v : Val)
  /-- A binding object (`EXPLICIT`, `IMPORTED`, `IMPLICIT_GLOBAL`): the binding of the
  `World.globals` entry with this id. -/
  | binding (g : Nat)
  /-- A value the translator could not export, for this reason. -/
  | unexported (reason : String)
  deriving Inhabited

/-- A `Core.BindingPartition` (src/julia.h:jl_binding_partition_t): the binding's state
in the worlds `minWorld ≤ w ≤ maxWorld`. -/
structure PartitionDef where
  /-- The whole `kind` word: the partition kind in the low four bits
  (`PARTITION_MASK_KIND`) and the flags `PARTITION_FLAG_EXPORTED` (0x10),
  `DEPRECATED` (0x20) and `DEPWARN` (0x40) above them. -/
  kind : Nat
  minWorld : Nat
  maxWorld : Nat
  restriction : Restriction
  deriving Inhabited

/-- A `Core.Binding` object (src/julia.h:jl_binding_t) as the session holds it. -/
structure BindingDef where
  /-- The `flags` byte (`BINDING_FLAG_*`). -/
  flags : Nat
  /-- Whether `value` (the value of a non-constant global) is set; the value itself is
  not exported. -/
  hasValue : Bool
  /-- Whether `backedges` is set; its contents are not exported. -/
  hasBackedges : Bool
  /-- The chain from `partitions` along `next`, newest `minWorld` first, as
  src/module.c:jl_get_binding_partition walks it. -/
  partitions : List PartitionDef
  deriving Inhabited

/-- A global binding `mod.name`. `value` is `some v` for a constant binding and
`none` when the translator did not export it (reading it is a model gap). -/
structure GlobalDef where
  mod : Nat
  name : Nat
  value : Option Val
  /-- src/module.c:jl_boundp with imports followed: in the session, the binding is a
  constant or a global holding a value. Code cannot write globals in this fragment
  (`setglobal!` is a gap), so this holds for every replayed call. -/
  bound : Bool
  /-- jl_boundp without following imports: false when `mod` imports `name`. -/
  boundHere : Bool
  /-- src/module.c:jl_is_const in the session: the binding, imports followed, is a
  constant (`PARTITION_KIND_CONST`, `CONST_IMPORT` or `IMPLICIT_CONST`). -/
  constant : Bool
  /-- The binding object of `mod.name` after the translator's lookups resolved it, or
  `none` when the module has no binding object for `name`
  (src/module.c:jl_get_module_binding with `alloc = 0`). The runtime creates the
  `Core.Binding` and `Core.BindingPartition` objects from it on first use. -/
  binding : Option BindingDef
  deriving Inhabited

/-- A field of an object in `World.heap`. -/
inductive InitVal where
  | val (v : Val)
  /-- A `GenericMemoryRef` to element `index` (1-based, as `Base.memoryrefoffset`
  returns it) of the memory object at heap address `mem`. -/
  | memoryRef (mem : Nat) (index : Nat)
  deriving Inhabited

/-- A mutable object of the Julia session, at the heap address given by its position in
`World.heap`. `none` is an undefined field or a never-assigned element. -/
inductive HeapDef where
  /-- A mutable struct and its fields in declaration order. -/
  | struct_ (ty : JType) (fields : List (Option InitVal))
  /-- A `GenericMemory` and its elements. Empty memories in the image are
  exported only for `DataType.instance` (src/staticdata.c). -/
  | memory (ty : JType) (elements : List (Option Val))
  deriving Inhabited

/-- Method-table bucket. Julia dispatch considers the methods of the callee's
bucket; a call whose bucket is missing from `World.table` is a model gap. -/
inductive BucketKey where
  /-- Methods whose first signature element is the non-abstract `DataType` with
  this type name (functions, callable structs, `Core.kwcall`). -/
  | fn (typename : Nat)
  /-- Constructor methods whose first element is `Type{X}` with `X` headed by
  this type name. -/
  | ctor (typename : Nat)
  /-- Constructor methods whose first element is `Type{T}` with no fixed head. -/
  | ctorAny
  deriving Repr, DecidableEq, Inhabited

/-- The key of a bucket in `World.table`. -/
def BucketKey.index : BucketKey → Nat
  | .ctorAny => 0
  | .fn n => 2 * n + 1
  | .ctor n => 2 * n + 2

/-- Type names the runtime needs by role. -/
structure WellKnown where
  any : Nat
  tuple : Nat
  namedTuple : Nat
  type_ : Nat
  /-- The actual Julia `Type` object, including its UnionAll binder. -/
  typeUniverse : JType
  dataType : Nat
  unionAll : Nat
  union : Nat
  typeofBottom : Nat
  typeofVararg : Nat
  typeVar : Nat
  symbol : Nat
  typeName : Nat
  string : Nat
  module_ : Nat
  simpleVector : Nat
  nothing : Nat
  bool : Nat
  int8 : Nat
  int16 : Nat
  int32 : Nat
  int64 : Nat
  int128 : Nat
  uint8 : Nat
  uint16 : Nat
  uint32 : Nat
  uint64 : Nat
  uint128 : Nat
  float16 : Nat
  float32 : Nat
  float64 : Nat
  char : Nat
  function : Nat
  builtin : Nat
  intrinsicFunction : Nat
  box : Nat
  genericMemory : Nat
  genericMemoryRef : Nat
  array : Nat
  ptr : Nat
  methodError : Nat
  typeError : Nat
  undefVarError : Nat
  boundsError : Nat
  divideError : Nat
  inexactError : Nat
  overflowError : Nat
  argumentError : Nat
  errorException : Nat
  fieldError : Nat
  undefRefError : Nat
  /-- `Core.Expr`, built by `Core._expr` and copied by `Expr(:copyast, x)`. -/
  expr : Nat
  /-- `Core.Binding` and `Core.BindingPartition`, the binding objects the runtime creates
  from `GlobalDef.binding`, and `Core.GlobalRef`. -/
  binding : Nat
  bindingPartition : Nat
  globalRef : Nat
  /-- `Base.Pair` and `Core.Method`. -/
  pair : Nat := 0
  method_ : Nat := 0
  /-- `Base.iterate`, called by `Core._apply_iterate` on non-tuple arguments. -/
  iterateFn : Option Val
  deriving Inhabited

/-- Everything the translator exported from one Julia session. -/
structure World where
  /-- `string(VERSION)` and `Base.GIT_VERSION_INFO.commit`. -/
  julia : String
  /-- `Base.get_world_counter()` when the translator ran; calls run in this world. -/
  age : Nat
  /-- `string(Sys.ARCH)`, e.g. `"aarch64"` or `"x86_64"`; selects target-specific
  behaviour such as the payload of NaNs created by invalid float operations. -/
  arch : String
  /-- `Core.Intrinsics.have_fma` on the exporting machine for `(Float32, Float64)`,
  or `none` when not recorded. -/
  haveFma : Option (Bool × Bool) := none
  symbols : IdMap String
  /-- src/symbol.c:hash_symbol, cached in each exported Symbol. -/
  symbolObjectIds : IdMap Nat := .empty
  modules : IdMap String
  typenames : IdMap TypeNameDef
  globals : IdMap GlobalDef
  methods : IdMap MethodDef
  /-- Method ids of each bucket, keyed by `BucketKey.index`. -/
  table : IdMap (List Nat)
  /-- `typeof` of every builtin and intrinsic present in this Julia version. -/
  builtinTypes : List (Builtin × JType)
  /-- Every `DataType` without free type variables that the exported data names, with
  its runtime metadata. A `DataType` created at run time and missing here is a gap
  wherever its metadata is read. -/
  dataTypes : List (JType × DataTypeInfo)
  wk : WellKnown
  /-- First `TypeVar` id the runtime may allocate. -/
  nextTVar : Nat
  /-- The mutable objects reachable from exported global values, as the session held
  them before the recorded calls ran. Every call starts with this heap. -/
  heap : List HeapDef := []
  /-- src/module.c:jl_new_globalref. Global ids and heap addresses of the binding
  objects already reachable through literals. -/
  literalBindings : List (Nat × Nat) := []
  /-- src/runtime_intrinsics.c:jl_cglobal. Symbol ids and heap addresses of exported
  C globals, stored as byte memories. -/
  cGlobals : List (Nat × Nat) := []
  /-- The method `Compiler.return_type(f, t::DataType)`, if exported. -/
  returnTypeMethod : Option Nat := none
  /-- The methods of Base that return a `String` for all plain arguments (`isPlain`): those of `string` and `print_to_string`,
  and `repr(x)` (base/strings/io.jl, base/intfuncs.jl). `repr(mime, x)` is not one of them, because it can throw.
  `Config.text` can answer for these methods. -/
  textMethods : List Nat := []
  /-- Julia's inference result for each signature `Tuple{Core.Typeof(f), T...}` that a
  `Compiler.return_type(f, Tuple{T...})` call of a translated body asks about, as compiled
  code folds those calls at compile time. -/
  returnTypes : List (JType × JType) := []
  deriving Inhabited

/-- What real Julia did on one call, recorded by the translator. -/
inductive JuliaResult where
  | returned (v : Val)
  /-- The call threw; only the exception's type is recorded. -/
  | threwType (t : JType)
  deriving Inhabited

/-- A call the translator ran in Julia, to be replayed by the runtime. -/
structure CallCase where
  /-- The Julia expression, e.g. `"hash(CanaryFrac(-9223372036854775808, ...))"`. -/
  label : String
  f : Val
  args : List Val
  julia : JuliaResult
  deriving Inhabited

end J2L
