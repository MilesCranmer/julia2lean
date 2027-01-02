import Julia2Lean.Import.FloatOps

/-!
# Lean types for Julia's types

A Lean type `α` stands for a Julia type of the world `w` if there is an instance of `JuliaType w α`. It says
which Julia values stand for `x : α`. Numbers, `nothing`, strings, symbols, tuples and unions are here.
For the structs of a program, `import_julia` writes a Lean structure and its instance (`translator/types.jl`).
-/

/-- `v[i]` in Julia: the element at the position `i`, counted from 1. -/
def Array.getAt {α : Type} [Inhabited α] (v : Array α) (i : Int64) : α := v.getD (i.toInt.toNat - 1) default

/-- The byte at Julia's one-based code unit index, after the bounds check. -/
def String.byteAt (s : String) (i : Int64) : UInt8 := s.toUTF8.data.getAt i

/-- The `k` bytes from Lean's position `i` on as one number, with the first byte lowest. Bytes behind the last one count as 0. -/
def Array.littleEndian (bytes : Array UInt8) (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (bytes.getD i 0).toNat + 256 * bytes.littleEndian (i + 1) k

/-- The 2 bytes from Julia's position `i` on as one number, with `bytes[i]` lowest. -/
def Array.word16 (bytes : Array UInt8) (i : Int64) : UInt16 := .ofNat (bytes.littleEndian (i.toInt.toNat - 1) 2)
/-- The 4 bytes from Julia's position `i` on as one number, with `bytes[i]` lowest. -/
def Array.word32 (bytes : Array UInt8) (i : Int64) : UInt32 := .ofNat (bytes.littleEndian (i.toInt.toNat - 1) 4)
/-- The 8 bytes from Julia's position `i` on as one number, with `bytes[i]` lowest. -/
def Array.word64 (bytes : Array UInt8) (i : Int64) : UInt64 := .ofNat (bytes.littleEndian (i.toInt.toNat - 1) 8)

def String.word16 (s : String) (i : Int64) : UInt16 := s.toUTF8.data.word16 i
def String.word32 (s : String) (i : Int64) : UInt32 := s.toUTF8.data.word32 i
def String.word64 (s : String) (i : Int64) : UInt64 := s.toUTF8.data.word64 i

/-- `v` after `v[i] = x` in Julia. -/
def Array.setAt {α : Type} (v : Array α) (i : Int64) (x : α) : Array α := v.setIfInBounds (i.toInt.toNat - 1) x

/-- Julia stores consecutive columns, each containing `rows` elements. -/
structure JuliaMatrix (α : Type) where
  rows : Nat
  cols : Nat
  data : Array α
  size_eq : data.size = rows * cols
  deriving DecidableEq, Repr

instance {α : Type} : Inhabited (JuliaMatrix α) := ⟨⟨0, 0, #[], rfl⟩⟩

/-- `m[i, j]` after Julia's two bounds checks. -/
def JuliaMatrix.getAt {α : Type} [Inhabited α] (m : JuliaMatrix α) (i j : Int64) : α :=
  m.data.getAt (i + (j - 1) * m.rows.toInt64)

/-- A write to the one-based position `k` leaves the dimensions unchanged. -/
def JuliaMatrix.setLinear {α : Type} (m : JuliaMatrix α) (k : Int64) (x : α) : JuliaMatrix α :=
  { m with data := m.data.setAt k x, size_eq := by simp [Array.setAt, m.size_eq] }

def JuliaMatrix.map {α β : Type} (f : α → β) (m : JuliaMatrix α) : JuliaMatrix β :=
  ⟨m.rows, m.cols, m.data.map f, Array.size_map.trans m.size_eq⟩

/-- A Julia `Memory{T}` has exactly these slots. For boxed elements, `none` means the slot was never set. -/
structure JuliaMemory (α : Type) where
  data : Array α
  deriving DecidableEq, Repr, Inhabited

namespace J2L

/-- Lean types that stand for Julia's primitive types. -/
class JuliaPrim (α : Type) where
  /-- The Julia type. -/
  type : World → JType
  /-- The interpreter's value for a number or a Boolean. -/
  val : World → α → Val
  /-- What a returned value represents. Lean's floats identify all NaN encodings. -/
  represents : World → α → Val → Prop := fun w x v => v = val w x
  /-- A represented result determines its bits independently of pointer placement. -/
  concrete : ∀ (w : World) (x : α) (v : Val), represents w x v → containsAddress v = false := by
    intro w x v h; cases h; rfl

instance : JuliaPrim Int8 where
  type w := .dt w.wk.int8 []
  val w x := .bits (.dt w.wk.int8 []) 8 x.toBitVec
instance : JuliaPrim Int16 where
  type w := .dt w.wk.int16 []
  val w x := .bits (.dt w.wk.int16 []) 16 x.toBitVec
instance : JuliaPrim Int32 where
  type w := .dt w.wk.int32 []
  val w x := .bits (.dt w.wk.int32 []) 32 x.toBitVec
instance : JuliaPrim Int64 where
  type w := .dt w.wk.int64 []
  val w x := .bits (.dt w.wk.int64 []) 64 x.toBitVec
instance : JuliaPrim UInt8 where
  type w := .dt w.wk.uint8 []
  val w x := .bits (.dt w.wk.uint8 []) 8 x.toBitVec
instance : JuliaPrim UInt16 where
  type w := .dt w.wk.uint16 []
  val w x := .bits (.dt w.wk.uint16 []) 16 x.toBitVec
instance : JuliaPrim UInt32 where
  type w := .dt w.wk.uint32 []
  val w x := .bits (.dt w.wk.uint32 []) 32 x.toBitVec
instance : JuliaPrim UInt64 where
  type w := .dt w.wk.uint64 []
  val w x := .bits (.dt w.wk.uint64 []) 64 x.toBitVec
instance : JuliaPrim Bool where
  type w := .dt w.wk.bool []
  val := boolVal

def represents64 (w : World) (x : Float) : Val → Prop
  | .bits t 64 b => t = .dt w.wk.float64 [] ∧ Import.read64 b = x
  | _ => False
def represents32 (w : World) (x : Float32) : Val → Prop
  | .bits t 32 b => t = .dt w.wk.float32 [] ∧ Import.read32 b = x
  | _ => False

instance : JuliaPrim Float where
  type w := .dt w.wk.float64 []
  val w x := .bits (.dt w.wk.float64 []) 64 x.toBits.toBitVec
  represents := represents64
  concrete := by
    intro w x v h; unfold represents64 at h; split at h <;> first | rfl | contradiction
instance : JuliaPrim Float32 where
  type w := .dt w.wk.float32 []
  val w x := .bits (.dt w.wk.float32 []) 32 x.toBits.toBitVec
  represents := represents32
  concrete := by
    intro w x v h; unfold represents32 at h; split at h <;> first | rfl | contradiction

/-- What a call can get for an argument: `p before v after` says that the value `v` is possible, where the memory `after`
is `before` and, right behind it, the objects of the argument. -/
abbrev Placing := Heap → Val → Heap → Prop

/-- Lean types that stand for types of the Julia session `w`. -/
class JuliaType (w : World) (α : Type) where
  type : JType
  /-- The Julia value `v` is `x`, given the objects in memory. -/
  represents : Heap → α → Val → Prop
  /-- What a call can get for the argument `x`. Numbers and other values without objects leave the memory as it is. -/
  placed : α → Placing := fun x before v after => after = before ∧ represents before x v

instance {w : World} {α : Type} [JuliaPrim α] : JuliaType w α where
  type := JuliaPrim.type α w
  represents _ := JuliaPrim.represents w

instance {w : World} : JuliaType w Unit where
  type := .dt w.wk.nothing []
  represents _ _ v := v = nothingVal w

/-- `src/array.c:jl_alloc_string` needs the bytes and a trailing NUL.
An input is no larger than the largest allocation. -/
instance {w : World} : JuliaType w String where
  type := .dt w.wk.string []
  represents _ s v := v = stringVal s
  placed s before v after := after = before ∧ v = stringVal s ∧ s.utf8ByteSize < 2 ^ 41

theorem placed_string_small {w : World} {s : String} {before after : Heap} {v : Val}
    (h : JuliaType.placed w s before v after) : s.utf8ByteSize < 2 ^ 63 - 1 := Nat.lt_trans h.2.2 (by decide)

end J2L

/-- A Julia `Symbol`, such as `:odd`. -/
structure JuliaSymbol where
  name : String
  deriving DecidableEq, Repr, Inhabited

namespace J2L

/-- No key of `m` other than `k` has a value that satisfies `p`. -/
def IdMap.noneBut {α : Type} (p : α → Bool) : IdMap α → Option Nat → Bool
  | .empty, _ => true
  | .node here zero one, k =>
    ((match k with | some k => Nat.beq k 0 | none => false) || !(here.any p)) &&
      (zero.noneBut p (k.bind fun k => if Nat.beq k 0 then none else if Nat.beq (k % 2) 0 then some (k / 2) else none) &&
        one.noneBut p (k.bind fun k => if Nat.beq (k % 2) 0 then none else some (k / 2)))

theorem IdMap.eq_of_noneBut {α : Type} {p : α → Bool} {m : IdMap α} :
    ∀ {k : Option Nat} {i : Nat} {v : α}, m.noneBut p k = true → m.get? i = some v → p v = true → k = some i := by
  have beq (a b : Nat) : Nat.beq a b = decide (a = b) := by
    by_cases h : a = b
    · simp [h]
    · simp only [h, decide_false]; exact Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e)
  induction m with
  | empty => intro k i v _ h; cases h
  | node here zero one hz ho =>
    intro k i v h hi hp
    simp only [IdMap.noneBut, Bool.and_eq_true] at h
    obtain ⟨h₀, h₁, h₂⟩ := h
    simp only [IdMap.get?, beq] at hi
    by_cases i0 : i = 0
    · subst i0
      simp only [decide_true] at hi
      subst hi
      cases k with
      | none => simp [hp] at h₀
      | some k => simp [hp, beq] at h₀; rw [h₀]
    · by_cases even : i.mod 2 = 0
      · simp only [i0, even, decide_true, decide_false] at hi
        have := hz h₁ hi hp
        cases k with
        | none => cases this
        | some k =>
          simp only [beq, Option.bind_some, decide_eq_true_eq] at this
          split at this
          · cases this
          · split at this
            · have := Option.some.inj this
              have : i % 2 = 0 := even
              have : i.div 2 = i / 2 := rfl
              congr 1; omega
            · cases this
      · simp only [i0, even, decide_false] at hi
        have := ho h₂ hi hp
        cases k with
        | none => cases this
        | some k =>
          simp only [beq, Option.bind_some, decide_eq_true_eq] at this
          split at this
          · cases this
          · have := Option.some.inj this
            have : ¬ i % 2 = 0 := even
            have : i.div 2 = i / 2 := rfl
            congr 1; omega
/-- `id` is the number of the symbol `name`: the one in the table of `w`, or, for a name that is not there, a number that
is not there either. -/
def IsSymbol (w : World) (id : Nat) (name : String) : Prop :=
  w.symbols[id]? = some name ∨ w.symbols[id]? = none ∧ w.symbols.noneBut (· == name) none = true

instance {w : World} : JuliaType w JuliaSymbol where
  type := .dt w.wk.symbol []
  represents _ s v := ∃ id, v = .sym id ∧ IsSymbol w id s.name

theorem knownSymbol {w : World} {id : Nat} {name : String} (h : w.symbols[id]? = some name) :
    ∃ i, Val.sym id = .sym i ∧ IsSymbol w i name := ⟨id, rfl, .inl h⟩

/-! ### Strings and symbols that a run knows nothing about -/

/-- A string as an argument: its bytes in the machine and the Lean string. -/
structure SomeString where
  bytes : List UInt8
  text : String
  same : bytes = text.toUTF8.data.toList

/-- A symbol as an argument: its number in `w` and its name. -/
structure SomeSymbol (w : World) where
  id : Nat
  name : String
  known : IsSymbol w id name

theorem allStrings (w : World) (P : String → Val → Prop) (h : ∀ s : SomeString, P s.text (.str s.bytes)) :
    ∀ x v, v = stringVal x → P x v := by
  rintro x v rfl; exact h ⟨_, x, rfl⟩

theorem allSymbols (w : World) (P : JuliaSymbol → Val → Prop) (h : ∀ s : SomeSymbol w, P ⟨s.name⟩ (.sym s.id)) :
    ∀ x v, (∃ id, v = .sym id ∧ IsSymbol w id x.name) → P x v := by
  rintro ⟨n⟩ v ⟨id, rfl, known⟩; exact h ⟨id, n, known⟩

theorem SomeString.val (s : SomeString) : Val.str s.bytes = stringVal s.text := congrArg Val.str s.same

theorem SomeSymbol.val {w : World} (s : SomeSymbol w) : ∃ id, Val.sym s.id = .sym id ∧ IsSymbol w id s.name :=
  ⟨s.id, rfl, s.known⟩

theorem text_eq {s t : String} : s.toUTF8.data.toList = t.toUTF8.data.toList ↔ s = t :=
  ⟨fun h => String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h)), fun h => h ▸ rfl⟩

theorem SomeString.eq_iff (s : SomeString) {bytes : List UInt8} {t : String} (h : bytes = t.toUTF8.data.toList) :
    s.bytes = bytes ↔ s.text = t := by rw [s.same, h]; exact text_eq

theorem SomeString.size (s : SomeString) : s.bytes.length = s.text.utf8ByteSize := by
  rw [s.same]; simp [← String.size_toByteArray]

theorem allPlacedString {w : World} {before : Heap} {P : String → Val → Heap → Prop}
    (h : ∀ s : SomeString, s.bytes.length < 2 ^ 41 → P s.text (.str s.bytes) before) :
    ∀ s v after, JuliaType.placed w s before v after → P s v after := by
  rintro s v after ⟨rfl, rfl, small⟩
  let input : SomeString := ⟨_, s, rfl⟩
  exact h input (input.size ▸ small)

theorem SomeString.data (s : SomeString) :
    (s.bytes.toArray.map UInt8.toBitVec).map UInt8.ofBitVec = s.text.toUTF8.data := by
  rw [s.same, Array.toArray_toList, Array.map_map]
  exact Array.map_id _

theorem SomeString.listData (s : SomeString) :
    (s.bytes.map UInt8.toBitVec).toArray.map UInt8.ofBitVec = s.text.toUTF8.data := by
  rw [← List.map_toArray]
  exact s.data

theorem SomeString.eq_iff_text (s t : SomeString) : s.bytes = t.bytes ↔ s.text = t.text := by
  rw [s.same, t.same]; exact text_eq

theorem SomeSymbol.eq_iff {w : World} (s : SomeSymbol w) {id : Nat} {name : String} (known : w.symbols[id]? = some name)
    (only : w.symbols.noneBut (· == name) (some id) = true) : s.id = id ↔ (⟨s.name⟩ : JuliaSymbol) = ⟨name⟩ := by
  constructor
  · rintro rfl
    rcases s.known with h | ⟨h, _⟩ <;> rw [h] at known <;> cases known
    rfl
  · intro h; injection h with h
    rcases s.known with found | ⟨_, absent⟩
    · exact (Option.some.inj (IdMap.eq_of_noneBut only found (by simp [h]))).symm
    · cases IdMap.eq_of_noneBut absent known (by simp [h])

/-- `T` for the type `Type{T}`, whose only value is `T` itself. -/
def typeArgument : JType → JType
  | .dt _ [.ty t] => t
  | _ => .bottom

/-! ## Structs and tuples -/

/-- The values `vs` satisfy the claims `rs`, one by one. -/
def Fields : List (Val → Prop) → List Val → Prop
  | [], [] => True
  | r :: rs, v :: vs => r v ∧ Fields rs vs
  | _, _ => False

/-- `v` is an immutable struct of the type `t`, and its fields satisfy `rs`. -/
def StructOf (t : JType) (rs : List (Val → Prop)) (v : Val) : Prop :=
  ∃ vs, v = .struct_ t vs ∧ Fields rs vs

/-- `v` refers to a mutable struct of the type `t`, and its fields satisfy `rs`. -/
def ObjectOf (heap : Heap) (t : JType) (rs : List (Val → Prop)) (v : Val) : Prop :=
  ∃ a vs, v = .obj a ∧ heap[a]? = some { ty := t, fields := (vs.map some).toArray } ∧ Fields rs vs

/-- `Q` holds for all values that satisfy `rs`, one by one. -/
def AllFields : List (Val → Prop) → (List Val → Prop) → Prop
  | [], Q => Q []
  | r :: rs, Q => ∀ v, r v → AllFields rs fun vs => Q (v :: vs)

theorem allFields {rs : List (Val → Prop)} {Q : List Val → Prop} (h : AllFields rs Q) : ∀ vs, Fields rs vs → Q vs := by
  induction rs generalizing Q with
  | nil => intro vs hv; cases vs with
    | nil => exact h
    | cons => cases hv
  | cons r rs ih => intro vs hv; cases vs with
    | nil => cases hv
    | cons v vs => exact ih (h v hv.1) vs hv.2

/-- A claim about every struct that stands for `x` follows from one about its fields. -/
theorem allStruct {t : JType} {rs : List (Val → Prop)} {P : Val → Prop} (h : AllFields rs fun vs => P (.struct_ t vs)) :
    ∀ v, StructOf t rs v → P v := by
  rintro v ⟨vs, rfl, hv⟩; exact allFields h vs hv

theorem structOf {t : JType} {rs : List (Val → Prop)} {vs : List Val} (h : Fields rs vs) : StructOf t rs (.struct_ t vs) :=
  ⟨vs, rfl, h⟩

theorem objectOf {heap : Heap} {a : Nat} {t : JType} {rs : List (Val → Prop)} {vs : List Val}
    (h : heap[a]? = some { ty := t, fields := (vs.map some).toArray }) (hs : Fields rs vs) : ObjectOf heap t rs (.obj a) :=
  ⟨a, vs, rfl, h, hs⟩

theorem allEq {a : Val} {P : Val → Prop} (h : P a) : ∀ v, v = a → P v := by rintro v rfl; exact h

/-! ### Arguments with objects -/

/-- The fields `vs`, one after the other: the objects of each are right behind those of the fields before it. -/
def PlacedFields : List Placing → Heap → List Val → Heap → Prop
  | [], before, [], after => after = before
  | p :: ps, before, v :: vs, after => ∃ between, p before v between ∧ PlacedFields ps between vs after
  | _, _, _, _ => False

/-- An immutable struct of the type `t` is a value. Only its fields can have objects. -/
def PlacedStruct (t : JType) (ps : List Placing) : Placing := fun before v after =>
  ∃ vs, v = .struct_ t vs ∧ PlacedFields ps before vs after

/-- A mutable struct of the type `t` is a new object right behind the objects of its fields. -/
def PlacedObject (t : JType) (ps : List Placing) : Placing := fun before v after =>
  ∃ vs fields, PlacedFields ps before vs fields ∧
    v = .obj fields.size ∧ after = fields.push { ty := t, fields := (vs.map some).toArray }

/-- `Q` holds for all values and memories that `ps` allow, one by one. -/
def AllPlaced : List Placing → Heap → (List Val → Heap → Prop) → Prop
  | [], before, Q => Q [] before
  | p :: ps, before, Q => ∀ v between, p before v between → AllPlaced ps between fun vs after => Q (v :: vs) after

theorem allPlaced {ps : List Placing} {before : Heap} {Q : List Val → Heap → Prop} (h : AllPlaced ps before Q) :
    ∀ vs after, PlacedFields ps before vs after → Q vs after := by
  induction ps generalizing before Q with
  | nil => intro vs after hv; cases vs with
    | nil => cases hv; exact h
    | cons => cases hv
  | cons p ps ih => intro vs after hv; cases vs with
    | nil => cases hv
    | cons v vs => obtain ⟨between, hp, hv⟩ := hv; exact ih (h v between hp) vs after hv

theorem allPlacedStruct {t : JType} {ps : List Placing} {before : Heap} {P : Val → Heap → Prop}
    (h : AllPlaced ps before fun vs after => P (.struct_ t vs) after) : ∀ v after, PlacedStruct t ps before v after → P v after := by
  rintro v after ⟨vs, rfl, hv⟩; exact allPlaced h vs after hv

theorem allPlacedObject {t : JType} {ps : List Placing} {before : Heap} {P : Val → Heap → Prop}
    (h : AllPlaced ps before fun vs fields => P (.obj fields.size) (fields.push { ty := t, fields := (vs.map some).toArray })) :
    ∀ v after, PlacedObject t ps before v after → P v after := by
  rintro v after ⟨vs, fields, hv, rfl, rfl⟩; exact allPlaced h vs fields hv

theorem allPlacedValue {before : Heap} {r : Val → Prop} {P : Val → Heap → Prop} (h : ∀ v, r v → P v before) :
    ∀ v after, after = before ∧ r v → P v after := by
  rintro v after ⟨rfl, hv⟩; exact h v hv

/-- The elements of a Julia tuple. `α × β × γ` stands for a tuple of three. -/
class JuliaElements (w : World) (α : Type) where
  types : List TParam
  represent : Heap → α → List (Val → Prop)
  place : α → List Placing

instance (priority := low) {w : World} {α : Type} [JuliaType w α] : JuliaElements w α where
  types := [.ty (JuliaType.type w α)]
  represent heap x := [JuliaType.represents w heap x]
  place x := [JuliaType.placed w x]

instance {w : World} {α β : Type} [JuliaType w α] [JuliaElements w β] : JuliaElements w (α × β) where
  types := .ty (JuliaType.type w α) :: JuliaElements.types w β
  represent heap x := JuliaType.represents w heap x.1 :: JuliaElements.represent w heap x.2
  place x := JuliaType.placed w x.1 :: JuliaElements.place w x.2

/-- A tuple has the type of its elements and contains them in order. -/
instance {w : World} {α β : Type} [JuliaType w α] [JuliaElements w β] : JuliaType w (α × β) where
  type := .dt w.wk.tuple (JuliaElements.types w (α × β))
  represents heap x := StructOf (.dt w.wk.tuple (JuliaElements.types w (α × β))) (JuliaElements.represent w heap x)
  placed x := PlacedStruct (.dt w.wk.tuple (JuliaElements.types w (α × β))) (JuliaElements.place w x)

/-! ## Unions -/

end J2L

/-- `Union{Nothing,T}` in Julia. `Option` stands for a call that may never return. -/
inductive Maybe (α : Type) where
  | nothing
  | some (value : α)
  deriving DecidableEq, Repr, Inhabited

namespace J2L

instance {w : World} {α : Type} [JuliaType w α] : JuliaType w (Maybe α) where
  type := .union [.dt w.wk.nothing [], JuliaType.type w α]
  represents heap x v := match x with
    | .nothing => v = nothingVal w
    | .some x => JuliaType.represents w heap x v
  placed x before v after := match x with
    | .nothing => after = before ∧ v = nothingVal w
    | .some x => JuliaType.placed w x before v after

@[reducible] def _root_.Maybe.cases {α R : Type} (x : Maybe α) (nothing : R) (some : α → R) : R :=
  match x with
  | .nothing => nothing
  | .some value => some value
@[reducible] def _root_.Sum.cases {α β R : Type} (x : α ⊕ β) (inl : α → R) (inr : β → R) : R :=
  match x with
  | .inl x => inl x
  | .inr x => inr x

instance {w : World} {α β : Type} [JuliaType w α] [JuliaType w β] : JuliaType w (α ⊕ β) where
  type := .union [JuliaType.type w α, JuliaType.type w β]
  represents heap x v := match x with
    | .inl x => JuliaType.represents w heap x v
    | .inr x => JuliaType.represents w heap x v
  placed x before v after := match x with
    | .inl x => JuliaType.placed w x before v after
    | .inr x => JuliaType.placed w x before v after

/-- Lean has none for `⊕`, and a structure needs one for each of its fields. -/
instance {α β : Type} [Inhabited α] : Inhabited (α ⊕ β) := ⟨.inl default⟩

/-- A mutable struct: an element of this type is a reference to an object. `import_julia` writes the instance. -/
class JuliaObject (α : Type) : Prop

/-! ## `@enum` types -/

/-- An `@enum` type: Julia stores `number x` in `width` bits. -/
class JuliaEnum (α : Type) where
  width : Nat
  number : α → Int

def EnumOf {α : Type} [JuliaEnum α] (t : JType) (x : α) (v : Val) : Prop :=
  v = .bits t (JuliaEnum.width α) (BitVec.ofInt _ (JuliaEnum.number x))

/-! ## Values as text -/

/-- A result as `translator/import.jl` writes it. -/
class JuliaText (α : Type) where
  text : α → String

instance : JuliaText Int8 := ⟨toString⟩
instance : JuliaText Int16 := ⟨toString⟩
instance : JuliaText Int32 := ⟨toString⟩
instance : JuliaText Int64 := ⟨toString⟩
instance : JuliaText UInt8 := ⟨toString⟩
instance : JuliaText UInt16 := ⟨toString⟩
instance : JuliaText UInt32 := ⟨toString⟩
instance : JuliaText UInt64 := ⟨toString⟩
instance : JuliaText Bool := ⟨toString⟩
instance : JuliaText Float where
  text x := if x.isNaN then "NaN" else s!"reinterpret(Float64, UInt64({x.toBits}))"
instance : JuliaText Float32 where
  text x := if x.isNaN then "NaN32" else s!"reinterpret(Float32, UInt32({x.toBits}))"
instance : JuliaText Unit := ⟨fun _ => "nothing"⟩

/-- A Julia string literal. Other bytes than printable ASCII are escaped. -/
def quoteJuliaBytes (s : ByteArray) : String :=
  let digit (n : UInt8) := (Nat.digitChar n.toNat).toString
  let byte (b : UInt8) : String :=
    if 32 ≤ b && b < 127 && b ∉ "\"\\$".toUTF8.toList then (Char.ofNat b.toNat).toString
    else "\\x" ++ digit (b / 16) ++ digit (b % 16)
  "\"" ++ String.join (s.toList.map byte) ++ "\""

def quoteJulia (s : String) : String := quoteJuliaBytes s.toUTF8

instance : JuliaText String := ⟨quoteJulia⟩
instance : JuliaText JuliaSymbol := ⟨fun s => s!"Symbol({quoteJulia s.name})"⟩

/-- A tuple with these elements. -/
def tupleText : List String → String
  | [x] => s!"({x},)"
  | xs => s!"({", ".intercalate xs})"

/-- The texts of the elements of a tuple. `α × β × γ` is a flat tuple in Julia. -/
class JuliaTexts (α : Type) where
  texts : α → List String

instance (priority := low) {α : Type} [JuliaText α] : JuliaTexts α := ⟨fun x => [JuliaText.text x]⟩
instance {α β : Type} [JuliaText α] [JuliaTexts β] : JuliaTexts (α × β) := ⟨fun x => JuliaText.text x.1 :: JuliaTexts.texts x.2⟩
instance {α β : Type} [JuliaText α] [JuliaTexts β] : JuliaText (α × β) := ⟨fun x => tupleText (JuliaTexts.texts x)⟩
instance {α : Type} [JuliaText α] : JuliaText (Maybe α) where
  text
    | .nothing => "nothing"
    | .some x => JuliaText.text x
instance {α β : Type} [JuliaText α] [JuliaText β] : JuliaText (α ⊕ β) where
  text
    | .inl x => JuliaText.text x
    | .inr x => JuliaText.text x

/-- A struct as the call of its type that has these fields. -/
def structText (type : String) (fields : List String) : String := s!"{type}({", ".intercalate fields})"

end J2L
