import Julia2Lean.Import.PlaceIdentical
import Julia2Lean.Import.PlaceString

/-!
# Foreign calls under relocation

The local foreign calls leave the binding table alone. The heap may change
between two copies, so each copy must preserve the lower bound on its size.
-/

namespace J2L
namespace Foreign

variable {w : World} {heap : Heap} {cfg : Config}

private def Stable (w : World) (heap : Heap) (r : Result (Val × Heap))
    (s : Placement → Result (Val × Heap)) : Prop :=
  (∀ p : Placement, p.Good w → p.n ≤ heap.size → w.Closed →
    s p = r.move p.addr (fun (v, h) => (v.move p.addr, p.heap h))) ∧
  (∀ {v h}, r = .ok (v, h) → heap.size ≤ h.size)

private theorem stable_gap (msg : String) :
    Stable w heap (.gap msg) (fun _ => .gap msg) :=
  ⟨fun _ _ _ _ => rfl, by intros; contradiction⟩

private theorem stable_pure (v : Val) :
    Stable w heap (pure (v, heap)) (fun p => pure (v.move p.addr, p.heap heap)) := by
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  intro _ _ he
  cases he
  exact Nat.le_refl _

private theorem stable_step {α : Type} (after : α → Heap) (f : Placement → α → α)
    {r : Result α} {s : Placement → Result α}
    {k : α → Result (Val × Heap)} {l : Placement → α → Result (Val × Heap)}
    (hm : ∀ p : Placement, p.Good w → p.n ≤ heap.size → w.Closed → s p = r.move p.addr (f p))
    (hg : ∀ {x}, r = .ok x → heap.size ≤ (after x).size)
    (hk : ∀ x, Stable w (after x) (k x) (fun p => l p (f p x))) :
    Stable w heap (r >>= k) (fun p => s p >>= l p) := by
  constructor
  · intro p hp hn hw
    dsimp only
    rw [hm p hp hn hw]
    cases hr : r with
    | ok x => exact (hk x).1 p hp (Nat.le_trans hn (hg hr)) hw
    | _ => rfl
  · intro v h he
    cases hr : r with
    | ok x =>
      rw [hr] at he
      exact Nat.le_trans (hg hr) ((hk x).2 he)
    | _ => rw [hr] at he; contradiction

private theorem stable_bind {α : Type} (f : Placement → α → α)
    {r : Result α} {s : Placement → Result α}
    {k : α → Result (Val × Heap)} {l : Placement → α → Result (Val × Heap)}
    (hm : ∀ p : Placement, p.Good w → p.n ≤ heap.size → w.Closed → s p = r.move p.addr (f p))
    (hk : ∀ x, Stable w heap (k x) (fun p => l p (f p x))) :
    Stable w heap (r >>= k) (fun p => s p >>= l p) :=
  stable_step (fun _ => heap) f hm (fun _ => Nat.le_refl _) hk

private theorem move_storedInline (f : Nat → Nat) (w : World) (t : JType) :
    (storedInline w t).move f id = storedInline w t := by
  cases t with
  | union ms =>
    rw [storedInline, Result.move_bind]
    congr 1
    · induction ms with
      | nil => rfl
      | cons m ms ih =>
        rw [List.allM_cons]
        simp only [Result.move_bind, Result.move_typeInfo, Result.move_layoutWord,
          Result.move_pure, id_eq, apply_ite (Result.move f id), ih]
  | dt => simp only [storedInline, Result.move_bind, Result.move_typeInfo, Result.move_pure, id_eq]
  | _ => rfl

private theorem stable_typeArgError (v : Val) :
    Stable w heap (typeArgError w "UnionAll" v) (fun p => typeArgError w "UnionAll" (v.move p.addr)) := by
  refine ⟨fun p _ _ _ => typeArgError_move p.addr _ w "UnionAll" v "", ?_⟩
  intro _ _ he
  unfold typeArgError typeError at he
  cases hs : symbolId w "UnionAll" <;> rw [hs] at he <;> try contradiction
  simp only [bind, Result.bind, raise] at he
  split at he <;> contradiction

private def LocalCall (w : World) (heap : Heap) (cfg : Config) (name : String)
    (ret : JType) (args : List Val) : Prop :=
  Stable w heap (heapCFunction w heap cfg name ret args) fun p =>
    heapCFunction w (p.heap heap) cfg name ret (args.map (Val.move p.addr))

set_option maxHeartbeats 1600000 in
private theorem local_call {name : String} (hs : (LocalOp.foreign name).unsupported = false)
    (w : World) (heap : Heap) (b : List (Nat × Nat)) (cfg : Config) (ret : JType) (args : List Val) :
    cFunctionWithIdSet w heap b cfg name ret args =
      if containAddresses args then .gap addressChoiceGap else
        (do let (v, h) ← heapCFunction w heap cfg name ret args; pure (v, h, b)) := by
  dsimp only [LocalOp.unsupported] at hs
  split at hs <;> first | contradiction | rfl

private theorem stored_inline (ret : JType) (t : JType) :
    LocalCall w heap cfg "jl_stored_inline" ret [.type_ t] := by
  change Stable _ _ (_ >>= _) (fun p => _ >>= _)
  apply stable_bind (fun _ => id)
  · intro p _ _ _
    exact (move_storedInline p.addr w t).symm
  · intro n
    exact stable_pure (int32Val w n)

private theorem types_equal (ret : JType) (a b : JType) :
    LocalCall w heap cfg "jl_types_equal" ret [.type_ a, .type_ b] := by
  change Stable _ _ (if typeEgal [] a b then _ else _) (fun p => if typeEgal [] a b then _ else _)
  split
  · apply stable_pure
  split
  case' h_1 =>
    apply stable_bind (fun _ => id)
    · intro p _ _ _
      exact (Result.move_isConcrete p.addr w b).symm
    intro c
  all_goals
    apply stable_bind (fun _ => id)
    · intros; rfl
    intro swap
    cases swap <;> simp only [id_eq, Bool.false_eq_true, ite_false, ite_true]
  all_goals
    apply stable_bind (fun _ => id)
    · intro p _ _ _
      exact (Result.move_isSubtype p.addr w _ _).symm
    intro sub
    dsimp only [id_eq]
    split
    · apply stable_pure
    apply stable_bind (fun _ => id)
    · intro p _ _ _
      exact (Result.move_isSubtype p.addr w _ _).symm
    intro _
    apply stable_pure

private theorem stable_choice (c : Bool) (a b : Val) :
    Stable w heap (pure (if c then a else b, heap))
      (fun p => pure (if c then a.move p.addr else b.move p.addr, p.heap heap)) := by
  cases c <;> apply stable_pure

private theorem unionall (ret : JType) (v : TVar) (body : Val) :
    LocalCall w heap cfg "jl_type_unionall" ret [.tvar v, body] := by
  cases body with
  | tvar => apply stable_choice
  | type_ t =>
    cases t with
    | vararg => apply stable_gap
    | _ => apply stable_choice
  | _ => apply stable_typeArgError

private theorem is_const (ret : JType) (m n : Nat) :
    LocalCall w heap cfg "jl_is_const" ret [.module_ m, .sym n] := by
  constructor
  · intro p _ _ _
    conv => lhs; whnf
    conv => rhs; arg 3; whnf
    split <;> rfl
  · intro v h he
    conv at he => lhs; whnf
    split at he <;> first | contradiction | cases he; exact Nat.le_refl _

private theorem pure_bind {α β : Type} (x : α) (k : α → Result β) :
    (pure x >>= k) = k x := rfl

private theorem stable_moveBytes (hc : cfg.Plain) (dst src : Pointer) (n : Nat)
    {k : Heap → Result (Val × Heap)} {l : Placement → Heap → Result (Val × Heap)}
    (hk : ∀ h, Stable w h (k h) (fun p => l p (p.heap h))) :
    Stable w heap (moveBytes w heap cfg dst src n >>= k)
      (fun p => moveBytes w (p.heap heap) cfg (dst.move p.addr) (src.move p.addr) n >>= l p) := by
  apply stable_step id Placement.heap _ _ hk
  · intro p hp hn hw
    exact hp.moveBytes hn hc hw dst src n
  · exact fun he => moveBytes_size he

private theorem memmove (hc : cfg.Plain) (ret : JType) (x y z : Val) :
    LocalCall w heap cfg "memmove" ret [x,y,z] := by
  change Stable _ _ (_ >>= _) (fun p => _ >>= _)
  apply stable_bind (fun p => Pointer.move p.addr)
  · intro p _ _ _; exact pointerArg_move p.addr w hc x
  intro dst
  apply stable_bind (fun p => Val.move p.addr)
  · intro p _ _ _; exact pointerResult_move p.addr w hc ret dst
  intro v
  apply stable_bind (fun p => Pointer.move p.addr)
  · intro p _ _ _; exact pointerArg_move p.addr w hc y
  intro src
  apply stable_bind (fun _ => id)
  · intro p _ _ _; exact nativeArg_move p.addr w z
  intro n
  apply stable_moveBytes hc dst src n
  intro h
  exact stable_pure v

private theorem stable_memories (d s : Nat) (msg : String)
    {k : HeapObject → MemoryData → HeapObject → MemoryData → Result (Val × Heap)}
    {l : Placement → HeapObject → MemoryData → HeapObject → MemoryData → Result (Val × Heap)}
    (hk : ∀ a m b n, Stable w heap (k a m b n)
      (fun p => l p (a.move p.addr) (m.move p.addr) (b.move p.addr) (n.move p.addr))) :
    Stable w heap
      (match memoryObject heap d, memoryObject heap s with
       | some (a,m), some (b,n) => k a m b n
       | _, _ => .gap msg)
      (fun p => match memoryObject (p.heap heap) (p.addr d), memoryObject (p.heap heap) (p.addr s) with
       | some (a,m), some (b,n) => l p a m b n
       | _, _ => .gap msg) := by
  constructor
  · intro p hp hn hw
    simp only [hp.memoryObject hn]
    cases memoryObject heap d with
    | none => rfl
    | some dm =>
      cases memoryObject heap s with
      | none => rfl
      | some sm => exact (hk dm.1 dm.2 sm.1 sm.2).1 p hp hn hw
  · split
    · exact (hk _ _ _ _).2
    · intros; contradiction

private theorem stable_argumentError (msg : String) :
    Stable w heap (raise w w.wk.argumentError [stringVal msg])
      (fun _ => raise w w.wk.argumentError [stringVal msg]) := by
  refine ⟨fun p _ _ _ => raise_move p.addr _ w _ [stringVal msg], ?_⟩
  intro _ _ he
  unfold raise at he
  cases hr : exceptionVal w w.wk.argumentError [stringVal msg] <;> rw [hr] at he <;> contradiction

private theorem copyto_objects (hc : cfg.Plain) (ret : JType) (d s : Nat) (x y z : Val) :
    LocalCall w heap cfg "jl_genericmemory_copyto" ret [.obj d,x,.obj s,y,z] := by
  unfold LocalCall
  conv => arg 3; whnf
  conv => arg 4; ext p; whnf
  apply stable_memories d s "jl_genericmemory_copyto on non-memory objects"
  intro a m b n
  simp only [pure_bind, HeapObject.move, MemoryData.move]
  split
  · apply stable_argumentError
  apply stable_bind (fun _ => id)
  · intro p _ _ _; exact nativeArg_move p.addr w z
  intro count
  apply stable_bind (fun p => Pointer.move p.addr)
  · intro p _ _ _; exact pointerArg_move p.addr w hc x
  intro dp
  apply stable_bind (fun p => Pointer.move p.addr)
  · intro p _ _ _; exact pointerArg_move p.addr w hc y
  intro sp
  dsimp only [id_eq]
  split
  · split
    · exact stable_pure (nothingVal w)
    apply stable_bind (fun _ => id)
    · intro p _ _ _; exact hc.addressNumber p.addr dp
    intro i
    apply stable_bind (fun _ => id)
    · intro p _ _ _; exact hc.addressNumber p.addr sp
    intro j
    apply stable_moveBytes hc
    intro h
    apply stable_moveBytes hc
    intro _
    exact stable_pure (nothingVal w)
  · apply stable_moveBytes hc dp sp _
    intro _
    exact stable_pure (nothingVal w)

private theorem copyto (hc : cfg.Plain) (ret : JType) (dest x src y z : Val) :
    LocalCall w heap cfg "jl_genericmemory_copyto" ret [dest,x,src,y,z] := by
  cases dest with
  | obj => cases src with
    | obj => apply copyto_objects hc
    | _ => apply stable_gap
  | _ => apply stable_gap

private theorem memset (hc : cfg.Plain) (ret : JType) (x y z : Val) :
    LocalCall w heap cfg "memset" ret [x,y,z] := by
  change Stable _ _ (_ >>= _) (fun p => _ >>= _)
  apply stable_bind (fun _ => id)
  · intro p _ _ _; exact nativeArg_move p.addr w z
  intro n
  apply stable_bind (fun _ => id)
  · intro p _ _ _; exact nativeArg_move p.addr w y
  intro c
  apply stable_bind (fun p => Pointer.move p.addr)
  · intro p _ _ _; exact pointerArg_move p.addr w hc x
  intro dst
  dsimp only [id_eq]
  split
  · apply stable_bind (fun p => Val.move p.addr)
    · intro p _ _ _; exact pointerResult_move p.addr w hc ret dst
    intro v
    exact stable_pure v
  apply stable_bind (fun p => Val.move p.addr)
  · intro p _ _ _; exact pointerResult_move p.addr w hc ret dst
  intro v
  apply stable_bind (fun p => Place.move p.addr)
  · intro p hp hn hw; exact hp.place hn hw dst n false
  intro pl
  apply stable_step id Placement.heap
  · intro p hp hn _
    apply hp.updatePlace hn hc
    intro cells off
    rw [Cells.release_move]
    apply Result.bind_move
    intro b
    suffices ∀ ks : List Nat,
        ks.foldl (fun c' k => { c' with bytes := c'.bytes.insert (off + k) (UInt8.ofNat (c % 256)) })
          (b.move p.addr) =
          (ks.foldl (fun c' k => { c' with bytes := c'.bytes.insert (off + k) (UInt8.ofNat (c % 256)) })
            b).move p.addr from congrArg Result.ok (this (List.range n))
    intro ks
    induction ks generalizing b with
    | nil => rfl
    | cons k ks ih => exact ih { b with bytes := b.bytes.insert (off + k) (UInt8.ofNat (c % 256)) }
  · exact fun he => updatePlace_size he
  intro _
  exact stable_pure v

private theorem bytesAt_move {p : Placement} (hp : p.Good w) (hn : p.n ≤ heap.size)
    (hc : cfg.Plain) (hw : w.Closed) (x : Pointer) (n : Nat) :
    bytesAt w (p.heap heap) cfg (x.move p.addr) n =
      (bytesAt w heap cfg x n).move p.addr (fun (r, i) => (r.move p.addr, i)) := by
  unfold bytesAt
  rw [hp.place hn hw]
  apply Result.bind_move
  intro pl
  rw [Place.region_move p.addr hc]
  cases pl.region cfg with
  | mk r i =>
    simp only [Region.plain_move, Region.known_move]
    split
    · rfl
    by_cases h : r.known i n <;> simp [h]

private theorem stable_pointer (hc : cfg.Plain) (ret : JType) (q : Pointer) :
    Stable w heap (do pure (← pointerResult w cfg ret q, heap))
      (fun p => do pure (← pointerResult w cfg ret (q.move p.addr), p.heap heap)) := by
  apply stable_bind (fun p => Val.move p.addr)
  · intro p _ _ _; exact pointerResult_move p.addr w hc ret q
  intro v
  exact stable_pure v

private theorem memchr (hc : cfg.Plain) (reverse : Bool) (ret : JType) (x y z : Val) :
    LocalCall w heap cfg (if reverse then "memrchr" else "memchr") ret [x,y,z] := by
  cases reverse <;> change Stable _ _ (_ >>= _) (fun p => _ >>= _)
  all_goals
    apply stable_bind (fun p => Pointer.move p.addr)
    · intro p _ _ _; exact pointerArg_move p.addr w hc x
    intro src
    apply stable_bind (fun _ => id)
    · intro p _ _ _; exact nativeArg_move p.addr w y
    intro c
    apply stable_bind (fun _ => id)
    · intro p _ _ _; exact nativeArg_move p.addr w z
    intro n
    dsimp only [id_eq]
    split
    · exact stable_pointer hc ret (.raw 0)
    apply stable_bind (fun p (r, i) => (r.move p.addr, i))
    · intro p hp hn hw; exact bytesAt_move hp hn hc hw src n
    rintro ⟨r, off⟩
    dsimp only [Region.move]
    split
    · apply stable_bind (fun p => Pointer.move p.addr)
      · intro p _ _ _; exact hc.movePointer p.addr src _
      exact stable_pointer hc ret
    · exact stable_pointer hc ret (.raw 0)

private theorem memcmp (hc : cfg.Plain) (ret : JType) (x y z : Val) :
    LocalCall w heap cfg "memcmp" ret [x,y,z] := by
  change Stable _ _ (_ >>= _) (fun p => _ >>= _)
  apply stable_bind (fun _ => id)
  · intro p _ _ _; exact nativeArg_move p.addr w z
  intro n
  by_cases hz : (n == 0) = true
  · simp only [id_eq, hz, ite_true, pure_bind]
    apply stable_pure
  simp only [id_eq, hz]
  apply stable_bind (fun p => Pointer.move p.addr)
  · intro p _ _ _; exact pointerArg_move p.addr w hc x
  intro px
  apply stable_bind (fun p (r, i) => (r.move p.addr, i))
  · intro p hp hn hw; exact bytesAt_move hp hn hc hw px n
  rintro ⟨rx, ox⟩
  apply stable_bind (fun p => Pointer.move p.addr)
  · intro p _ _ _; exact pointerArg_move p.addr w hc y
  intro py
  apply stable_bind (fun p (r, i) => (r.move p.addr, i))
  · intro p hp hn hw; exact bytesAt_move hp hn hc hw py n
  rintro ⟨ry, oy⟩
  apply stable_pure
private theorem stable_stringObject (hc : cfg.Plain) (s : Val)
    {k : Nat × Heap → Result (Val × Heap)} {l : Placement → Nat × Heap → Result (Val × Heap)}
    (hk : ∀ a h, Stable w h (k (a,h)) (fun p => l p (p.addr a, p.heap h))) :
    Stable w heap (stringObject w heap cfg s >>= k)
      (fun p => stringObject w (p.heap heap) cfg (s.move p.addr) >>= l p) := by
  apply stable_step Prod.snd (fun p (a,h) => (p.addr a, p.heap h))
  · intro p hp hn _; exact hp.stringObject hn hc s
  · rintro ⟨a,h⟩ he; exact stringObject_size he
  · rintro ⟨a,h⟩; exact hk a h

private theorem string_ptr (hc : cfg.Plain) (ret : JType) (s : Val) :
    LocalCall w heap cfg "jl_string_ptr" ret [s] := by
  change Stable _ _ (_ >>= _) (fun p => _ >>= _)
  apply stable_stringObject hc s
  intro a h
  exact stable_pointer hc ret (.object a)

private theorem alloc_string (ret : JType) (v : Val) :
    LocalCall w heap cfg "jl_alloc_string" ret [v] := by
  change Stable _ _ (_ >>= _) (fun p => _ >>= _)
  apply stable_bind (fun _ => id)
  · intro p _ _ _; exact nativeArg_move p.addr w v
  intro n
  exact ⟨fun _ hp hn _ => hp.allocString hn cfg n, fun he => allocString_size he⟩

private theorem pchar_to_string (hc : cfg.Plain) (ret : JType) (x y : Val) :
    LocalCall w heap cfg "jl_pchar_to_string" ret [x,y] := by
  change Stable _ _ (_ >>= _) (fun p => _ >>= _)
  apply stable_bind (fun p => Pointer.move p.addr)
  · intro p _ _ _; exact pointerArg_move p.addr w hc x
  intro src
  apply stable_bind (fun _ => id)
  · intro p _ _ _; exact nativeArg_move p.addr w y
  intro n
  exact ⟨fun _ hp hn hw => hp.copyString hn hc hw src n, fun he => copyString_size he⟩

private def emptyLiteral (s : Val) : Bool := s matches .str []

private theorem string_to_memory (hc : cfg.Plain) (ret : JType) (s : Val) :
    LocalCall w heap cfg "jl_string_to_genericmemory" ret [s] := by
  change Stable _ _ (if emptyLiteral s then _ else _)
    (fun p => if emptyLiteral (s.move p.addr) then _ else _)
  have empty (f : Nat → Nat) : emptyLiteral (s.move f) = emptyLiteral s := by cases s <;> rfl
  simp only [empty]
  split
  · exact ⟨fun _ hp hn _ => hp.memoryNew hn cfg (.type_ (cReturnType w ret)) (intVal w 0),
      fun he => memoryNew_size he⟩
  apply stable_stringObject hc s
  intro a h
  apply stable_bind (fun _ => id)
  · intro p _ _ _; exact (Result.move_memoryStorage p.addr w (cReturnType w ret)).symm
  rintro ⟨storage, zero⟩
  constructor
  · intro p hp hn _
    simp only [id_eq, Result.move_pure, hp.memoryObject hn, hp.push hn, Val.move, Placement.addr_size hn]
    cases memoryObject h a <;> simp [HeapObject.move] <;> rfl
  · intro v h' he
    cases he
    simp

private theorem memory_to_string (hc : cfg.Plain) (ret : JType) (m n : Val) :
    LocalCall w heap cfg "jl_genericmemory_to_string" ret [m,n] := by
  change Stable _ _ (_ >>= _) (fun p => _ >>= _)
  apply stable_bind (fun _ => id)
  · intro p _ _ _; exact nativeArg_move p.addr w n
  intro len
  exact ⟨fun _ hp hn hw => hp.memoryToString hn hc hw m len, fun he => memoryToString_size he⟩

set_option maxHeartbeats 4000000 in
private theorem local_heapCFunction (hc : cfg.Plain) {name : String}
    (hs : (LocalOp.foreign name).unsupported = false) (ret : JType) (args : List Val) :
    LocalCall w heap cfg name ret args := by
  dsimp only [LocalOp.unsupported] at hs
  split at hs
  · rcases args with _ | ⟨m, _ | ⟨_, _⟩⟩ <;> first | apply stable_gap | apply stable_pure
  · rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
      first | apply stable_gap | apply copyto hc
  · rcases args with _ | ⟨v, _ | ⟨_, _⟩⟩ <;>
      first | apply stable_gap | (cases v <;> first | apply stable_gap | apply stored_inline)
  · rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | apply stable_gap | apply memmove hc
  · rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | apply stable_gap | apply memmove hc
  · rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | apply stable_gap | apply memset hc
  · rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | apply stable_gap | apply memcmp hc
  · cases args <;> first | apply stable_gap | apply stable_pure
  · cases args <;> first | apply stable_gap | apply stable_pure
  · rcases args with _ | ⟨x, xs⟩
    · apply stable_gap
    cases x with
    | type_ =>
      rcases xs with _ | ⟨y, _ | ⟨_, _⟩⟩ <;>
        first | apply stable_gap | (cases y <;> first | apply stable_gap | apply types_equal)
    | _ => apply stable_gap
  · rcases args with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> try apply stable_gap
    cases v <;> apply stable_pure
  · rcases args with _ | ⟨x, xs⟩
    · apply stable_gap
    cases x with
    | tvar => rcases xs with _ | ⟨y, _ | ⟨_, _⟩⟩ <;> first | apply stable_gap | apply unionall
    | _ => apply stable_gap
  · rcases args with _ | ⟨x, xs⟩
    · apply stable_gap
    cases x with
    | module_ =>
      rcases xs with _ | ⟨y, _ | ⟨_, _⟩⟩ <;>
        first | apply stable_gap | (cases y <;> first | apply stable_gap | apply is_const)
    | _ => apply stable_gap
  · cases args <;> first | apply stable_gap | apply stable_pure
  · cases args <;> first | apply stable_gap | apply stable_pure
  · cases args <;> first | apply stable_gap | apply stable_pure
  · rcases args with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> first | apply stable_gap | apply string_ptr hc
  · rcases args with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> first | apply stable_gap | apply alloc_string
  · rcases args with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> first | apply stable_gap | apply string_to_memory hc
  · rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> first | apply stable_gap | apply memory_to_string hc
  · rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | apply stable_gap | apply memchr hc false
  · rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | apply stable_gap | apply memchr hc true
  · rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> first | apply stable_gap | apply pchar_to_string hc
  · rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> try apply stable_gap
    change Stable _ _ (_ >>= _) (fun p => _ >>= _)
    apply stable_bind (fun _ => id)
    · intro p _ _ _; exact nativeArg_move p.addr w x
    intro a
    apply stable_bind (fun _ => id)
    · intro p _ _ _; exact nativeArg_move p.addr w y
    intro b
    apply stable_pure
  all_goals try contradiction
  all_goals
    rcases args with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> try apply stable_gap
    change Stable _ _ (_ >>= _) (fun p => _ >>= _)
    apply stable_bind (fun _ => id)
    · intro p _ _ _; exact nativeArg_move p.addr w x
    intro a
    apply stable_pure

end Foreign

open Foreign in
theorem Placement.Good.cFunctionWithIdSet {p : Placement} {w : World} {heap : Heap} {cfg : Config}
    (hp : p.Good w) (hn : p.n ≤ heap.size) (hc : cfg.Plain) (hw : w.Closed)
    (bindings : List (Nat × Nat)) (name : String) (ret : JType) (args : List Val) :
    J2L.cFunctionWithIdSet w (p.heap heap) (moveBindings p.addr bindings) cfg name ret
        (args.map (Val.move p.addr)) =
      (J2L.cFunctionWithIdSet w heap bindings cfg name ret args).move p.addr
        (fun (v, h, b) => (v.move p.addr, p.heap h, moveBindings p.addr b)) := by
  cases hs : (LocalOp.foreign name).unsupported with
  | true => simp only [J2L.cFunctionWithIdSet, hs, hc.localOnly, Bool.and_self, ite_true]; rfl
  | false =>
    rw [local_call hs, local_call hs, containAddresses_move]
    split
    · rfl
    have hm := (local_heapCFunction hc hs ret args).1 p hp hn hw
    dsimp only at hm
    rw [hm]
    apply Result.bind_move
    intro x
    rfl

open Foreign in
theorem cFunctionWithIdSet_size {w : World} {heap : Heap} {cfg : Config} (hc : cfg.Plain)
    {bindings : List (Nat × Nat)} {name : String} {ret : JType} {args : List Val}
    {v : Val} {heap' : Heap} {bindings' : List (Nat × Nat)}
    (he : cFunctionWithIdSet w heap bindings cfg name ret args = .ok (v, heap', bindings')) :
    heap.size ≤ heap'.size := by
  cases hs : (LocalOp.foreign name).unsupported with
  | true =>
    simp only [cFunctionWithIdSet, hs, hc.localOnly, Bool.and_self, ite_true] at he
    contradiction
  | false =>
    rw [local_call hs] at he
    split at he
    · contradiction
    cases hr : heapCFunction w heap cfg name ret args with
    | ok x =>
      obtain ⟨u, h⟩ := x
      rw [hr] at he
      cases he
      exact (local_heapCFunction hc hs ret args).2 hr
    | _ => rw [hr] at he; contradiction

end J2L
