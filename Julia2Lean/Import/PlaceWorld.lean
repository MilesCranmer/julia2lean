import Julia2Lean.Import.PlaceDefs

/-! The addresses named by a world's code and globals belong to the session heap.
A placement fixes these addresses, so it can use the same world in either heap. -/

namespace J2L

/- The kernel traverses these tables by ordinary recursion. The compiler uses the
equivalent structural definitions, which build a table of recursive results during
kernel reduction even though each node needs only its immediate children. -/
private noncomputable def IdMap.every {α : Type} (ok : α → Bool) : IdMap α → Bool :=
  IdMap.rec (motive := fun _ => Bool) true fun x _ _ l r =>
    Option.rec (motive := fun _ => Bool) true ok x && l && r

private theorem IdMap.every_cons {α : Type} (ok : α → Bool) (x : Option α) (l r : IdMap α) :
    (IdMap.node x l r).every ok = (x.all ok && l.every ok && r.every ok) := by
  cases x <;> rfl

private def IdMap.everyImpl {α : Type} (ok : α → Bool) : IdMap α → Bool
  | .empty => true
  | .node x l r => x.all ok && l.everyImpl ok && r.everyImpl ok

@[csimp] private theorem IdMap.every_eq : @IdMap.every = @IdMap.everyImpl := by
  funext α ok m
  induction m with
  | empty => rfl
  | node x l r hl hr => rw [every_cons, everyImpl, hl, hr]

private noncomputable def checkList {α : Type u} (xs : List α) (ok : α → Bool) :=
  List.rec (motive := fun _ => Bool) true (fun x _ rest => ok x && rest) xs

@[csimp] private theorem checkList_eq : @checkList = @List.all := by
  funext α xs ok
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (ok x && checkList xs ok) = _
    rw [ih, List.all_cons]

theorem IdMap.every_node {α : Type} (ok : α → Bool) (x : Option α) (l r : IdMap α)
    (hx : x.all ok = true) (hl : l.every ok = true) (hr : r.every ok = true) :
    (IdMap.node x l r).every ok = true := by
  simp only [every_cons, hx, hl, hr, Bool.and_self]

private theorem IdMap.every_get {α : Type} {ok : α → Bool} {m : IdMap α} {k : Nat} {v : α}
    (h : m.every ok = true) (hv : m[k]? = some v) : ok v = true := by
  change m.get? k = some v at hv
  induction m generalizing k with
  | empty => contradiction
  | node x l r hl hr =>
    simp only [every_cons, Bool.and_eq_true, Option.all_eq_true] at h
    rw [get?] at hv
    split at hv
    · exact h.1.1 _ hv
    · exact hl h.1.2 hv
    · exact hr h.2 hv

private theorem IdMap.every_findEntry {α : Type} {ok : α → Bool} {m : IdMap α}
    (h : m.every ok = true) (test : α → Bool) (base scale : Nat) :
    (IdMap.findEntry?.go test base scale m).all (fun e => ok e.2) = true := by
  induction m generalizing base scale with
  | empty => rfl
  | node x l r hl hr =>
    simp only [every_cons, Bool.and_eq_true] at h
    have children :
        (findEntry?.earlier (findEntry?.go test base (2 * scale) l)
          (findEntry?.go test (base + scale) (2 * scale) r)).all (fun e => ok e.2) = true := by
      have a := hl h.1.2 base (2 * scale)
      have b := hr h.2 (base + scale) (2 * scale)
      generalize findEntry?.go test base (2 * scale) l = left at a ⊢
      generalize findEntry?.go test (base + scale) (2 * scale) r = right at b ⊢
      cases left <;> cases right <;> rw [findEntry?.earlier] <;> first | assumption | split <;> assumption
    cases x with
    | none => exact children
    | some v =>
      rw [findEntry?.go]
      split
      · exact h.1.1
      · exact children

private theorem IdMap.map_fixed {α : Type} {ok : α → Bool} {f : α → α} {m : IdMap α}
    (fix : ∀ x, ok x = true → f x = x) (h : m.every ok = true) : m.map f = m := by
  induction m with
  | empty => rfl
  | node x l r hl hr =>
    simp only [every_cons, Bool.and_eq_true] at h
    rw [map, hl h.1.2, hr h.2]
    cases x with
    | none => rfl
    | some a => rw [Option.map_some, fix a h.1.1]

mutual
  private def checkVal (n : Nat) (v : Val) : Bool :=
    match v with
    | .obj a | .pointer _ (.object a) _ => a.blt n
    | .struct_ _ vs | .svec vs => checkVals n vs
    | _ => true
  termination_by structural v

  private def checkVals (n : Nat) (vs : List Val) : Bool :=
    match vs with
    | [] => true
    | x :: xs => checkVal n x && checkVals n xs
  termination_by structural vs
end

private def checkArg (n : Nat) : Arg → Bool
  | .lit v => checkVal n v
  | _ => true

private def checkRhs (n : Nat) : Rhs → Bool
  | .arg a | .gcPreserveEnd a | .copyast a => checkArg n a
  | .call a xs | .new_ a xs => checkArg n a && xs.all (checkArg n)
  | .splatnew a b => checkArg n a && checkArg n b
  | .foreigncall _ _ _ xs | .gcPreserveBegin xs => xs.all (checkArg n)
  | _ => true

private def checkStmt (n : Nat) : Stmt → Bool
  | .eval r | .assign _ r => checkRhs n r
  | .gotoIfNot a _ | .ret a | .popException a => checkArg n a
  | .enter _ a => a.all (checkArg n)
  | .leave xs => xs.all (checkArg n)
  | _ => true

private def checkCode (n : Nat) (b : CodeInfo) := b.code.every (checkStmt n)

private def checkMethod (n : Nat) (m : MethodDef) :=
  m.body.all (checkCode n) && m.staged.all fun entry => checkCode n entry.2

private def checkGlobal (n age : Nat) (d : GlobalDef) : Bool :=
  d.value.all (checkVal n) &&
    (d.binding.bind fun b => activePartition age b.partitions).all fun part =>
      match part.restriction with
      | .value v => checkVal n v
      | _ => true

def World.checkClosed (w : World) : Bool :=
  let n := w.heap.length
  w.methods.every (checkMethod n) &&
  w.globals.every (checkGlobal n w.age) &&
  (w.cGlobals.all (fun entry => entry.2.blt n) &&
   checkList w.dataTypes (fun (_, info) => info.layout.all (fun v => !containsObject v)))

abbrev World.Closed (w : World) : Prop := w.checkClosed = true

/-- The generated module checks the method and global subtrees and the layout lists separately. -/
theorem World.closed_of_parts (w : World)
    (hm : w.methods.every (checkMethod w.heap.length) = true)
    (hg : w.globals.every (checkGlobal w.heap.length w.age) = true)
    (hl : checkList w.dataTypes (fun (_, info) => info.layout.all (fun v => !containsObject v)) = true)
    (hc : w.cGlobals.all (fun entry => entry.2.blt w.heap.length) = true) : w.Closed := by
  simp only [Closed, checkClosed, hm, hg, hl, hc, Bool.and_self]

section
variable {n : Nat} {f : Nat → Nat}

mutual
  private theorem move_val (hf : ∀ i, i < n → f i = i) (v : Val) (h : checkVal n v = true) :
      v.move f = v := by
    cases v with
    | obj a => rw [Val.move, hf a (Nat.blt_eq.mp h)]
    | pointer _ place _ => cases place with
      | object a => rw [Val.move, Allocation.move, hf a (Nat.blt_eq.mp h)]
      | _ => rfl
    | struct_ _ vs | svec vs => rw [Val.move, move_vals hf vs h]
    | _ => rfl
  termination_by structural v

  private theorem move_vals (hf : ∀ i, i < n → f i = i) (vs : List Val) (h : checkVals n vs = true) :
      Val.moveList f vs = vs := by
    cases vs with
    | nil => rfl
    | cons x xs =>
      simp only [checkVals, Bool.and_eq_true] at h
      rw [Val.moveList, move_val hf x h.1, move_vals hf xs h.2]
  termination_by structural vs
end

variable (hf : ∀ i, i < n → f i = i)
include hf

private theorem move_arg (a : Arg) (h : checkArg n a = true) : a.move f = a := by
  cases a with
  | lit v => rw [Arg.move, move_val hf v h]
  | _ => rfl

private theorem move_args (xs : List Arg) (h : xs.all (checkArg n) = true) :
    xs.map (Arg.move f) = xs :=
  (List.map_congr_left (g := id) fun x hx => move_arg hf x (List.all_eq_true.mp h x hx)).trans
    (List.map_id xs)

private theorem move_rhs (r : Rhs) (h : checkRhs n r = true) : r.move f = r := by
  cases r with
  | arg a | gcPreserveEnd a | copyast a => rw [Rhs.move, move_arg hf a h]
  | call a xs | new_ a xs =>
    simp only [checkRhs, Bool.and_eq_true] at h
    rw [Rhs.move, move_arg hf a h.1, move_args hf xs h.2]
  | splatnew a b =>
    simp only [checkRhs, Bool.and_eq_true] at h
    rw [Rhs.move, move_arg hf a h.1, move_arg hf b h.2]
  | foreigncall _ _ _ xs | gcPreserveBegin xs => rw [Rhs.move, move_args hf xs h]
  | _ => rfl

private theorem move_stmt (s : Stmt) (h : checkStmt n s = true) : s.move f = s := by
  cases s with
  | eval r | assign _ r => rw [Stmt.move, move_rhs hf r h]
  | gotoIfNot a _ | ret a | popException a => rw [Stmt.move, move_arg hf a h]
  | enter _ a => cases a with
    | none => rfl
    | some a => rw [Stmt.move, Option.map_some, move_arg hf a h]
  | leave xs => rw [Stmt.move, move_args hf xs h]
  | _ => rfl

private theorem move_code (b : CodeInfo) (h : checkCode n b = true) : b.move f = b := by
  unfold CodeInfo.move
  rw [IdMap.map_fixed (move_stmt hf) h]

end

private theorem move_splatCode (f : Nat → Nat) (w : World) (i g pre x : Val) (xs : List Val) :
    (splatCode w i g pre x xs).move f =
      splatCode w (i.move f) (g.move f) (pre.move f) (x.move f) (xs.map (Val.move f)) := by
  have h : (xs.map Arg.lit).map (Arg.move f) = (xs.map (Val.move f)).map Arg.lit := by
    rw [List.map_map, List.map_map]; rfl
  unfold splatCode
  rw [← h]
  rfl

private theorem move_modifyCode (f : Nat → Nat) (form : Builtin) (n : Nat) (t : JType) :
    (modifyCode form n t).move f = modifyCode form n t := by
  have h : ((List.range n).map fun i => Arg.slot (4 + i)).map (Arg.move f) =
      (List.range n).map fun i => Arg.slot (4 + i) := by rw [List.map_map]; rfl
  unfold modifyCode
  conv => rhs; rw [← h]
  rfl

namespace World.Closed

variable {w : World} {p : Placement}

private theorem method_ok (hw : w.Closed) {i : Nat} {m : MethodDef} (hm : w.methods[i]? = some m) :
    checkMethod w.heap.length m = true := by
  simp only [Closed, checkClosed, Bool.and_eq_true] at hw
  exact IdMap.every_get hw.1.1 hm

private theorem frameCode_move (hw : w.Closed) {f : Nat → Nat}
    (hf : ∀ i, i < w.heap.length → f i = i) (i : Nat) (c : FrameCode) :
    (J2L.frameCode w i c).map (CodeInfo.move f) = J2L.frameCode w i (c.move f) := by
  cases c with
  | method =>
    simp only [FrameCode.move, J2L.frameCode]
    cases hm : w.methods[i]? with
    | none => rfl
    | some m =>
      have h := hw.method_ok hm
      simp only [checkMethod, Bool.and_eq_true, Option.all_eq_true] at h
      simp only [Option.bind]
      cases hb : m.body with
      | none => rfl
      | some b => rw [Option.map_some, move_code hf b (h.1 b hb)]
  | staged k =>
    simp only [FrameCode.move, J2L.frameCode]
    cases hm : w.methods[i]? with
    | none => rfl
    | some m =>
      have h := hw.method_ok hm
      simp only [checkMethod, Bool.and_eq_true, List.all_eq_true] at h
      simp only [Option.bind]
      cases hb : m.staged[k]? with
      | none => rfl
      | some e => rw [Option.map_some, Option.map_some, move_code hf e.2 (h.2 e (List.mem_of_getElem? hb))]
  | splat => simp only [J2L.frameCode, FrameCode.move, Option.map_some, move_splatCode]
  | modify => simp only [J2L.frameCode, FrameCode.move, Option.map_some, move_modifyCode]

theorem frameCode (hw : w.Closed) (hp : p.Good w) (i : Nat) (c : FrameCode) :
    (J2L.frameCode w i c).map (CodeInfo.move p.addr) = J2L.frameCode w i (c.move p.addr) :=
  hw.frameCode_move hp.session i c

theorem methodBody_move (hw : w.Closed) {f : Nat → Nat}
    (hf : ∀ i, i < w.heap.length → f i = i) (i : Nat) (c : FrameCode) :
    (J2L.methodBody w i c).move f = J2L.methodBody w i (c.move f) := by
  unfold J2L.methodBody
  rw [← hw.frameCode_move hf]
  cases J2L.frameCode w i c <;> rfl

theorem methodBody (hw : w.Closed) (hp : p.Good w) (i : Nat) (c : FrameCode) :
    (J2L.methodBody w i c).move p.addr = J2L.methodBody w i (c.move p.addr) :=
  hw.methodBody_move hp.session i c

private theorem globals_ok (hw : w.Closed) :
    w.globals.every (checkGlobal w.heap.length w.age) = true := by
  simp only [Closed, checkClosed, Bool.and_eq_true] at hw
  exact hw.1.2

theorem globalValue (hw : w.Closed) (hp : p.Good w) {g : Nat} {d : GlobalDef} {v : Val}
    (hg : w.globals[g]? = some d) (hv : d.value = some v) : v.move p.addr = v := by
  have hd := IdMap.every_get hw.globals_ok hg
  simp only [checkGlobal, Bool.and_eq_true, hv, Option.all_some] at hd
  exact move_val hp.session v hd.1

theorem bindingRestriction (hw : w.Closed) (hp : p.Good w) {g : Nat} {d : GlobalDef}
    {b : BindingDef} {part : PartitionDef} {v : Val} (hg : w.globals[g]? = some d)
    (hb : d.binding = some b) (hpart : activePartition w.age b.partitions = some part)
    (hval : part.restriction = .value v) : v.move p.addr = v := by
  have hd := IdMap.every_get hw.globals_ok hg
  simp only [checkGlobal, Bool.and_eq_true, hb, Option.bind, hpart, Option.all_some, hval] at hd
  exact move_val hp.session v hd.2

theorem findGlobalValue (hw : w.Closed) (hp : p.Good w) {test : GlobalDef → Bool}
    {g : Nat} {d : GlobalDef} {v : Val} (hg : w.globals.findEntry? test = some (g, d))
    (hv : d.value = some v) : v.move p.addr = v := by
  have h := IdMap.every_findEntry hw.globals_ok test 0 1
  unfold IdMap.findEntry? at hg
  simp only [hg, Option.all_some, checkGlobal, Bool.and_eq_true, hv] at h
  exact move_val hp.session v h.1

theorem getGlobal (hw : w.Closed) (hp : p.Good w) (g : Nat) :
    (J2L.getGlobal w g).move p.addr (Val.move p.addr) = J2L.getGlobal w g := by
  unfold J2L.getGlobal
  cases hg : w.globals[g]? with
  | none => rfl
  | some d =>
    obtain ⟨_, _, value, _, _, _, _⟩ := d
    cases value with
    | none => rfl
    | some v => exact congrArg Result.ok (hw.globalValue hp hg rfl)

theorem cGlobal (hw : w.Closed) (hp : p.Good w) {s a : Nat} (h : (s, a) ∈ w.cGlobals) :
    p.addr a = a := by
  simp only [Closed, checkClosed, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hw
  exact hp.session a (hw.2.1 _ h)

theorem layout (hw : w.Closed) {t : JType} {info : DataTypeInfo} {v : Val}
    (hd : (t, info) ∈ w.dataTypes) (hv : info.layout = some v) : containsObject v = false := by
  simp only [Closed, checkClosed, Bool.and_eq_true, checkList_eq, List.all_eq_true] at hw
  have h := hw.2.2 _ hd
  simpa [hv] using h

end World.Closed
end J2L
