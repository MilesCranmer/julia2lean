import Julia2Lean.Import.PlaceTypes
import Julia2Lean.Import.PlaceWorld
import Julia2Lean.Import.PlaceAlgebra
import Julia2Lean.Import.PlaceMemory
import Julia2Lean.Import.PlaceFields

/-!
# Dispatch and frame creation under a heap placement

The method table sees dispatch types. Static parameters returned by signature
matching are fixed under relocation, so the same method wins on either heap.
-/

namespace J2L

private theorem pure_bind_result {α β : Type} (a : α) (k : α → Result β) :
    (pure a >>= k) = k a := rfl

private theorem bind_using {α β : Type} {f : Nat → Nat} {g : α → α} {h : β → β}
    {r r' : Result α} {k k' : α → Result β} (hr : r' = r.move f g)
    (hk : ∀ a, k' (g a) = (k a).move f h) : (r' >>= k') = (r >>= k).move f h := by
  rw [hr]
  exact Result.bind_move hk

private theorem fold_bind_fixed {α β γ : Type} {f : Nat → Nat} {g : α → α} {h : γ → γ}
    {l : List β} {step : α → β → Result α} {init : α} {k : α → Result γ}
    (hi : g init = init) (hs : ∀ a b, step (g a) b = (step a b).move f g)
    (hk : ∀ a, k (g a) = (k a).move f h) :
    (l.foldlM step init >>= k) = (l.foldlM step init >>= k).move f h := by
  apply bind_using _ hk
  suffices ∀ a, l.foldlM step (g a) = (l.foldlM step a).move f g by
    simpa only [hi] using this init
  intro a
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldlM_cons, List.foldlM_cons, hs]
    exact Result.bind_move ih

theorem Result.move_mostSpecific (f : Nat → Nat) (w : World) (ids : List Nat) (actual : List JType) :
    (mostSpecific w ids actual).move f (Option.map fun (i, ps) => (i, ps.map (Val.move f))) =
      mostSpecific w ids actual := by
  unfold mostSpecific
  symm
  apply fold_bind_fixed (g := List.map fun (i, ps) => (i, ps.map (Val.move f))) rfl
  · intro acc i
    dsimp only
    cases w.methods[i]? with
    | none => rfl
    | some m =>
      simp only [pure_bind_result]
      split
      · rfl
      apply bind_using (Result.move_matchSignatureTypes f w m.sig actual).symm
      intro ps
      cases ps <;> rfl
  · intro applicable
    simp only [List.filter_map, List.all_map, Function.comp_def]
    generalize List.filter _ applicable = winners
    match winners with
    | [] | [_] | _ :: _ :: _ => rfl

theorem methodError_ne_ok {α : Type} (w : World) (heap : Heap) (f : Val) (args : List Val) (x : α) :
    methodError w heap f args ≠ .ok x := by
  unfold methodError
  split
  · intro h; contradiction
  cases tupleVal w heap args with
  | ok tup =>
    change (exceptionVal w w.wk.methodError [f, tup, uintVal w w.age]).bind Result.thrown ≠ .ok x
    cases exceptionVal w w.wk.methodError [f, tup, uintVal w w.age] <;> intro h <;> contradiction
  | _ => intro h; contradiction

namespace Placement.Good

variable {p : Placement} {w : World} {heap : Heap} (hp : p.Good w) (hn : p.n ≤ heap.size)
include hp hn

theorem methodError {α β : Type} (f : Val) (args : List Val) (k : α → β) :
    J2L.methodError w (p.heap heap) (f.move p.addr) (args.map (Val.move p.addr)) =
      (J2L.methodError w heap f args).move p.addr k := by
  simp only [J2L.methodError, containsAddress_move, containAddresses_move]
  split
  · rfl
  rw [hp.tupleVal hn]
  apply Result.bind_move
  intro tup
  exact raise_move p.addr k w _ [f, tup, uintVal w w.age]

theorem candidateMethods (f : Val) :
    J2L.candidateMethods w (p.heap heap) (f.move p.addr) =
      (J2L.candidateMethods w heap f).move p.addr id := by
  have h := hp.typeOf hn f
  cases f with
  | type_ t =>
    simp only [Val.move, J2L.candidateMethods]
    split <;> split <;> rfl
  | _ =>
    simp only [Val.move, J2L.candidateMethods] at h ⊢
    rw [h]
    apply Result.bind_move
    intro t
    simp only [id_eq]
    split <;> first | rfl | split <;> rfl

theorem dispatch (f : Val) (args : List Val) :
    J2L.dispatch w (p.heap heap) (f.move p.addr) (args.map (Val.move p.addr)) =
      (J2L.dispatch w heap f args).move p.addr (fun (i, ps) => (i, ps.map (Val.move p.addr))) := by
  unfold J2L.dispatch
  rw [← List.map_cons, hp.dispatchTypes hn]
  apply Result.bind_move
  intro ts
  rw [hp.candidateMethods hn]
  apply Result.bind_move
  intro ids
  apply bind_using (Result.move_mostSpecific p.addr w ids ts).symm
  intro entry
  cases entry with
  | some => rfl
  | none => exact hp.methodError hn f args _

omit hp hn in
private theorem mapM_fixed {α β : Type} {f : Nat → Nat} {param : α → Result β} {xs : List α}
    (h : ∀ v, param v = (param v).move f id) :
    xs.mapM param = (xs.mapM param).move f id := by
  simpa only [List.map_id, show List.map (@id β) = id by funext vs; simp] using
    Result.mapM_move (g := id) (k' := param) h xs

theorem invokeDispatch (f T : Val) (args : List Val) :
    J2L.invokeDispatch w (p.heap heap) (f.move p.addr) (T.move p.addr) (args.map (Val.move p.addr)) =
      (J2L.invokeDispatch w heap f T args).move p.addr (fun (i, ps) => (i, ps.map (Val.move p.addr))) := by
  simp only [J2L.invokeDispatch, containsAddress_move]
  split
  · rfl
  clear ‹¬ containsAddress T = true›
  cases T <;> try rfl
  rename_i t
  cases t <;> try rfl
  rename_i n ps
  simp only [Val.move, pure_bind_result]
  split
  · rfl
  apply bind_using (g := id)
  · apply mapM_fixed
    intro param
    cases param with
    | ty t => cases t <;> rfl
    | _ => rfl
  intro params
  rw [hp.matchSignature hn]
  apply Result.bind_move
  intro matched
  simp only [Option.isNone_map, id_eq]
  split
  · rw [hp.tupleVal hn]
    apply Result.bind_move
    intro tup
    exact typeError_move p.addr _ w _ _ tup _
  rw [hp.candidateMethods hn]
  apply Result.bind_move
  intro ids
  rw [hp.dispatchType hn]
  apply Result.bind_move
  intro ft
  apply bind_using (Result.move_mostSpecific p.addr w ids (ft :: params)).symm
  intro entry
  cases entry with
  | none => exact raise_move p.addr _ w _ [f, .type_ (.dt n ps), uintVal w w.age]
  | some e =>
    obtain ⟨i, s⟩ := e
    simp only [Option.map_some]
    cases w.methods[i]? with
    | none => rfl
    | some m =>
      dsimp only
      rw [← List.map_cons, hp.matchSignature hn]
      apply Result.bind_move
      intro params
      cases params <;> rfl

theorem inferredReturnType (args : List Val) :
    J2L.inferredReturnType w (p.heap heap) (args.map (Val.move p.addr)) =
      (J2L.inferredReturnType w heap args).move p.addr (Val.move p.addr) := by
  match args with
  | [] | [_] => rfl
  | _ :: v :: _ :: _ =>
    cases v with
    | type_ t => cases t <;> rfl
    | _ => rfl
  | [f, v] =>
    cases v <;> try rfl
    rename_i t
    cases t <;> try rfl
    simp only [List.map, Val.move, J2L.inferredReturnType]
    split
    · rfl
    rw [hp.dispatchType hn]
    apply Result.bind_move
    intro ft
    simp only [id_eq]
    split <;> rfl

theorem stagedIndex (m : MethodDef) (f : Val) (args : List Val) :
    J2L.stagedIndex w (p.heap heap) m (f.move p.addr) (args.map (Val.move p.addr)) =
      (J2L.stagedIndex w heap m f args).move p.addr (FrameCode.move p.addr) := by
  unfold J2L.stagedIndex
  split
  · rfl
  rw [← List.map_cons, hp.dispatchTypes hn]
  apply Result.bind_move
  intro ts
  simp only [id_eq]
  split <;> rfl

theorem makeFrame (hw : w.Closed) (i : Nat) (f : Val) (args params : List Val) :
    J2L.makeFrame w (p.heap heap) i (f.move p.addr) (args.map (Val.move p.addr)) (params.map (Val.move p.addr)) =
      (J2L.makeFrame w heap i f args params).move p.addr (Frame.move p.addr) := by
  unfold J2L.makeFrame
  cases w.methods[i]? with
  | none => rfl
  | some m =>
    simp only [pure_bind_result, hp.stagedIndex hn]
    apply Result.bind_move
    intro code
    rw [← hw.frameCode hp]
    cases frameCode w i code with
    | none => rfl
    | some body =>
      simp only [Option.map_some, List.length_map]
      split
      · split
        · rfl
        rw [← List.map_drop, hp.tupleVal hn]
        apply Result.bind_move
        intro tail
        simp [Frame.move, CodeInfo.move, IdMap.map, List.map_take, apply_ite]
      · split
        · simp [Frame.move, CodeInfo.move, IdMap.map, apply_ite]
        · rfl

variable {cfg : Config} (hc : cfg.Plain)
include hc

private theorem splatMemory (a start len : Nat) :
    (some <$> J2L.memoryElements w (p.heap heap) cfg (p.addr a) start len) =
      (some <$> J2L.memoryElements w heap cfg a start len : Result (Option (List Val))).move
        p.addr (Option.map (List.map (Val.move p.addr))) := by
  rw [hp.memoryElements hn hc]
  cases J2L.memoryElements w heap cfg a start len <;> rfl

theorem splatDirect (a : Val) :
    J2L.splatDirect w (p.heap heap) cfg (a.move p.addr) =
      (J2L.splatDirect w heap cfg a).move p.addr (Option.map (List.map (Val.move p.addr))) := by
  cases a with
  | struct_ t fs =>
    cases t <;> try rfl
    simp only [Val.move, Val.moveList_eq_map, J2L.splatDirect]
    split <;> rfl
  | svec fs => simp [Val.move, J2L.splatDirect]
  | pointer => simp only [Val.move, J2L.splatDirect]; split <;> rfl
  | obj a =>
    simp only [Val.move, J2L.splatDirect, hp.getElem? hn]
    cases heap[a]? with
    | none => rfl
    | some o =>
      have hf := HeapObject.field_move p.addr o
      obtain ⟨t, fields, memory, unexported⟩ := o
      cases t <;> try rfl
      simp only [Option.map_some, HeapObject.move] at hf ⊢
      split
      · rw [hp.memoryObject hn]
        cases J2L.memoryObject heap a <;> exact hp.splatMemory hn hc _ _ _
      split
      · rw [hf]
        apply Result.bind_move
        intro ref
        rw [hf]
        apply Result.bind_move
        intro size
        cases ref <;> try rfl
        cases size <;> try rfl
        rename_i v
        cases v <;> try rfl
        simp only [Option.map_some, Val.move, Val.moveList_eq_map, List.foldl_map, asNat_move]
        rw [hp.refTarget hn]
        apply Result.bind_move
        rintro ⟨_, m, _, start⟩
        exact hp.splatMemory hn hc m start _
      · rfl
  | _ => rfl

theorem splitApply (args : List Val) :
    J2L.splitApply w (p.heap heap) cfg (args.map (Val.move p.addr)) =
      (J2L.splitApply w heap cfg args).move p.addr (fun (vs, rest) =>
        (vs.map (Val.move p.addr), rest.map fun (x, xs) => (x.move p.addr, xs.map (Val.move p.addr)))) := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    rw [List.map_cons, J2L.splitApply, J2L.splitApply, hp.splatDirect hn hc]
    apply Result.bind_move
    intro direct
    cases direct with
    | none => rfl
    | some xs =>
      simp only [Option.map_some, ih]
      apply Result.bind_move
      rintro ⟨ys, rest⟩
      simp [List.map_append]

end Placement.Good

theorem iterateFrame_move (a : Nat → Nat) (w : World) (method : Nat) (iterate f pre x : Val) (rest : List Val) :
    iterateFrame w method (iterate.move a) (f.move a) (pre.move a) (x.move a) (rest.map (Val.move a)) =
      (iterateFrame w method iterate f pre x rest).move a := by
  have h : (rest.map Arg.lit).map (Arg.move a) = (rest.map (Val.move a)).map Arg.lit := by
    rw [List.map_map, List.map_map]; rfl
  have hb : (splatCode w iterate f pre x rest).move a =
      splatCode w (iterate.move a) (f.move a) (pre.move a) (x.move a) (rest.map (Val.move a)) := by
    unfold splatCode
    rw [← h]
    rfl
  simp [iterateFrame, Frame.move, hb, FrameCode.move, IdMap.map]

private theorem plain_move (f : Nat → Nat) (w : World) (v : Val) :
    isPlain w (v.move f) = isPlain w v ∧ (isPlain w v = true → v.move f = v) := by
  cases v with
  | struct_ t vs =>
    cases t with
    | dt _ ps => cases ps <;> cases vs <;> simp [isPlain, Val.move]
    | _ => simp [isPlain, Val.move]
  | bits t n i => exact ⟨rfl, fun _ => rfl⟩
  | _ => simp [isPlain, Val.move]

theorem chosenText_move (f : Nat → Nat) (w : World) (cfg : Config) (i : Nat) (args : List Val) :
    chosenText w cfg i (args.map (Val.move f)) = (chosenText w cfg i args).map (Val.move f) := by
  have h : isPlain w ∘ Val.move f = isPlain w := funext fun v => (plain_move f w v).1
  have ht : turnsIntoText w i (args.map (Val.move f)) = turnsIntoText w i args := by
    rw [turnsIntoText, List.all_map, h, turnsIntoText]
  unfold chosenText
  cases cfg.text with
  | none => rfl
  | some text =>
    cases ha : turnsIntoText w i args with
    | false => simp [ht, ha]
    | true =>
      have he : args.map (Val.move f) = args := by
        conv => rhs; rw [← List.map_id args]
        exact List.map_congr_left fun v hv =>
          (plain_move f w v).2 (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).2 v hv)
      simp [he, ha, Val.move]

private theorem typeVarBound_move (a : Nat → Nat) (w : World) (context : String) (v : Val) :
    let bound : Val → Result JType := fun v => match v with
      | .type_ (.vararg ..) => typeArgError w "TypeVar" v context
      | .type_ t => .ok t
      | .tvar x => .ok (JType.var x.id)
      | v => typeArgError w "TypeVar" v context
    bound (v.move a) = (bound v).move a id := by
  intro bound
  cases v with
  | type_ t =>
    cases t with
    | vararg t n => exact typeArgError_move a id w "TypeVar" (.type_ (.vararg t n)) context
    | _ => rfl
  | tvar => rfl
  | _ => exact typeArgError_move a id w "TypeVar" _ context

theorem newTypeVar_move (a : Nat → Nat) (w : World) (i : Nat) (args : List Val) :
    newTypeVar w i (args.map (Val.move a)) = (newTypeVar w i args).move a (Val.move a) := by
  match args with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
  | [name, lb, ub] =>
    simp only [List.map, newTypeVar, containsAddress_move]
    split
    · rfl
    have he := typeError_move a (@id Nat) w "TypeVar" (.dt w.wk.symbol []) name ""
    cases name <;> simp only [Val.move] at he ⊢
    all_goals first | apply bind_using he; intro n | simp only [pure_bind_result]
    all_goals
      apply bind_using (typeVarBound_move a w "lower bound" lb)
      intro l
      apply bind_using (typeVarBound_move a w "upper bound" ub)
      intro u
      rfl

end J2L
