import Laws

open J2L

/-- The unused slot of a unary node can point anywhere, even when marked non-null. -/
theorem Tree.unary_with_unused_slot :
    ∃ (w : World) (node slot : JType), ∀ (h : Heap) (v : Val) (t : Tree), Tree.At h v t →
      ∀ (op : UInt8) (flag : Bool) (other : Nat),
        let nullable := fun b x => Val.struct_ slot [JuliaPrim.val w (b : Bool), x]
        let children := Val.struct_ (.dt w.wk.tuple [.ty slot, .ty slot])
          [nullable false v, nullable flag (.obj other)]
        let parent : HeapObject := { ty := node, fields := #[some (JuliaPrim.val w (1 : UInt8)),
          none, none, none, some (JuliaPrim.val w op), some children] }
        Tree.At (h.push parent) (.obj h.size) (.unary op t) := by
  exact ⟨_, _, _, fun h v t ht op flag other =>
    ⟨h.size, v, none, none, none, flag, other, rfl, Array.getElem?_push_size,
      Tree.At.mono _ _ (Heap.Extends.push _ _) _ _ ht⟩⟩

#print axioms Tree.unary_with_unused_slot
