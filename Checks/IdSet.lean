import Julia2Lean.Runtime.Show
import Gen.Collections.World

namespace J2L.Checks

private def require (ok : Bool) (message : String) : Result Unit :=
  if ok then .ok () else .gap message

/-- Exercise collisions, growth past UInt8 indices, tombstones, deletion and key
compaction through the C models used by Base.IdSet. -/
private def identitySetTransitions : Result Unit := do
  let w := Gen.Collections.world
  let cfg := Config.forWorld w
  let heap ← initialHeap w
  let some (kt, _) := w.dataTypes.find? (fun (t, _) => match t with
    | .dt n [.val (.sym k), .ty (.dt e []), _] =>
      n == w.wk.genericMemory && e == w.wk.any && w.symbols[k]? == some "not_atomic"
    | _ => false) | .gap "missing Memory{Any}"
  let (keys, heap) ← memoryNew w heap cfg (.type_ kt) (intVal w 400)
  let (idxs, heap) ← IdentitySet.allocIndices w heap cfg 0 0
  let mut heap := heap
  let mut idxs := idxs
  for i in [:300] do
    heap ← IdentitySet.setKey heap keys i (some (.typeName i))
    let (new, h) ← IdentitySet.insert 64 w heap cfg keys idxs i
    idxs := new
    heap := h
  let (_, o, m) ← IdentitySet.memory heap idxs
  require ((← IdentitySet.width w o m) == 16) "300 indices must promote to UInt16"
  for i in [:300] do
    let (found, _) ← IdentitySet.lookup w heap cfg keys idxs (.typeName i) false
    require (found == Int.ofNat i) s!"inserted key {i} not found at its index"
  let (removed, h) ← IdentitySet.lookup w heap cfg keys idxs (.typeName 40) true
  heap := h
  require (removed == 40 && (← IdentitySet.keyAt heap keys 40).isNone) "pop must clear its key"
  let (absent, _) ← IdentitySet.lookup w heap cfg keys idxs (.typeName 40) false
  require (absent == -1) "a popped key must be absent"
  for i in [:300] do
    if i != 40 then
      let (found, _) ← IdentitySet.lookup w heap cfg keys idxs (.typeName i) false
      require (found == Int.ofNat i) "a tombstone must not hide a colliding key"
  heap ← IdentitySet.setKey heap keys 40 (some (.typeName 40))
  let (new, h) ← IdentitySet.insert 64 w heap cfg keys idxs 40
  idxs := new
  heap := h
  let (found, _) ← IdentitySet.lookup w heap cfg keys idxs (.typeName 40) false
  require (found == 40) "reinsertion must reuse a tombstone"
  -- Fill a small key store, remove an interior key, then force compaction.
  let (small, h) ← memoryNew w heap cfg (.type_ kt) (intVal w 4)
  heap := h
  for i in [:4] do heap ← IdentitySet.setKey heap small i (some (.typeName i))
  heap ← IdentitySet.setKey heap small 1 none
  -- Use an actual Int64 memory slot for the newidx out-parameter.
  let some (it, _) := w.dataTypes.find? (fun (t, _) => match t with
    | .dt n [.val (.sym k), .ty (.dt e []), _] =>
      n == w.wk.genericMemory && e == w.wk.int64 && w.symbols[k]? == some "not_atomic"
    | _ => false) | .gap "missing Memory{Int64}"
  let (out, h) ← memoryNew w heap cfg (.type_ it) (intVal w 1)
  heap := h
  let (a, _, _) ← IdentitySet.memory heap out
  let (small, h) ← IdentitySet.putKey w heap cfg small (.typeName 4) (ptrVal w (memoryAddress a))
  heap := h
  let (_, _, md) ← IdentitySet.memory heap out
  let result ← readElement w cfg (.dt w.wk.int64 []) a md 0
  require (egal result (intVal w (-4))) "compaction must return -count-1"
  for (i, key) in [(0, 0), (1, 2), (2, 3), (3, 4)] do
    require ((← IdentitySet.keyAt heap small i) == some (.typeName key)) "compaction must preserve key order"

#eval show IO Unit from do
  match identitySetTransitions with
  | .ok _ => IO.println "IdSet: growth, UInt16 promotion, tombstones, reinsertion and compaction pass"
  | .gap s => throw (IO.userError s)
  | .ub s => throw (IO.userError s)
  | .thrown e => throw (IO.userError ("IdSet transitions threw: " ++ showValue 10 Gen.Collections.world e))

end J2L.Checks
