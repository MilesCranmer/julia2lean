import Julia2Lean.Runtime.Show
import Checks.Crc32cData

namespace J2L.Checks

#eval show IO Unit from do
  let w : World := default
  let ret := JType.dt w.wk.uint32 []
  let seed := Val.bits ret 32 (BitVec.ofNat 32 0xdeadbeef)
  match heapCFunction w #[] (Config.forWorld w) "jl_crc32c" ret
      [seed, ptrVal w (.raw 0), uintVal w 0] with
  | .ok (v, _) =>
    if !egal v seed then throw (IO.userError "empty CRC32C must preserve its seed")
  | .gap s => throw (IO.userError s)
  | _ => throw (IO.userError "empty CRC32C must not access its NULL buffer")
  for (offset, length, seed, expected) in Crc32cData.cases do
    let crc := Crc32c.checksum (fun i => UInt8.ofNat ((73 * (offset + i) + 19) % 256)) length (UInt32.ofNat seed)
    if crc.toNat != expected then
      throw (IO.userError s!"CRC32C differs from Julia at offset={offset}, length={length}, seed={seed}: {crc.toNat} != {expected}")
  IO.println s!"CRC32C: {Crc32cData.cases.size} Julia hardware/software reference cases agree; empty NULL buffer preserves its seed"

end J2L.Checks
