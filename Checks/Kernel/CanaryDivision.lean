import Checks.Checkpoint
import Gen.Canary.World

/-!
Kernel-checked replay of the JuliaLang/julia#53435 canary call
`Int8(8) // Complex{Int8}(0, 100)`, where `abs2` wraps. Run by
`scripts/kernel-checks.sh`; not part of the default build.
-/

namespace J2L.Checks.Canary

set_option maxRecDepth 100000

kernel_replay division Gen.Canary.world Gen.Canary.calls "canary division" 10

end J2L.Checks.Canary
