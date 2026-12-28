import Checks.Checkpoint
import Gen.Canary.World

/-!
Kernel-checked replay of the JuliaLang/julia#63269 canary call `hash(1)`. Run by
`scripts/kernel-checks.sh`; not part of the default build.
-/

namespace J2L.Checks.Canary

set_option maxRecDepth 100000

kernel_replay integerHash Gen.Canary.world Gen.Canary.calls "canary integer hash" 10

end J2L.Checks.Canary
