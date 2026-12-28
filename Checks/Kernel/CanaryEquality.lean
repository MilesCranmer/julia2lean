import Checks.Checkpoint
import Gen.Canary.World

/-!
Kernel-checked replay of the JuliaLang/julia#63269 canary call `isequal(x, 1)`, and the
recorded fact that Julia hashes `x` and `1` differently. Run by
`scripts/kernel-checks.sh`, one module at a time; not part of the default build.
-/

namespace J2L.Checks.Canary

set_option maxRecDepth 100000

example : recordedDifferent Gen.Canary.calls "canary fractional hash" "canary integer hash" = true := by
  decide +kernel

kernel_replay equality Gen.Canary.world Gen.Canary.calls "canary equality" 10

end J2L.Checks.Canary
