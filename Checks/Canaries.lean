import Checks.Report
import Gen.Canary.World

/-!
Prints what the translated code returns for the four canary calls of
JuliaLang/julia#63269 and #53435, next to what real Julia returned.
-/

namespace J2L.Checks

def showCanaries (w : World) (cases : List CallCase) : IO Unit := do
  for c in cases.filter (fun c => c.label.startsWith "canary") do
    let s := runCall w (Config.forWorld w) 200000 c.f c.args
    IO.println s!"{w.julia} | {c.label} | Lean: {showOutcome w s.outcome} | Julia: {expectedString w c.julia}"

#eval showCanaries Gen.Canary.world Gen.Canary.calls

end J2L.Checks
