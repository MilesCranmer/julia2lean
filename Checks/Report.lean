import Julia2Lean.Runtime.Show

namespace J2L.Checks

structure Report where
  agree : Nat := 0
  disagree : Nat := 0
  /-- Calls that agree with Julia only under a compiler choice the runtime leaves open
  (`choiceAgreement`), with the choice. -/
  choice : Nat := 0
  choiceExamples : List String := []
  gap : Nat := 0
  ub : Nat := 0
  fuel : Nat := 0
  disagreementExamples : List String := []
  /-- Each gap and undefined-behaviour message, with its count and the first call
  that ended with it. -/
  gapMessages : List (String × Nat × String) := []
  ubMessages : List (String × Nat × String) := []
  fuelExamples : List String := []
  /-- Calls per example function (a label's first word) and outcome kind. -/
  byFunction : List (String × Nat) := []

def incrementMessage (messages : List (String × Nat)) (s : String) : List (String × Nat) :=
  match messages with
  | [] => [(s,1)]
  | (t,n)::xs => if s == t then (t,n+1)::xs else (t,n)::incrementMessage xs s

/-- `messages` with the count of `s` raised by one; a new message keeps `label` as its
first example. -/
def incrementExample (messages : List (String × Nat × String)) (s label : String) :
    List (String × Nat × String) :=
  match messages with
  | [] => [(s, 1, label)]
  | (t, n, l)::xs => if s == t then (t, n+1, l)::xs else (t, n, l)::incrementExample xs s label

def expectedString (w : World) : JuliaResult → String
  | .returned v => "returned " ++ showValue 64 w v
  | .threwType t => "threw type " ++ showType 64 w t

/-- The `muladd` site a frame stack names: the frame calling `Base.muladd`. -/
def siteLabel (w : World) (site : List (Nat × Nat)) : String :=
  match site.drop 1 with
  | (m, pc) :: _ => ((w.methods[m]?).map (·.name)).getD "?" ++ " statement " ++ toString pc
  | [] => "?"

/-- The sets of at most two of `xs`, single ones first. -/
def smallSubsets (xs : List α) : List (List α) :=
  xs.map ([·]) ++ (xs.zipIdx.flatMap fun (x, i) => (xs.drop (i+1)).map ([x, ·]))

/-- Whether the value a call returns depends on memory it read before anything wrote
it, which Julia leaves uninitialized (`Config.uninitializedByte`): rerun with every such
byte `0xff` instead of zero, it returns a different value, of the type Julia's returned
value has. -/
def readsNeverWritten (w : World) (fuel : Nat) (c : CallCase) (s : State) : Bool :=
  let cfg := { Config.forWorld w with uninitializedByte := some fun _ _ => 0xff }
  let t := runCall w cfg fuel c.f c.args
  match s.outcome, t.outcome, c.julia with
  | .returned u, .returned v, .returned j =>
    showValue 64 w (canonicalVal w s.heap (Config.forWorld w) u) !=
      showValue 64 w (canonicalVal w t.heap cfg v) &&
    match typeOf w s.heap u, typeOf w t.heap v, typeOf w s.heap j with
    | .ok a, .ok b, .ok tj => typeEgal [] a tj && typeEgal [] b tj
    | _, _, _ => false
  | _, _, _ => false

/-- The choice the runtime leaves open under which a call that disagrees with Julia's
recorded outcome agrees after all, if one is found: the NaN sign and payload LLVM leaves
unspecified (`Config.nanChoice`), the contents of never-written memory
(`readsNeverWritten`), or unfusing one or two of the `muladd` sites the run consulted
(`Config.fusedMuladd`), trying at most `tries` reruns. -/
def choiceAgreement (w : World) (fuel : Nat) (c : CallCase) (s : State) (tries : Nat := 200) :
    Option String :=
  if outcomeAgreesUpToNaN w s.outcome c.julia s.heap then some "NaN sign and payload"
  else if readsNeverWritten w fuel c s then some "never-written memory, which Julia leaves uninitialized"
  else ((smallSubsets s.muladdSites).take tries).findSome? fun unfused =>
    let cfg := { Config.forWorld w with fusedMuladd := some fun site => !unfused.contains site }
    let t := runCall w cfg fuel c.f c.args
    let reason := "muladd unfused at " ++ " and ".intercalate (unfused.map (siteLabel w))
    if outcomeAgrees w t.outcome c.julia t.heap cfg then some reason
    else if outcomeAgreesUpToNaN w t.outcome c.julia t.heap cfg then some (reason ++ ", NaN sign and payload")
    else none

def replayOne (w : World) (fuel : Nat) (r : Report) (c : CallCase) : Report :=
  let state := runCall w (Config.forWorld w) fuel c.f c.args
  let out := state.outcome
  let (r, kind) := match out with
    | .gap s => ({ r with gap := r.gap+1, gapMessages := incrementExample r.gapMessages s c.label }, "gap")
    | .ub s => ({ r with ub := r.ub+1, ubMessages := incrementExample r.ubMessages s c.label }, "ub")
    | .outOfFuel => ({ r with fuel := r.fuel+1, fuelExamples := (r.fuelExamples ++ [c.label]).take 10 }, "fuel")
    | _ =>
      if outcomeAgrees w out c.julia state.heap then ({ r with agree := r.agree+1 }, "agree")
      else
        let shown := c.label ++ ": " ++ showOutcome w (match out with
          | .returned v => .returned (canonicalVal w state.heap (Config.forWorld w) v)
          | o => o) ++ "; Julia " ++ expectedString w c.julia
        match choiceAgreement w fuel c state with
        | some reason =>
          ({ r with choice := r.choice+1, choiceExamples := (r.choiceExamples ++ [shown ++ "; agrees with " ++ reason]).take 10 },
           "choice")
        | none =>
          ({ r with disagree := r.disagree+1, disagreementExamples := (r.disagreementExamples ++ [shown]).take 10 },
           "disagree")
  let fn := (c.label.splitOn " ").headD c.label
  { r with byFunction := incrementMessage r.byFunction (fn ++ " " ++ kind) }

/-- Replays every recorded call. The step budget lets the interpreted `Dict` growth
calls finish (inserting 31 keys takes about 350,000 machine steps), and error messages
that print two `Float64`s with Ryu. -/
def replay (name : String) (w : World) (cases : Array CallCase) (fuel : Nat := 4000000) : IO Unit := do
  let start ← IO.monoMsNow
  let report := cases.foldl (replayOne w fuel) {}
  IO.println s!"{name}: cases={cases.size}, agree={report.agree}, choice={report.choice}, disagree={report.disagree}, gap={report.gap}, ub={report.ub}, fuel={report.fuel}"
  IO.println ("by function: " ++ ", ".intercalate (report.byFunction.map fun (s, n) => s!"{s} {n}"))
  for s in report.disagreementExamples do IO.println ("disagree: " ++ s)
  for s in report.choiceExamples do IO.println ("choice: " ++ s)
  for (s,n,l) in report.gapMessages do IO.println s!"gap ({n}): {s} [first: {l}]"
  for (s,n,l) in report.ubMessages.take 10 do IO.println s!"ub ({n}): {s} [first: {l}]"
  for s in report.fuelExamples do IO.println ("fuel: " ++ s)
  let elapsed := (← IO.monoMsNow)-start
  IO.println s!"{name}: replay elapsed {elapsed} ms"
  if report.disagree > 0 then
    throw (IO.userError s!"{name}: {report.disagree} calls disagree with Julia")

/-- The required kernel checks select the actual Julia-recorded case by label. -/
def checkLabel (w : World) (cases : List CallCase) (label : String) (fuel : Nat := 200000) : Bool :=
  match cases.find? (fun c => c.label == label) with
  | some c => agrees w fuel c
  | none => false

def recordedDifferent (cases : List CallCase) (first second : String) : Bool :=
  match cases.find? (fun c => c.label == first),cases.find? (fun c => c.label == second) with
  | some a,some b => match a.julia,b.julia with
    | .returned x,.returned y => !egal x y
    | _,_ => false
  | _,_ => false

end J2L.Checks
