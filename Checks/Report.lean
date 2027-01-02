import Julia2Lean.Runtime.Show

namespace J2L.Checks

structure Report where
  agree : Nat := 0
  disagree : Nat := 0
  /-- Calls that match Julia under some choices the runtime leaves open. -/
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

/-- The sites of the `muladd`s that a call runs, each once, in the order of their first run. -/
def muladdSites (w : World) (cfg : Config) (fuel : Nat) (f : Val) (args : List Val) : List (List (Nat × Nat)) :=
  go fuel (startState w cfg f args) []
where
  go : Nat → State → List (List (Nat × Nat)) → List (List (Nat × Nat))
    | 0, _, sites => sites.reverse
    | fuel + 1, s, sites => match s.control with
      | .finished _ => sites.reverse
      | .call (.builtin .muladd_float) _ => go fuel (step s) (if sites.contains s.site then sites else s.site :: sites)
      | _ => go fuel (step s) sites

/-- The `muladd` site a frame stack names: the frame calling `Base.muladd`. -/
def siteLabel (w : World) (site : List (Nat × Nat)) : String :=
  match site.drop 1 with
  | (m, pc) :: _ => ((w.methods[m]?).map (·.name)).getD "?" ++ " statement " ++ toString pc
  | [] => "?"

/-- The sets of at most two of `xs`, single ones first. -/
def smallSubsets (xs : List α) : List (List α) :=
  xs.map ([·]) ++ (xs.zipIdx.flatMap fun (x, i) => (xs.drop (i+1)).map ([x, ·]))

/-- Replays read zero from memory that nothing has written. -/
def replayConfig (w : World) : Config := { Config.forWorld w with uninitializedByte := some fun _ _ => 0 }

/-- Whether the value a call returns depends on memory it read before anything wrote
it, which Julia leaves uninitialized (`Config.uninitializedByte`): rerun with every such
byte `0xff` instead of zero, it returns a different value, of the type Julia's returned
value has. -/
def readsNeverWritten (w : World) (c : CallCase) (s t : State) : Bool :=
  match s.outcome, t.outcome, c.julia with
  | .returned u, .returned v, .returned j =>
    (canonicalVal w s.heap s.config u).map (showValue 64 w) !=
      (canonicalVal w t.heap t.config v).map (showValue 64 w) &&
    match typeOf w s.heap u, typeOf w t.heap v, typeOf w s.heap j with
    | .ok a, .ok b, .ok tj => typeEgal [] a tj && typeEgal [] b tj
    | _, _, _ => false
  | _, _, _ => false

private inductive Verdict where
  | agree
  | choice (detail : String)
  | disagree (detail : String)
  | gap (message : String)
  | ub (message : String)
  | fuel

/-- An unmatched sample cannot rule out Julia's actual address layout. Keep the
first incomplete run, but check the remaining seeds for undefined behavior. -/
private def sampleAddresses (w : World) (fuel : Nat) (c : CallCase) : Verdict := Id.run do
  let seeds : List Nat := [0, 1, 42, 123, 0x1234, 0x5555, 0xfffe, 0x9e37]
  let mut count := 0
  let mut incomplete : Option Verdict := none
  for seed in seeds do
    let cfg := { replayConfig w with addressChoice := some seed }
    let t := runCall w cfg fuel c.f c.args
    match t.outcome with
    | .ub msg => return .ub s!"address seed {seed}: {msg}"
    | .gap msg => if incomplete.isNone then incomplete := some (.gap msg)
    | .outOfFuel => if incomplete.isNone then incomplete := some .fuel
    | out => if outcomeAgrees w out c.julia t.heap cfg then count := count + 1
  if let some result := incomplete then return result
  if count == seeds.length then return .agree
  if count == 0 then return .gap addressChoiceGap
  return .choice s!"{c.label}: Julia {expectedString w c.julia}; agrees with {count} of {seeds.length} sampled address layouts"

private def verdict (w : World) (fuel : Nat) (c : CallCase) : Verdict := Id.run do
  let s := runCall w (replayConfig w) fuel c.f c.args
  match s.outcome with
  | .gap msg => return if msg == addressChoiceGap then sampleAddresses w fuel c else .gap msg
  | .ub msg => return .ub msg
  | .outOfFuel => return .fuel
  | out => if outcomeAgrees w out c.julia s.heap s.config then return .agree
  let shown := c.label ++ ": " ++ showOutcome w (match s.outcome with
    | .returned v => match canonicalVal w s.heap s.config v with
      | some x => .returned x
      | none => .gap unwrittenGap
    | o => o) ++ "; Julia " ++ expectedString w c.julia
  let choice (reason : String) := Verdict.choice (shown ++ "; agrees with " ++ reason)
  if outcomeAgreesUpToNaN w s.outcome c.julia s.heap s.config then return choice "NaN sign and payload"
  let cfg := { s.config with uninitializedByte := some fun _ _ => 0xff }
  let t := runCall w cfg fuel c.f c.args
  if let .ub msg := t.outcome then return .ub s!"never-written bytes set to 0xff: {msg}"
  if readsNeverWritten w c s t then return choice "never-written memory, which Julia leaves uninitialized"
  let sites := if s.choiceCount.calls == 0 then [] else muladdSites w (replayConfig w) fuel c.f c.args
  for unfused in (smallSubsets sites).take 200 do
    let cfg := { s.config with fusedMuladd := some fun _ site => !unfused.contains site }
    let t := runCall w cfg fuel c.f c.args
    let reason := "muladd unfused at " ++ " and ".intercalate (unfused.map (siteLabel w))
    if let .ub msg := t.outcome then return .ub s!"{reason}: {msg}"
    if outcomeAgrees w t.outcome c.julia t.heap cfg then return choice reason
    if outcomeAgreesUpToNaN w t.outcome c.julia t.heap cfg then return choice (reason ++ ", NaN sign and payload")
  return .disagree shown

def replayOne (w : World) (fuel : Nat) (r : Report) (c : CallCase) : Report :=
  let (r, kind) := match verdict w fuel c with
    | .gap s => ({ r with gap := r.gap+1, gapMessages := incrementExample r.gapMessages s c.label }, "gap")
    | .ub s => ({ r with ub := r.ub+1, ubMessages := incrementExample r.ubMessages s c.label }, "ub")
    | .fuel => ({ r with fuel := r.fuel+1, fuelExamples := (r.fuelExamples ++ [c.label]).take 10 }, "fuel")
    | .agree => ({ r with agree := r.agree+1 }, "agree")
    | .choice shown =>
      ({ r with choice := r.choice+1, choiceExamples := (r.choiceExamples ++ [shown]).take 10 }, "choice")
    | .disagree shown =>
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
  if report.ub > 0 then
    throw (IO.userError s!"{name}: {report.ub} calls reached undefined behavior")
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
