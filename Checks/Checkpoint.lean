import Lean.Elab.Command
import Lean.Elab.Deriving.ToExpr
import Lean.Meta.AppBuilder
import Checks.Report

/-!
# Kernel-checked replays split into checkpoints

`decide` on `checkLabel` evaluates a whole recorded call in one kernel check, and the
kernel keeps every intermediate term until that check ends, so memory grows with the
number of machine steps. `kernel_replay` splits the same proof into pieces:

1. Compiled code runs the call and records the machine state every `chunk` steps.
   These states are only proposals; nothing below trusts them.
2. For each piece, a theorem `run chunk Sₖ = Sₖ₊₁` is proved by `Eq.refl`, so the
   kernel itself runs those `chunk` steps and compares the result with `Sₖ₊₁`. Each
   piece is a separate declaration, and the kernel frees its memory in between.
3. `run_add` chains the pieces, `run_finished` covers the unused fuel, and
   `checkLabel_of_run` concludes `checkLabel world calls label = true`: the same
   statement `decide` would prove.

A state is written back as a Lean term with the world and configuration as
constants and each frame's body as `methodBody world id code`, the code `makeFrame`
or `iterateFrame` built.
-/

namespace J2L

theorem run_finished (n : Nat) (s : State) (o : Outcome) (h : s.control = .finished o) :
    run n s = s := by
  cases n <;> simp [run, h]

theorem run_add (a b : Nat) (s : State) : run (a + b) s = run b (run a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add]
    cases h : s.control with
    | finished o => simp [run, h, run_finished b s o h]
    | _ => simp [run, h, ih]

theorem checkLabel_of_run (w : World) (cases : List CallCase) (label : String) (c : CallCase)
    (s : State) (hfind : cases.find? (fun c => c.label == label) = some c)
    (hrun : runCall w (Config.forWorld w) 200000 c.f c.args = s)
    (hok : outcomeAgrees w s.outcome c.julia s.heap = true) :
    Checks.checkLabel w cases label = true := by
  simp only [Checks.checkLabel, hfind, agrees, hrun, hok]

/-- The body of a frame of method `id` whose code comes from `code`. -/
def methodBody (w : World) (id : Nat) (code : FrameCode) : CodeInfo :=
  (frameCode w id code).getD default

open Lean

deriving instance ToExpr for Builtin
deriving instance ToExpr for JType, TParam, TVar, Val
deriving instance ToExpr for FrameCode
deriving instance ToExpr for IdMap
deriving instance ToExpr for Outcome
deriving instance ToExpr for Layout
deriving instance ToExpr for Cells
deriving instance ToExpr for ElementStorage
deriving instance ToExpr for MemoryData
deriving instance ToExpr for HeapObject
deriving instance ToExpr for Handler
deriving instance ToExpr for Control
deriving instance ToExpr for JuliaResult
deriving instance ToExpr for CallCase

/-- Expressions already built for runtime objects, keyed by the object's address.
Consecutive states share most of their frames (`IdMap` updates copy only one
path), so sharing the expressions keeps every state's term about as small in
memory as the runtime state itself. The keys are valid only while every
converted state stays alive. -/
structure Memo where
  types : Std.HashMap USize Expr := {}
  vals : Std.HashMap USize Expr := {}
  maps : Std.HashMap USize Expr := {}

abbrev MemoM := StateM Memo

private def listE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

private def optionE (ty : Expr) : Option Expr → Expr
  | some x => mkApp2 (mkConst ``Option.some [0]) ty x
  | none => mkApp (mkConst ``Option.none [0]) ty

unsafe def typeE (t : JType) : MemoM Expr := do
  let key := ptrAddrUnsafe t
  if let some e := (← get).types[key]? then return e
  let e := toExpr t
  modify fun m => { m with types := m.types.insert key e }
  return e

unsafe def valE (v : Val) : MemoM Expr := do
  let key := ptrAddrUnsafe v
  if let some e := (← get).vals[key]? then return e
  let e ← match v with
    | .bits t n b => pure (mkApp3 (mkConst ``Val.bits) (← typeE t) (toExpr n) (toExpr b))
    | .struct_ t fs => pure (mkApp2 (mkConst ``Val.struct_) (← typeE t) (listE (mkConst ``Val) (← fs.mapM valE)))
    | .type_ t => pure (mkApp (mkConst ``Val.type_) (← typeE t))
    | v => pure (toExpr v)
  modify fun m => { m with vals := m.vals.insert key e }
  return e

unsafe def mapE (t : IdMap Val) : MemoM Expr := do
  let key := ptrAddrUnsafe t
  if let some e := (← get).maps[key]? then return e
  let e ← match t with
    | .empty => pure (mkApp (mkConst ``IdMap.empty) (mkConst ``Val))
    | .node h z o => do
      let h ← match h with | some v => some <$> valE v | none => pure none
      pure (mkApp4 (mkConst ``IdMap.node) (mkConst ``Val) (optionE (mkConst ``Val) h) (← mapE z) (← mapE o))
  modify fun m => { m with maps := m.maps.insert key e }
  return e

unsafe def frameE (w : Expr) (fr : Frame) : MemoM Expr := do
  pure (mkAppN (mkConst ``Frame.mk) #[toExpr fr.method, mkApp3 (mkConst ``methodBody) w (toExpr fr.method) (toExpr fr.code),
    toExpr fr.code, toExpr fr.pc, ← mapE fr.ssa, ← mapE fr.slots,
    mkApp2 (mkConst ``List.toArray [0]) (mkConst ``Val) (listE (mkConst ``Val) (← fr.staticParams.toList.mapM valE)),
    toExpr fr.handlers, toExpr fr.resultSlot])

unsafe def stateE (w cfg : Expr) (s : State) : MemoM Expr := do
  pure (mkAppN (mkConst ``State.mk) #[w, cfg, toExpr s.heap,
    listE (mkConst ``Frame) (← s.frames.mapM (frameE w)), toExpr s.exceptions,
    ← valE s.scope, toExpr s.control, toExpr s.muladdSites, toExpr s.nextTVar, toExpr s.bindings])

open Elab Command Meta

/-- `kernel_replay thm world calls "label" chunk` proves
`thm : Checks.checkLabel world calls "label" = true` in pieces of `chunk` machine steps. -/
syntax (name := kernelReplay) "kernel_replay " ident ident ident str num : command

/-- Lean's frontend holds a command's stdout and stderr until the command ends, so live
progress goes to the file named by `J2L_PROGRESS_LOG`, if set: a run stopped for
memory still shows how far it got. -/
private def progress (msg : String) : IO Unit := do
  let some path ← IO.getEnv "J2L_PROGRESS_LOG" | return
  IO.FS.withFile path .append fun h => do
    h.putStrLn msg
    h.flush

/-- Kernel-check synchronously, so a piece's memory is freed before the next starts
and the logged times are the kernel's. -/
private def addTheorem (name : Name) (type value : Expr) : MetaM Unit :=
  withTheReader Core.Context (fun ctx => { ctx with options := Elab.async.set ctx.options false }) do
    addDecl (.thmDecl { name, levelParams := [], type, value })

@[command_elab kernelReplay] unsafe def elabKernelReplay : CommandElab := fun stx => do
  let `(kernel_replay $thm $wId $cId $lbl $n) := stx | throwUnsupportedSyntax
  progress s!"kernel_replay {thm.getId}: start"
  let wName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo wId
  let cName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo cId
  let label := lbl.getString
  let chunk := n.getNat
  let fuel := 200000
  let base := (← getCurrNamespace) ++ thm.getId
  let env ← getEnv
  let w ← IO.ofExcept <| env.evalConst World (← getOptions) wName
  let calls ← IO.ofExcept <| env.evalConst (List CallCase) (← getOptions) cName
  let some c := calls.find? (fun c => c.label == label) | throwError "no recorded call {label}"
  let cfg := Config.forWorld w
  let s0 : State := startState w cfg c.f c.args
  progress s!"{label}: world and call loaded"
  let mut states := #[s0]
  let mut s := s0
  while !(s.control matches .finished _) && states.size * chunk ≤ fuel do
    s := run chunk s
    states := states.push s
    if states.size % 50 == 0 then progress s!"{label}: computing piece {states.size}"
  let .finished outcome := s.control | throwError "{label}: not finished within {fuel} steps"
  progress s!"{label}: {states.size - 1} pieces computed"
  let wE := mkConst wName
  let cfgE := mkApp (mkConst ``Config.forWorld) wE
  let stE := ((states.mapM (stateE wE cfgE)).run {}).1
  progress s!"{label}: states converted to terms"
  let runE (k : Nat) (st : Expr) := mkApp2 (mkConst ``run) (toExpr k) st
  let pieces := states.size - 1
  liftTermElabM do
    -- `upto k : run (chunk * k) S₀ = Sₖ`
    addTheorem (base ++ `upto0) (← mkEq (runE 0 stE[0]!) stE[0]!) (← mkEqRefl stE[0]!)
    for k in [0:pieces] do
      -- Each piece gets the full `maxHeartbeats` budget, as if it were its own command.
      withCurrHeartbeats do
        let started ← IO.monoMsNow
        let piece := base ++ Name.mkSimple s!"piece{k}"
        addTheorem piece (← mkEq (runE chunk stE[k]!) stE[k+1]!) (← mkEqRefl stE[k+1]!)
        let before := base ++ Name.mkSimple s!"upto{k}"
        let split := mkAppN (mkConst ``run_add) #[toExpr (chunk * k), toExpr chunk, stE[0]!]
        let step ← mkCongrArg (← mkAppM ``run #[toExpr chunk]) (mkConst before)
        let value ← mkEqTrans split (← mkEqTrans step (mkConst piece))
        addTheorem (base ++ Name.mkSimple s!"upto{k+1}")
          (← mkEq (runE (chunk * (k+1)) stE[0]!) stE[k+1]!) value
        progress s!"{label}: piece {k} (steps {chunk * k} to {chunk * (k+1)}) checked in {(← IO.monoMsNow) - started} ms"
    withCurrHeartbeats do
      let last := stE[pieces]!
      let used := chunk * pieces
      let finished ← mkEqRefl (mkApp (mkConst ``State.control) last)
      let rest := mkAppN (mkConst ``run_finished)
        #[toExpr (fuel - used), last, toExpr outcome, finished]
      let total ← mkEqTrans (mkAppN (mkConst ``run_add) #[toExpr used, toExpr (fuel - used), stE[0]!])
        (← mkEqTrans (← mkCongrArg (← mkAppM ``run #[toExpr (fuel - used)])
          (mkConst (base ++ Name.mkSimple s!"upto{pieces}"))) rest)
      let cE := toExpr c
      let calls := mkConst cName
      let hfind ← mkEqRefl (← mkAppM ``Option.some #[cE])
      let hok ← mkEqRefl (toExpr true)
      let value := mkAppN (mkConst ``checkLabel_of_run)
        #[wE, calls, toExpr label, cE, last, hfind, total, hok]
      let type ← mkEq (mkApp4 (mkConst ``Checks.checkLabel) wE calls (toExpr label) (toExpr fuel)) (toExpr true)
      addTheorem base type value
  logInfo m!"{label}: {pieces} pieces of {chunk} steps; outcome {repr outcome}"

end J2L
