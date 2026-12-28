import Lean.Elab.Tactic.BVDecide
import Std.Tactic.BVDecide
import Julia2Lean.Import.Files
import Julia2Lean.Import.Method

/-!
# `refute`: find an input that breaks a law

On a goal `¬∀ a b ..., P`, `refute` finds values that make `P` false, and proves the goal. On
a goal `P` about the variables `a b ...` it only reports the values: the law is false.

It tries extreme and small values and the constants of the law, then asks the SAT solver
behind `bv_decide`. The proof only uses the kernel's evaluation of `P` at the values found.
Then real Julia runs the imported functions that the law mentions on these values.
-/

namespace J2L.Refute

open Lean Meta Elab Tactic
open Lean.Meta.Tactic.BVDecide

def width? (ty : Expr) : Option (Nat × Name × Bool) := do
  let .const n _ := ty | none
  if n == ``Bool then return (1, n, false)
  let p ← Import.prims.find? (·.type == n)
  return (p.width, n, p.signed)

/-- The number with the given bits. -/
def number (signed : Bool) (width bits : Nat) : Int :=
  if signed && bits ≥ 2 ^ (width - 1) then (bits : Int) - 2 ^ width else bits

/-- The value with the given bits, as a numeral. -/
def ofBits (ty : Expr) (bits : Nat) : MetaM Expr := do
  let some (w, n, signed) := width? ty | throwError "refute: unsupported type {ty}"
  if n == ``Bool then return toExpr (bits == 1)
  let k := number signed w bits
  if k < 0 then mkAppM ``Neg.neg #[← mkNumeral ty k.natAbs] else mkNumeral ty k.natAbs

/-- The numerals in `e`. -/
def constants (e : Expr) : List Nat :=
  ((e.foldlM (m := StateM (List Nat)) (init := ()) fun _ e => do
    if let some n := e.rawNatLit? then modify (n :: ·)).run []).2.eraseDups

def samples (ty : Expr) (constants : List Nat) (count : Nat) : MetaM (List Expr) := do
  let some (w, _) := width? ty | throwError "refute: unsupported type {ty}"
  if w == 1 then return ← [0, 1].mapM (ofBits ty)
  let h := 2 ^ (w - 1)
  let near := constants.flatMap fun c => [c, c + 1, c - 1, 2 ^ w - c]
  let all := ([0, 1, 2 ^ w - 1, h - 1, h, 2, 3] ++ near ++ [h / 2, h / 2 + 1, h - 2, h + 1] ++ List.range 200).filter (· < 2 ^ w) |>.eraseDups
  (all.take count).mapM (ofBits ty)

/-- `call`, an imported function on numerals whose body is a loop: its value `some v`, if the
loop ends soon, with a proof of `call = some v`. -/
partial def loopValue? (call : Expr) : MetaM (Option (Expr × Expr)) := do
  let some e ← unfoldDefinition? call | return none
  let rec go (e : Expr) : MetaM (Option (Expr × Expr)) := do
    match e.getAppFnArgs with
    | (``ite, #[_, _, inst, a, b]) =>
      let .ok d := Kernel.whnf (← getEnv) (← getLCtx) inst | return none
      if d.isAppOf ``Decidable.isTrue then go a else if d.isAppOf ``Decidable.isFalse then go b else return none
    | (``whileLoop, #[X, R, step, x]) =>
      for n in [20, 200, 2000] do
        let run := mkAppN (mkConst ``whileLoopUpTo) #[X, R, step, mkRawNatLit n, x]
        let .ok v := Kernel.whnf (← getEnv) (← getLCtx) run | return none
        let (``Option.some, #[_, r]) := v.getAppFnArgs | continue
        let r ← literal R r
        let v := mkApp2 (mkConst ``Option.some [0]) R r
        let h := mkAppN (mkConst ``whileLoop_eq) #[X, R, step, x, r, mkRawNatLit n, ← mkEqRefl v]
        return some (v, mkApp2 (mkConst ``id [0]) (← mkEq call v) h)
      return none
    | _ => return none
  go e.headBeta
where
  /-- A computed number as a numeral. -/
  literal (ty r : Expr) : MetaM Expr := do
    let some (w, n, _) := width? ty | return r
    if w == 1 then return r
    let .ok bits := Kernel.whnf (← getEnv) (← getLCtx) (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) (mkApp (mkConst (n ++ `toBitVec)) r)) | return r
    let some k := bits.rawNatLit? | return r
    ofBits ty k

/-- The calls of imported functions in `e` whose arguments have no variables, innermost first. -/
def importedCalls (e : Expr) : MetaM (Array (Expr × JuliaMethod)) := do
  let methods := juliaMethods.getState (← getEnv)
  let rec go (e : Expr) (found : Array (Expr × JuliaMethod)) : Array (Expr × JuliaMethod) :=
    let found := match e with
      | .app f a => go a (go f found)
      | .lam _ d b _ | .forallE _ d b _ => go b (go d found)
      | .mdata _ b | .proj _ _ b => go b found
      | _ => found
    match e.getAppFn with
    | .const c _ => match methods.find? c with
      | some m => if !e.hasLooseBVars && !e.hasFVar && !found.any (·.1 == e) then found.push (e, m) else found
      | none => found
    | _ => found
  -- A function without all its arguments is not a call.
  (go e #[]).filterM fun (e, _) => return !(← whnf (← inferType e)).isForall

/-- Is `body` false at `vs`, by evaluation? If so, a proof. -/
def disprove? (body : Expr) (vs : Array Expr) : MetaM (Option Expr) := do
  let p := body.instantiateRev vs
  -- Loops do not compute in the kernel: put their values in first.
  let mut q := p
  let mut h ← mkEqRefl p
  for (call, _) in ← importedCalls p do
    let some (v, hv) ← loopValue? call | continue
    let motive ← withLocalDeclD `x (← inferType call) fun x => do
      mkLambdaFVars #[x] (q.replace fun e => if e == call then some x else none)
    h ← mkEqTrans h (← mkCongrArg motive hv)
    q := motive.beta #[v]
  let some inst ← synthInstance? (mkApp (mkConst ``Decidable) q) | return none
  let .ok v := Kernel.whnf (← getEnv) (← getLCtx) (mkApp2 (mkConst ``Decidable.decide) q inst) | return none
  unless v.isConstOf ``Bool.false do return none
  let no := mkApp3 (mkConst ``of_decide_eq_false) q inst (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))
  return some (← mkEqMPR (← mkCongrArg (mkConst ``Not) h) no)

partial def bySamples (tys : List (List Expr)) (body : Expr) (vs : Array Expr) : MetaM (Option (Array Expr × Expr)) := do
  match tys with
  | [] => return (← disprove? body vs).map (vs, ·)
  | values :: tys =>
    for v in values do
      if let some r ← bySamples tys body (vs.push v) then return some r
    return none

/-- `e` with the definitions of the imported functions in it. -/
partial def unfoldImported (e : Expr) : MetaM Expr := do
  let methods := juliaMethods.getState (← getEnv)
  let env ← getEnv
  return e.replace fun e => match e with
    | .const c _ => if methods.contains c then (env.find? c).bind (·.value?) else none
    | _ => none

def bySolver (tys : Array Expr) (body : Expr) : TermElabM (Option (Array Expr × Expr)) := do
  let decls := tys.mapIdx fun i ty => (Name.mkSimple s!"x{i}", ty)
  let unfolded ← Core.betaReduce (← unfoldImported body)
  let found ← withLocalDeclsDND decls fun xs => do
    let g ← mkFreshExprMVar (unfolded.instantiateRev xs)
    IO.FS.withTempFile fun _ lrat => do
      let ctx ← TacticContext.new lrat {}
      let params ← Grind.mkDefaultParams {}
      match ← Grind.GrindM.run (params := params) <| bvDecide' (.mvarIdTarget g.mvarId!) ctx with
      | .ok _ => return none
      | .error ce =>
        return some (← xs.mapM fun x => do
          let bits := ce.equations.findSome? fun (e, v) => if e.containsFVar x.fvarId! then some v.bv.toNat else none
          ofBits (← inferType x) (bits.getD 0))
  let some vs := found | return none
  return (← disprove? body vs).map (vs, ·)

/-! ## Asking Julia -/

/-- A numeral as Julia code of the same type. -/
def juliaNumber (ty v : Expr) : MetaM (Option String) := do
  let some (w, n, signed) := width? ty | return none
  if n == ``Bool then
    let .ok v := Kernel.whnf (← getEnv) (← getLCtx) v | return none
    return some (if v.isConstOf ``Bool.true then "true" else "false")
  let .ok bits := Kernel.whnf (← getEnv) (← getLCtx) (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) (mkApp (mkConst (n ++ `toBitVec)) v)) | return none
  let some bits := bits.rawNatLit? | return none
  let k := number signed w bits
  if n == ``Int64 then return some (if k == -2 ^ 63 then "typemin(Int64)" else toString k)
  return some s!"{n}({k})"

/-- How long Julia may take for the calls of a counterexample, in seconds. -/
def patience : Nat := 20

/-- What Julia says about each call of an imported function in `p`: a line of text. -/
unsafe def askJulia (p : Expr) : TermElabM (Array MessageData) := do
  let mut lines := #[]
  for (e, m) in ← importedCalls p do
    let arguments ← e.getAppArgs.toList.mapM fun a => do juliaNumber (← inferType a) a
    let some arguments := arguments.mapM id | do
      lines := lines.push m!"could not run `{m.call}` in Julia: an argument did not reduce to a number or Boolean"
      continue
    let call := s!"{m.call}({", ".intercalate arguments})"
    let inLean ← do
      let some value := (← getConstInfo m.name).value? | continue
      evalExpr String (mkConst ``String) (← mkAppM ``JuliaText.text #[(Import.limitLoops (← getEnv) (mkRawNatLit 1000000) value).beta e.getAppArgs])
    let folder := (← findOLean m.module).parent.getD "."
    let original ← IO.FS.readFile (folder / "path")
    let source := folder / "source" / (System.FilePath.mk original).fileName.getD "source.jl"
    let (cmd, args) ← Import.juliaCommand
    let translator ← Import.translatorFolder
    let args := args ++ #["--startup-file=no", (translator / "import.jl").toString, "--call", source.toString, original, call]
    let done ← try Import.runJobs #[{ name := `julia, needs := #[], start := Import.spawn cmd args }] 1 patience IO.checkCanceled
      catch _ => pure {}
    let line := match done.find? `julia with
      | some (some f) =>
        if f.exitCode == 0 then f.stdout.trimAscii.toString else ""
      | some none => "does not end"
      | none => ""
    if line.isEmpty then lines := lines.push m!"{said call inLean} (computed in Lean, because Julia could not run)"
    else if line == inLean then lines := lines.push m!"{said call line}"
    else throwError "{m.name} disagrees with Julia: {said call line} in Julia, and {said call inLean} in Lean"
  return lines
where
  said (call result : String) : String :=
    if result == "does not end" then s!"{call} does not end within {patience} seconds"
    else if result.startsWith "throws" then s!"{call} {result}" else s!"{call} = {result}"

/-- The leading variables of `e` with a number type, and the rest. -/
partial def peel (e : Expr) (vars : Array (Name × Expr)) : Array (Name × Expr) × Expr :=
  match e with
  | .forallE n ty b _ => if (width? ty).isSome then peel b (vars.push (n, ty)) else (vars, e)
  | _ => (vars, e)

syntax (name := refute) "refute" : tactic

@[tactic refute] unsafe def evalRefute : Tactic := fun _ => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let negated := target.not?
  -- A law about the variables of the context is the same as one for all their values.
  let all ← match negated with
    | some all => pure all
    | none => do
      let hyps ← (← getLCtx).foldlM (init := #[]) fun hs d => return if d.isImplementationDetail then hs else hs.push d.toExpr
      instantiateMVars (← mkForallFVars hyps target)
  let (vars, body) := peel (← zetaReduce all) #[]
  if vars.isEmpty then throwError "refute: the goal is not a law about integers or Booleans"
  let count := match vars.size with | 1 => 300 | 2 => 40 | 3 => 12 | 4 => 6 | _ => 3
  let numerals := constants (← unfoldImported body)
  let values ← vars.toList.mapM fun (_, ty) => samples ty numerals count
  let found ← match ← bySamples values body #[] with
    | some r => pure (some r)
    | none => try bySolver (vars.map (·.2)) body catch _ =>
      throwError "refute: small and extreme values satisfy this law, and the SAT solver cannot decide it"
  let some (vs, h) := found | throwError "refute: small and extreme values satisfy this law, and the SAT solver finds no counterexample"
  let inputs := MessageData.joinSep ((vars.zip vs).toList.map fun ((n, _), v) => m!"{n.eraseMacroScopes} = {v}") ", "
  let calls ← askJulia (body.instantiateRev vs)
  let report := m!"{inputs}{MessageData.joinSep (calls.toList.map fun c => m!"\n{c}") ""}"
  unless negated.isSome do throwError "this law is false: {report}"
  logInfo m!"counterexample: {report}"
  goal.assign (← withLocalDeclD `h all fun x => do mkLambdaFVars #[x] (mkApp h (mkAppN x vs)))
  replaceMainGoal []

end J2L.Refute
