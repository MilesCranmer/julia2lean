import Julia2Lean.Import.Execute

/-!
# The code that a proof runs

Julia does not fix the result of some code, such as a floating-point `@simd` loop. A method that runs
such code for some input is refused, and one that could only reach it is not (`translator/executed.jl`).

The theorems about a method go through every state of the interpreter on every path: each step is an
equation `run 1 s = t` that the kernel checked. So the statements that run are those at which the frames of
these states `s` stand. Reading them there does not depend on how the proof was found.
-/

namespace J2L.Import

open Lean Meta

structure Executed where
  constants : NameSet := {}
  seen : Std.HashSet Expr := {}
  /-- The name of a method and the number of its arguments. -/
  methods : Std.HashMap Nat (String × Nat) := {}
  /-- For each method and argument types: the statements. -/
  ran : Std.HashMap (Nat × String) (Std.HashSet Nat) := {}
  /-- The argument types with which each method starts. -/
  entered : Std.HashMap Nat (Std.HashSet String) := {}
  /-- The method and static parameters chosen for each call, and the answers of `<:`, `isa` and `===` about types. -/
  choices : Std.HashSet String := {}

namespace Executed

abbrev C := ReaderT Expr (StateRefT Executed MetaM)

def literal? (e : Expr) : C (Option Nat) := do
  if let some n := e.nat? <|> e.rawNatLit? then return some n
  if e.hasLooseBVars || e.hasFVar then return none
  return (← kw e).rawNatLit?

/-- `translator/executed.jl` reads this. -/
def unknown : String := "unknown"

def call (f : String) (args : List String) : String := s!"{f}({", ".intercalate args})"

mutual

partial def typeText (t : Expr) : C String := do
  let texts (ts : Expr) (text : Expr → C String) : C (List String) := do
    let some (_, ts) := ts.listLit? | return [unknown]
    ts.mapM text
  match t.getAppFnArgs with
  | (``JType.dt, #[n, ps]) =>
    let some n ← literal? n | return unknown
    return call "type" (toString n :: (← texts ps paramText))
  | (``JType.union, #[ts]) => return call "union" (← texts ts typeText)
  | (``JType.bottom, _) => return call "union" []
  | (``JType.var, #[id]) =>
    let some id ← literal? id | return unknown
    return call "variable" [toString id]
  | (``JType.unionAll, #[v, body]) =>
    let (``TVar.mk, #[id, name, lower, upper]) := v.getAppFnArgs | return unknown
    let some id ← literal? id | return unknown
    let some name ← literal? name | return unknown
    return call "forall" [toString id, toString name, ← typeText lower, ← typeText upper, ← typeText body]
  | (``JType.vararg, #[elt, count]) =>
    let (``Option.some, #[_, elt]) := elt.getAppFnArgs | return call "vararg" []
    let (``Option.some, #[_, count]) := count.getAppFnArgs | return call "vararg" [← typeText elt]
    return call "vararg" [← typeText elt, ← paramText count]
  | _ =>
    if t.hasLooseBVars || t.hasFVar then return unknown
    let t' ← kw t
    if t' == t then return unknown else typeText t'

partial def paramText (p : Expr) : C String := do
  match p.getAppFnArgs with
  | (``TParam.ty, #[t]) => typeText t
  | (``TParam.val, #[v]) => valueText v
  | _ =>
    if p.hasLooseBVars || p.hasFVar then return unknown
    let p' ← kw p
    if p' == p then return unknown else paramText p'

partial def valueText (v : Expr) : C String := do
  match v.getAppFnArgs with
  | (``Val.bits, #[t, n, b]) =>
    if b.hasLooseBVars || b.hasFVar then return unknown
    let some width ← literal? n | return unknown
    let some b ← literal? (mkApp2 (mkConst ``BitVec.toNat) n b) | return unknown
    return call "bits" [← typeText t, toString width, toString b]
  | (``Val.sym, #[id]) =>
    let some id ← literal? id | return unknown
    return call "symbol" [toString id]
  | (``Val.struct_, #[t, vs]) =>
    let some (_, vs) := vs.listLit? | return unknown
    return call "value" ((← typeText t) :: (← vs.mapM valueText))
  | (``Val.type_, #[t]) => typeText t
  | (``Val.module_, #[id]) =>
    let some id ← literal? id | return unknown
    return call "module_" [toString id]
  | _ => return unknown

end

def nth? (os : Expr) (n : Nat) : Option Expr :=
  match os.getAppFnArgs, n with
  | (``List.cons, #[_, o, _]), 0 => some o
  | (``List.cons, #[_, _, os]), n + 1 => nth? os n
  | _, _ => none

/-- The object at the address `a`, if the state says what the heap holds there. -/
partial def object? (heap a : Expr) : C (Option Expr) := do
  match heap.getAppFnArgs with
  | (``Array.mk, #[_, os]) | (``List.toArray, #[_, os]) =>
    return (← literal? a).bind (nth? os)
  | (``Array.set!, #[_, heap, b, o]) => if a == b then return some o else object? heap a
  | _ => return none

/-- The type of an argument, as dispatch sees it: a type `T` has the type `Type{T}`. -/
def argumentText (heap v : Expr) : C String := do
  let world := mkApp (mkConst ``World.wk) (← read)
  match v.getAppFnArgs with
  | (``Val.bits, #[t, _, _]) | (``Val.struct_, #[t, _]) => typeText t
  | (``Val.type_, #[t]) =>
    let some n ← literal? (mkApp (mkConst ``WellKnown.type_) world) | return unknown
    return call "type" [toString n, ← typeText t]
  | (``Val.builtin, #[.const (.str _ op) _]) => return call "typeof" [repr op |>.pretty]
  | (``Val.obj, #[a]) =>
    let some o ← object? heap a | return unknown
    let (``HeapObject.mk, #[t, _, _, _]) := o.getAppFnArgs | return unknown
    typeText t
  | (``Val.sym, _) => special ``WellKnown.symbol world
  | (``Val.str, _) => special ``WellKnown.string world
  | (``Val.svec, _) => special ``WellKnown.simpleVector world
  | (``Val.module_, _) => special ``WellKnown.module_ world
  | (``Val.tvar, _) => special ``WellKnown.typeVar world
  | (``Val.typeName, _) => special ``WellKnown.typeName world
  | _ => return unknown
where
  special (field : Name) (world : Expr) : C String := do
    let some n ← literal? (mkApp (mkConst field) world) | return unknown
    return call "type" [toString n]

/-- The name of method `m` and the number of its arguments. -/
def method (m : Nat) : C (String × Nat) := do
  if let some r := (← get).methods[m]? then return r
  let found ← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``World.methods) (← read), mkRawNatLit m]
  let some name ← evalString? (← mkAppM ``Option.map #[mkConst ``MethodDef.name, found]) | throwError "the proof runs an unknown method"
  let (``Option.some, #[_, nargs]) := (← kw (← mkAppM ``Option.map #[mkConst ``MethodDef.nargs, found])).getAppFnArgs | throwError "the proof runs an unknown method"
  let some nargs ← literal? nargs | throwError "the proof runs an unknown method"
  modify fun s => { s with methods := s.methods.insert m (name, nargs) }
  return (name, nargs)

def frame (heap fr : Expr) : C Unit := do
  let #[m, _, code, pc, _, slots, _, _, _] := fr.getAppArgs | throwError "cannot read a frame of the proof:{indentExpr fr}"
  -- The interpreter's own code for splatting and for `modifyfield!` is not Julia's.
  if code.isAppOf ``FrameCode.splat || code.isAppOf ``FrameCode.modify then return
  let some m ← literal? m | throwError "the proof does not say which method runs"
  let some pc ← literal? pc | throwError "the proof does not say which statement runs"
  let (_, nargs) ← method m
  let slots := trieEntries slots
  let types ← (List.range nargs).mapM fun i => match slots.lookup i with
    | some v => argumentText heap v
    | none => return unknown
  let types := s!"[{", ".intercalate types}]"
  modify fun s => { s with
    ran := s.ran.alter (m, types) fun pcs => some ((pcs.getD {}).insert pc)
    entered := if pc == 1 then s.entered.alter m fun ts => some ((ts.getD {}).insert types) else s.entered }

def confirm (line : String) : C Unit := modify fun s => { s with choices := s.choices.insert line }

/-- Static parameters. Julia leaves one undefined whose value it does not know. -/
def parametersText (params : List Expr) : C String := do
  let params ← params.mapM fun p => if p.isAppOf ``Val.tvar then pure "undefined" else valueText p
  return s!"[{", ".intercalate params}]"

/-- The choice `result` of a method for the argument types `types`. Julia confirms it (`translator/executed.jl`). -/
def choice (types result : Expr) : C Unit := do
  let (``Result.ok, #[_, found]) := result.getAppFnArgs | throwError "the proof does not say which method runs"
  let (``Option.some, #[_, pair]) := found.getAppFnArgs | throwError "the proof does not say which method runs"
  let (``Prod.mk, #[_, _, m, params]) := pair.getAppFnArgs | throwError "the proof does not say which method runs"
  let (some m, some (_, types), some (_, params)) := (← literal? m, types.listLit?, params.listLit?)
    | throwError "the proof does not say which method runs"
  confirm s!"choice\t{(← method m).1}\t[{", ".intercalate (← types.mapM typeText)}]\t{← parametersText params}"

/-- The step from `s` to `t` answers a question about types, or `invoke` chooses a method. Julia confirms these too. -/
def answered (s t : Expr) : C Unit := do
  let (``Control.call, #[f, args]) := s.getAppArgs[6]!.getAppFnArgs | return
  let (``Val.builtin, #[op]) := f.getAppFnArgs | return
  let some op := op.constName? | return
  unless [``Builtin.«<:», ``Builtin.isa, ``Builtin.typeassert, ``Builtin.«===», ``Builtin.invoke, ``Builtin.applicable].contains op do return
  let unknownStep {α} : C α := throwError "the proof does not say what `{op.getString!}` answers"
  let some (_, args) := args.listLit? | unknownStep
  let t := t.getAppArgs
  let heap := s.getAppArgs[2]!
  let answer (yes : Bool) (a b : Expr) : C Unit := do
    let (``Val.type_, #[b]) := b.getAppFnArgs | return
    let question ← match op, a.getAppFnArgs with
      | ``Builtin.«<:», (``Val.type_, #[a]) => pure s!"subtype\t{← typeText a}"
      | ``Builtin.«===», (``Val.type_, #[a]) => pure s!"same\t{← typeText a}"
      | ``Builtin.«<:», _ | ``Builtin.«===», _ => return
      | _, (``Val.type_, #[a]) => pure s!"isa\t{← typeText a}"
      | _, _ => pure s!"subtype\t{← argumentText heap a}"
    confirm s!"{question}\t{← typeText b}\t{yes}"
  match op, args, t[6]!.getAppFnArgs with
  | ``Builtin.invoke, f :: signature :: args, (``Control.running, _) =>
    let (``Val.type_, #[signature]) := signature.getAppFnArgs | unknownStep
    let (``JType.dt, #[_, ps]) := signature.getAppFnArgs | unknownStep
    let (``List.cons, #[_, frame, _]) := t[3]!.getAppFnArgs | unknownStep
    let (some (_, ps), some m) := (ps.listLit?, ← literal? frame.getAppArgs[0]!) | unknownStep
    let (``Array.mk, #[_, params]) := frame.getAppArgs[6]!.getAppFnArgs | unknownStep
    let some (_, params) := params.listLit? | unknownStep
    let f ← argumentText heap f
    let list (types : List String) : String := s!"[{", ".intercalate (f :: types)}]"
    confirm s!"invoke\t{(← method m).1}\t{list (← ps.mapM paramText)}\t{list (← args.mapM (argumentText heap))}\t{← parametersText params}"
  | ``Builtin.typeassert, [a, b], (``Control.returning, _) => answer true a b
  | ``Builtin.typeassert, [a, b], (``Control.unwinding, _) => answer false a b
  | ``Builtin.«<:», [a, b], (``Control.returning, #[v]) | ``Builtin.isa, [a, b], (``Control.returning, #[v])
  | ``Builtin.«===», [a, b], (``Control.returning, #[v]) =>
    if op == ``Builtin.«===» && !(a.isAppOf ``Val.type_ && b.isAppOf ``Val.type_) then return
    let (``Val.bits, #[_, _, v]) := v.getAppFnArgs | unknownStep
    let some v ← literal? (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 8) v) | unknownStep
    answer (v == 1) a b
  | ``Builtin.«<:», _, _ | ``Builtin.isa, _, _ | ``Builtin.«===», _, _ => return
  | _, _, _ => confirm s!"unconfirmed\t{op.getString!}"

/-- Find the steps in `e`. -/
partial def visit (e : Expr) : C Unit := do
  match e with
  | .bvar .. | .fvar .. | .sort .. | .lit .. | .mvar .. => return
  | .const c _ => modify fun s => { s with constants := s.constants.insert c }
  | _ =>
    if (← get).seen.contains e then return
    modify fun s => { s with seen := s.seen.insert e }
    if e.isAppOfArity ``run 2 then
      let #[k, s] := e.getAppArgs | return
      unless s.isAppOfArity ``State.mk 10 && (k.nat? <|> k.rawNatLit?) == some 1 do
        throwError "a step of the proof does not say which statement runs"
      return ← frames s.getAppArgs[2]! s.getAppArgs[3]!
    if let (``Eq, #[_, lhs, result]) := e.getAppFnArgs then
      if let (``mostSpecific, #[_, _, types]) := lhs.getAppFnArgs then return ← choice types result
      if lhs.isAppOfArity ``run 2 && result.isAppOfArity ``State.mk 10 && lhs.appArg!.isAppOfArity ``State.mk 10 then
        answered lhs.appArg! result
    match e with
    | .app f a => visit f; visit a
    | .lam _ t b _ | .forallE _ t b _ => visit t; visit b
    | .letE _ t v b _ => visit t; visit v; visit b
    | .mdata _ e | .proj _ _ e => visit e
    | _ => return
where
  frames (heap fs : Expr) : C Unit := do
    let (``List.cons, #[_, fr, rest]) := fs.getAppFnArgs | return
    let key := mkApp2 fr heap fr
    unless (← get).seen.contains key do
      modify fun s => { s with seen := s.seen.insert key }
      frame heap fr
    frames heap rest

/-- Find the steps in the theorems of this import that prove `roots`, themselves included. -/
partial def theorems (roots : List Name) : C Unit := do
  let env ← getEnv
  let here (c : Name) : Bool := match env.getModuleIdxFor? c with
    | none => true
    | some i => env.header.moduleNames[i]!.getRoot == env.mainModule.getRoot
  let rec go (todo : List Name) (done : NameSet) : C Unit := do
    let c :: todo := todo | return
    if done.contains c || !here c then return ← go todo done
    let some (.thmInfo info) := env.find? c | go todo (done.insert c)
    modify fun s => { s with constants := {} }
    visit info.type
    visit info.value
    go ((← get).constants.toList ++ todo) (done.insert c)
  go roots {}

/-- One line for each method and argument types: the name, the statements and the types. A statement
that runs after an argument's slot got a value of another type counts for every way to enter the method.
Then the lines of `choice`. -/
def lines : C (Array String) := do
  let s ← get
  let mut all := s.ran
  for ((m, types), pcs) in s.ran do
    let entered := s.entered[m]?.getD {}
    if entered.contains types then continue
    if entered.isEmpty then throwError "the proof runs `{(← method m).1}`, but does not say how it starts"
    all := all.erase (m, types)
    for types in entered do
      all := all.alter (m, types) fun old => some (pcs.fold (·.insert ·) (old.getD {}))
  let lines ← all.toArray.mapM fun ((m, types), pcs) => do
    return s!"{(← method m).1}\t{",".intercalate (pcs.toArray.qsort (· < ·) |>.toList.map toString)}\t{types}"
  return lines.qsort (· < ·) ++ s.choices.toArray.qsort (· < ·)

end Executed

/-- What the theorems that prove `roots` run in `world`, for `translator/executed.jl`. -/
def executedCode (world : Expr) (roots : List Name) : MetaM (Array String) :=
  ((Executed.theorems roots *> Executed.lines).run world).run' {}

/-- The bodies that this process found missing, in the same form as `executedCode`, without statements. -/
def missingCode (world : Expr) : MetaM (Array String) := do
  (← missingBodies.get).mapM fun m => do
    let types : Executed.C (List String) := do
      let some (heap, f, args) := m.call | return []
      let some (_, args) := args.listLit? | return []
      (f :: args).mapM (Executed.argumentText heap)
    return s!"{m.name}\t\t[{", ".intercalate (← (types.run world).run' {})}]"

end J2L.Import
