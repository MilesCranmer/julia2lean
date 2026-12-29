import Julia2Lean.Import.View

/-!
# Declaring a tree view

`julia_view` defines the inductive type before a Julia file has been translated. Each
`julia_layout` then uses the field order and type numbers of one translated world to
interpret the same declaration as a heap predicate.
-/

namespace J2L.Import
open Lean Elab Command

/-- Each missing component is an independent wildcard. -/
structure ViewSlot where
  ctor : Option Name
  flag : Option Bool
  child : Option Name
  deriving Inhabited

inductive ViewField where
  | wildcard
  | byte (n : Nat)
  | flag (b : Bool)
  | arg (x : Name)
  | children (slots : Array ViewSlot)
  deriving Inhabited

structure ViewCase where
  name : Name
  args : Array (Name × Name)
  fields : Array (Name × ViewField)
  deriving Inhabited

structure ViewSpec where
  type : Name
  module : Name
  toml : String
  cases : Array ViewCase
  deriving Inhabited

initialize viewSpecs : SimplePersistentEnvExtension ViewSpec (NameMap ViewSpec) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m x => m.insert x.type x
    addImportedFn := fun xss => xss.foldl (init := {}) fun m xs => xs.foldl (init := m) fun m x => m.insert x.type x }

namespace ViewSyntax

syntax viewArg := "(" ident+ " : " ident ")"
syntax viewSlot := "_" <|> (ident "(" term,* ")")
syntax viewValue := "_" <|> num <|> ident <|> ("(" viewSlot,* ")")
syntax viewField := ident " = " viewValue
syntax viewCase := "| " rawIdent viewArg* " => " viewField,+
syntax (name := declareView) (docComment)? "julia_view " ident " for " str " where " viewCase+ : command

private def simpleName (id : Ident) : CommandElabM Name := do
  let n := id.getId
  let s := n.toString
  unless n.isAtomic && s != "_" && s.toList.all (fun c => c.isAlphanum || c == '_') do
    throwErrorAt id "expected a simple name"
  return n

private def parseSlot (slot : TSyntax ``viewSlot) : CommandElabM ViewSlot := do
  if let `(viewSlot| _) := slot then return ⟨none, none, none⟩
  let `(viewSlot| $ty:ident($args,*)) := slot | throwUnsupportedSyntax
  let ctor ← simpleName ty
  let #[flag, child] := args.getElems |
    throwErrorAt slot "{ctor} expects two arguments: a Boolean flag and a child or self; either can be `_`"
  let flag ← match flag with
    | `(_) => pure none
    | `($b:ident) => do
      unless b.getId == `true || b.getId == `false do throwErrorAt b "expected true, false or `_` in {ctor}"
      pure (some (b.getId == `true))
    | _ => throwErrorAt flag "expected true, false or `_` in {ctor}"
  let child ← match child with
    | `(_) => pure none
    | `($x:ident) => some <$> simpleName x
    | _ => throwErrorAt child "expected a child, self or `_` in {ctor}"
  if let (some b, some x) := (flag, child) then
    unless b == (x == `self) do throwErrorAt slot "expected {ctor}(false, child) or {ctor}(true, self)"
  return { ctor := some ctor, flag, child }

private def parseField (stx : TSyntax ``viewValue) : CommandElabM ViewField := do
  match stx with
  | `(viewValue| _) => return .wildcard
  | `(viewValue| $n:num) =>
    unless n.getNat < 256 do throwErrorAt n "field literal out of range for UInt8"
    return .byte n.getNat
  | `(viewValue| $x:ident) =>
    match ← simpleName x with
    | `true => return .flag true
    | `false => return .flag false
    | n => return .arg n
  | `(viewValue| ($slots:viewSlot,*)) =>
    unless slots.getElems.size ∈ [1, 2] do throwErrorAt stx "expected one or two child slots"
    return .children (← slots.getElems.mapM parseSlot)
  | _ => throwUnsupportedSyntax

private def parseCase (tree : Name) (stx : TSyntax ``viewCase) : CommandElabM ViewCase := do
  let `(viewCase| | $ctor:ident $bs:viewArg* => $fs:viewField,*) := stx | throwUnsupportedSyntax
  let name ← simpleName ctor
  let mut args : Array (Name × Name) := #[]
  for b in bs do
    let `(viewArg| ($[$ids:ident]* : $ty:ident)) := b | throwUnsupportedSyntax
    let t := ty.getId
    unless t == tree || t == ``Bool || t == ``Float || t == ``Float32 || prims.any (·.type == t) do
      throwErrorAt ty "expected `{tree}` or a supported Julia primitive type"
    for id in ids do
      let x ← simpleName id
      if [tree, `self, `true, `false].contains x || args.any (·.1 == x) then
        throwErrorAt id "reserved or repeated argument `{x}`"
      args := args.push (x, t)
  let arity := args.countP (·.2 == tree)
  if arity > 2 then throwErrorAt stx "at most two children are supported"
  let mut fields : Array (Name × ViewField) := #[]
  let mut used : Array Name := #[]
  for f in fs.getElems do
    let `(viewField| $id:ident = $rhs:viewValue) := f | throwUnsupportedSyntax
    let key ← simpleName id
    if fields.any (·.1 == key) then throwErrorAt id "repeated field `{key}`"
    let value ← parseField rhs
    if let .children slots := value then
      if slots.size < arity then throwErrorAt rhs "expected {arity} slots for the children of `{name}`"
    fields := fields.push (key, value)
    let refs : Array (Name × Bool) := match value with
      | .arg x => #[(x, false)]
      | .children slots => slots.filterMap fun slot => do
        let x ← slot.child
        if x == `self then none else some (x, true)
      | _ => #[]
    for (x, child) in refs do
      let some (_, t) := args.find? (·.1 == x) | throwErrorAt f "unbound argument `{x}`"
      if used.contains x then throwErrorAt f "repeated use of argument `{x}`"
      if child != (t == tree) then throwErrorAt f "a child must be a `{tree}` argument in a child slot"
      used := used.push x
  for (x, _) in args do
    unless used.contains x do throwErrorAt stx "argument `{x}` is missing from the fields of `{name}`"
  return { name, args, fields }

private def disjoint (a b : ViewCase) : Bool := a.fields.any fun (k, v) =>
  b.fields.any fun (l, w) => k == l && match v, w with
    | .byte x, .byte y => x != y
    | .flag x, .flag y => x != y
    | .children xs, .children ys => (xs.zip ys).any fun (x, y) =>
      match x.flag, y.flag with
      | some p, some q => p != q
      | _, _ => false
    | _, _ => false

private def fieldText : ViewField → String
  | .wildcard => "_"
  | .byte n => toString n
  | .flag b => toString b
  | .arg x => x.toString
  | .children slots =>
    let parts := slots.toList.map fun slot =>
      if let some ctor := slot.ctor then s!"{ctor}({(slot.flag.map toString).getD "_"},{(slot.child.map toString).getD "_"})"
      else "_"
    "(" ++ String.intercalate "," parts ++ ")"

private def toToml (type : Name) (julia : String) (cases : Array ViewCase) : String := Id.run do
  let quote := fun (s : String) => (toJson s).compress
  let slot (s : ViewSlot) :=
    let attrs := [s.ctor.map (fun n => s!"ctor = {quote n.toString}"), s.flag.map (fun b => s!"flag = {b}"),
      s.child.map (fun x => s!"child = {quote x.toString}")]
    "{" ++ String.intercalate ", " attrs.reduceOption ++ "}"
  let field (v : ViewField) := match v with
    | .children ss => "[" ++ String.intercalate ", " (ss.toList.map slot) ++ "]"
    | .byte n => toString n
    | .flag b => toString b
    | _ => quote (fieldText v)
  let mut text := s!"[[views]]\nname = {quote type.toString}\njulia = {quote julia}\n"
  for c in cases do
    let args := c.args.map (·.1.toString)
    let types := c.args.map (·.2.toString)
    let fields := c.fields.toList.map fun (k, v) => s!"{k} = {field v}"
    text := text ++ s!"[[views.cases]]\nname = {quote c.name.toString}\nargs = {(toJson args).compress}\ntypes = {(toJson types).compress}\n" ++
      "fields = { " ++ String.intercalate ", " fields ++ " }\n"
  return text

@[command_elab declareView] def elabDeclareView : CommandElab := fun stx => do
  let `($[$doc:docComment]? julia_view $id:ident for $julia:str where $cs:viewCase*) := stx | throwUnsupportedSyntax
  let tree ← simpleName id
  let type := (← getCurrNamespace) ++ tree
  let mut cases : Array ViewCase := #[]
  for stx in cs do
    let c ← parseCase tree stx
    for prev in cases do
      if c.name == prev.name then throwErrorAt stx "repeated constructor `{c.name}`"
      unless disjoint c prev do
        let describe (x : ViewCase) :=
          let fields := x.fields.toList.map fun (k, value) => s!"{k} = {fieldText value}"
          s!"`{x.name}` ({String.intercalate ", " fields})"
        throwErrorAt stx "overlapping view cases {describe prev} and {describe c}. Check the field names and values: \
          no field common to both cases distinguishes them"
    cases := cases.push c
  unless cases.any (fun c => !c.args.any (·.2 == tree)) do throwErrorAt id "a tree view needs a case without children"
  let ctors ← cases.mapM fun c => do
    let args ← c.args.mapM fun (x, t) => `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent x) : $(mkIdent t)))
    `(Lean.Parser.Command.ctor| | $(mkIdent c.name):ident $[$args]*)
  elabCommand (← `($[$doc:docComment]? inductive $id:ident where $[$ctors]* deriving Repr))
  -- Declare the short names once, alongside the inductive type. Lean resolves the
  -- layout at the use site, where two imports must not silently pick one world.
  let atId := mkIdent (tree ++ `At)
  let mono := mkIdent (tree ++ `At.mono)
  let tidy := mkIdent (tree ++ `exists_tidy)
  let existsId := mkIdent (tree ++ `exists)
  let layout := mkIdent (type ++ `At.layout)
  let l := mkIdent `layout
  let h := mkIdent `h
  let a := mkIdent `a
  let t := mkIdent `t
  let heap := mkIdent `heap
  let heap' := mkIdent `heap'
  let e := mkIdent `e
  elabCommand (← `(abbrev $atId:ident ($h:ident : Heap) ($a:ident : Nat) ($t:ident : $id)
      ($l:ident : View.Layout $id := by exact $layout) : Prop := ($l).predicate $h $a $t))
  elabCommand (← `(theorem $mono:ident ($heap:ident $heap':ident : Heap) ($e:ident : Heap.Extends $heap $heap')
      ($a:ident : Nat) ($t:ident : $id) {$l:ident : View.Layout $id} ($h:ident : $atId $heap $a $t $l) :
      $atId $heap' $a $t $l := ($l).mono $heap $heap' $e $a $t $h))
  elabCommand (← `(theorem $tidy:ident ($t:ident : $id) ($l:ident : View.Layout $id := by exact $layout) :
      ∃ h a, $atId h a $t $l ∧ Heap.Tidy ($l).world h ∧ Array.size h = ($l).heapSize $t :=
    ($l).exists_tidy $t))
  elabCommand (← `(theorem $existsId:ident ($t:ident : $id) ($l:ident : View.Layout $id := by exact $layout) :
      ∃ h a, $atId h a $t $l := by
    obtain ⟨h, a, p, _⟩ := $tidy $t $l
    exact ⟨h, a, p⟩))
  let module := (← getEnv).mainModule
  let toml := toToml type julia.getString cases
  modifyEnv (viewSpecs.addEntry · { type, module, toml, cases })

private structure Layout where
  name : String
  type : String
  fields : Array String
  nullable : String
  deriving FromJson

private def layoutType (world : Ident) (s : String) : CommandElabM Ident := do
  -- `jtype` emits a reference to a declaration in the generated world.
  unless s.startsWith "ty" && (s.drop 2).toString.toNat?.isSome do
    throwError "expected a translated type identifier, got `{s}`"
  return mkIdent (world.getId.getPrefix ++ Name.mkSimple s)

private def localId (stem : String) (n : Name) := mkIdent (Name.mkSimple (stem ++ "_" ++ n.toString))

/-- Generate the predicate and its witness together. Allocate the children from left to right,
then push the parent. Each push preserves everything already allocated. -/
private def defineLayout (spec : ViewSpec) (world : Ident) (layout : Layout) : CommandElabM Unit := do
  let ty ← layoutType world layout.type
  let tree := mkIdent spec.type
  let treeName := Name.mkSimple spec.type.getString!
  let root := world.getId.getPrefix ++ spec.type
  let atId := mkIdent (root ++ `At)
  let size := mkIdent (root ++ `heapSize)
  let alloc := mkIdent (root ++ `allocate)
  let tidy := mkIdent (root ++ `exists_tidy)
  let existsId := mkIdent (root ++ `exists)
  let mono := mkIdent (root ++ `At.mono)
  let model := mkIdent (root ++ `At.layout)
  let h := mkIdent `h
  let a := mkIdent `a
  let t := mkIdent `t
  let push := mkIdent `grown
  let mut alts := #[]
  let mut sizes := #[]
  let mut minors := #[]
  for c in spec.cases do
    let ctor := mkIdent (spec.type ++ c.name)
    let xs := c.args.map fun (x, _) => localId "x" x
    let children := c.args.filterMap fun (x, t) => if t == treeName then some x else none
    let ihs := children.map (localId "ih")
    let mut steps := #[]
    let mut last := h
    let mut equations := #[size, mkIdent ``Array.size_push]
    if !children.isEmpty then equations := equations.push (mkIdent ``Nat.add_assoc)
    for x in children do
      let next := localId "h" x
      let sz := localId "size" x
      steps := steps.push (← `(tactic| obtain ⟨$next, $(localId "b" x), $(localId "g" x), $sz, $(localId "p" x)⟩ := $(localId "ih" x) $last))
      equations := equations.push sz
      last := next
    let mut count ← `(1)
    let mut grown : Term := push
    let mut facts : Array (Term × Term) := #[]
    for x in children.reverse do
      let arg := localId "x" x
      let addr := localId "b" x
      let preserved ← `($mono _ _ (Heap.Grown.kept $grown) $addr $arg $(localId "p" x))
      facts := facts.push (← `($atId $h $addr $arg), preserved)
      grown ← `(Heap.Grown.trans $(localId "g" x) $grown)
      count ← `($size $arg + $count)
    facts := facts.reverse
    sizes := sizes.push (← `(Parser.Term.matchAltExpr| | $ctor:ident $xs* => $count))
    let mut vars : Array (Ident × Term) := #[]
    for x in children do
      vars := vars.push (localId "b" x, ← `(Nat))
    let mut fields : Array Term := #[]
    for key in layout.fields do
      let value := ((c.fields.find? (·.1.toString == key)).map Prod.snd).getD .wildcard
      let val ← match value with
        | .wildcard => do
          let u := mkIdent (Name.mkSimple s!"u{fields.size}")
          vars := vars.push (u, ← `(Option Val))
          steps := steps.push (← `(tactic| let $u : Option Val := none))
          fields := fields.push u
          continue
        | .byte n => `(JuliaPrim.val $world ($(quote n) : UInt8))
        | .flag b => `(JuliaPrim.val $world $(quote b))
        | .arg x => do
          let arg := localId "x" x
          let some (_, t) := c.args.find? (·.1 == x) | throwError "missing argument `{x}`"
          if t != ``Float && t != ``Float32 then `(JuliaPrim.val $world $arg)
          else
            let bits := localId "bits" x
            let n := if t == ``Float then 64 else 32
            let tag := mkIdent (if t == ``Float then ``WellKnown.float64 else ``WellKnown.float32)
            let readBits := mkIdent (if t == ``Float then ``read64_toBits else ``read32_toBits)
            vars := vars.push (bits, ← `(BitVec $(quote n)))
            steps := steps.push (← `(tactic| let $bits := ($(mkIdent (t ++ `toBits)) $arg).toBitVec))
            let raw ← `(Val.bits (.dt ($tag (World.wk $world)) []) $(quote n) $bits)
            facts := facts.push (← `(JuliaPrim.represents $world $arg $raw), ← `(⟨rfl, $readBits $arg⟩))
            pure raw
        | .children slots => do
          let slotTy ← layoutType world layout.nullable
          let tags ← slots.mapM fun _ => `(.ty $slotTy)
          let mut values := #[]
          for slot in slots do
            let flag ← match slot.flag with
              | some b => pure (quote b)
              | none => do
                let u := mkIdent (Name.mkSimple s!"flag{vars.size}")
                vars := vars.push (u, ← `(Bool))
                steps := steps.push (← `(tactic| let $u : Bool := true))
                pure (u : Term)
            let addr ← match slot.child with
              | some `self => pure a
              | some x => pure (localId "b" x)
              | none => do
                let u := mkIdent (Name.mkSimple s!"addr{vars.size}")
                vars := vars.push (u, ← `(Nat))
                steps := steps.push (← `(tactic| let $u := Array.size $last))
                pure u
            values := values.push (← `(Val.struct_ $slotTy [JuliaPrim.val $world $flag, .obj $addr]))
          `(Val.struct_ (.dt (WellKnown.tuple (World.wk $world)) [$tags,*]) [$values,*])
      fields := fields.push (← `(some $val))
    let obj ← `(({ ty := $ty, fields := #[$fields,*] } : HeapObject))
    let mut pred ← `($h[$a]? = some $obj)
    let mut witness ← `(Array.getElem?_push_size)
    if !facts.isEmpty then
      let mut tail := facts.back!
      for (p, q) in facts.pop.reverse do
        tail := (← `($p ∧ $(tail.1)), ← `(⟨$q, $(tail.2)⟩))
      pred ← `($pred ∧ $(tail.1))
      witness ← `(⟨$witness, $(tail.2)⟩)
    for (x, t) in vars.reverse do
      pred ← `(∃ ($x:ident : $t), $pred)
      witness ← `(⟨$x, $witness⟩)
    alts := alts.push (← `(Parser.Term.matchAltExpr| | $ctor:ident $xs* => $pred))
    let lemmas ← equations.mapM fun eq => `(Parser.Tactic.simpLemma| $eq:ident)
    let proof ← `(fun $xs* $ihs* $h => by
      $steps:tactic*
      let $a := Array.size $last
      let o := $obj
      have $push : Heap.Grown $world $last (Array.push $last o) := Heap.Grown.push _ (o := o) rfl
      refine ⟨Array.push $last o, $a, $grown, ?_, $witness⟩
      simp only [$lemmas,*])
    minors := minors.push proof
  elabCommand (← `(def $atId:ident ($h:ident : Heap) ($a:ident : Nat) ($t:ident : $tree) : Prop :=
    match $t:ident with $alts:matchAlt*))
  elabCommand (← `(julia_view $atId:ident))
  elabCommand (← `(def $size:ident ($t:ident : $tree) : Nat := match $t:ident with $sizes:matchAlt*))
  let motive ← `(fun (t : $tree) => ∀ h : Heap, ∃ h' a, Heap.Grown $world h h' ∧
    Array.size h' = Array.size h + $size t ∧ $atId h' a t)
  elabCommand (← `(theorem $alloc:ident ($t:ident : $tree) : $motive $t :=
    $(mkIdent (spec.type ++ `rec)) (motive := $motive) $minors* $t))
  elabCommand (← `(theorem $tidy:ident ($t:ident : $tree) :
      ∃ h a, $atId h a $t ∧ Heap.Tidy $world h ∧ Array.size h = $size $t := by
    obtain ⟨h, a, g, s, p⟩ := $alloc $t #[]
    exact ⟨h, a, p, g.tidy (by intro i o m hi; simp at hi), by simpa using s⟩))
  elabCommand (← `(noncomputable def $model:ident : View.Layout $tree :=
    ⟨$world, $atId, $size, $mono, $tidy⟩))
  elabCommand (← `(theorem $existsId:ident ($t:ident : $tree) : ∃ h a, $atId h a $t :=
    $(mkCIdent (spec.type ++ `exists)) $t $model))
  -- A hypothesis from an agreement theorem uses the concrete predicate. Let
  -- `At.mono` infer its layout just as it does for a hypothesis written with `At`.
  elabCommand (← `(unif_hint $(mkIdent (root ++ `At.inferLayout)):ident
      (l : View.Layout $tree) (h : Heap) (a : Nat) (t : $tree) where
    l =?= $model
    ⊢ l.predicate h a t =?= $atId h a t))
  modifyEnv (addAlias · (spec.type ++ `At.layout) model.getId)

syntax (name := juliaLayout) "julia_layout " ident ident str : command

@[command_elab juliaLayout] def elabJuliaLayout : CommandElab := fun stx => do
  let `(julia_layout $id:ident $world:ident $file:str) := stx | throwUnsupportedSyntax
  let type ← liftTermElabM (realizeGlobalConstNoOverload id)
  let some spec := (viewSpecs.getState (← getEnv)).find? type | throwErrorAt id "no julia_view for `{type}`"
  let folder := (System.FilePath.mk (← getFileName)).parent.getD "."
  let data ← IO.FS.readFile (folder / file.getString)
  let .ok (layouts : Array Layout) := Json.parse data >>= fromJson? | throwErrorAt file "invalid Julia layouts"
  let #[layout] := layouts.filter (·.name == type.toString) | throwErrorAt file "expected one layout for `{type}`"
  unless layout.fields.toList.Nodup do throwErrorAt file "repeated field in layout for `{type}`"
  for c in spec.cases do
    for (key, _) in c.fields do
      unless layout.fields.contains key.toString do throwErrorAt file "no field `{key}` in layout for `{type}`"
  let world ← liftTermElabM (realizeGlobalConstNoOverload world)
  defineLayout spec (mkIdent world) layout

end ViewSyntax
end J2L.Import
