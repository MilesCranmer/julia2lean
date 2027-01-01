import Julia2Lean.Import.View

/-!
# Declaring a view

`julia_view` defines the inductive type before a Julia file has been translated. Julia then checks
each line against its types (`translator/views.jl`), or makes the view and its Lean type itself
(`translator/linked.jl`). `julia_layout` uses the field order and type numbers of one translated world to
interpret the lines as a predicate on Julia values.
-/

namespace J2L.Import
open Lean Elab Command

/-- The right-hand side of a line, as the user wrote it. -/
inductive ViewValue where
  /-- `_`, `nothing`, `self` or an argument. -/
  | name (x : String)
  | bool (b : Bool)
  | number (text : String)
  /-- `T(values...)` -/
  | make (type : String) (values : Array ViewValue)
  | tuple (values : Array ViewValue)
  deriving Inhabited

structure ViewCase where
  name : Name
  args : Array (Name × Name)
  deriving Inhabited

structure ViewSpec where
  type : Name
  module : Name
  /-- What `translator/views.jl` reads. -/
  toml : String
  deriving Inhabited

initialize viewSpecs : SimplePersistentEnvExtension ViewSpec (NameMap ViewSpec) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m x => m.insert x.type x
    addImportedFn := fun xss => xss.foldl (init := {}) fun m xs => xs.foldl (init := m) fun m x => m.insert x.type x }

namespace ViewSyntax

/-- A Julia type, such as `Num` or `Leaf{Int64}`. -/
declare_syntax_cat julia_type
syntax ident ("{" julia_type,+ "}")? : julia_type
syntax num : julia_type

/-- A Julia value in a line of a view. -/
declare_syntax_cat julia_value
syntax "_" : julia_value
syntax ident : julia_value
syntax "-"? num : julia_value
syntax "-"? scientific : julia_value
syntax julia_type "(" julia_value,* ")" : julia_value
syntax "(" julia_value,*,? ")" : julia_value

syntax viewArg := "(" ident+ " : " ident ")"
syntax viewField := atomic(ident " = ") julia_value
syntax viewFields := viewField,+
syntax viewCase := "| " rawIdent viewArg* " => " (viewFields <|> julia_value)
syntax (name := declareView) (docComment)? "julia_view " ident " for " str " where " viewCase+ : command

private def text (id : Ident) : String := id.getId.toString (escape := false)

private def simpleName (id : Ident) : CommandElabM Name := do
  let n := id.getId
  let s := n.toString
  unless n.isAtomic && s != "_" && s.toList.all (fun c => c.isAlphanum || c == '_') do
    throwErrorAt id "expected a simple name"
  return n

private partial def typeText (stx : TSyntax `julia_type) : CommandElabM String := do
  match stx with
  | `(julia_type| $n:num) => return toString n.getNat
  | `(julia_type| $x:ident) => return text x
  | `(julia_type| $x:ident{$ps,*}) => return s!"{text x}\{{", ".intercalate (← ps.getElems.mapM typeText).toList}}"
  | _ => throwUnsupportedSyntax

private partial def parseValue (stx : TSyntax `julia_value) : CommandElabM ViewValue := do
  match stx with
  | `(julia_value| _) => return .name "_"
  | `(julia_value| $x:ident) =>
    match text x with
    | "true" => return .bool true
    | "false" => return .bool false
    | s => return .name s
  | `(julia_value| $n:num) => return .number (toString n.getNat)
  | `(julia_value| -$n:num) => return .number s!"-{n.getNat}"
  | `(julia_value| $x:scientific) => return .number (x.raw.isScientificLit?.map decimal |>.getD "")
  | `(julia_value| -$x:scientific) => return .number (x.raw.isScientificLit?.map ("-" ++ decimal ·) |>.getD "")
  | `(julia_value| $t:julia_type($vs,*)) => return .make (← typeText t) (← vs.getElems.mapM parseValue)
  | `(julia_value| ($vs,*)) =>
    let #[v] := vs.getElems | return .tuple (← vs.getElems.mapM parseValue)
    -- As in Julia, `(v)` is `v`, and `(v,)` is a tuple.
    if vs.elemsAndSeps.size == 1 then parseValue v else return .tuple #[← parseValue v]
  | _ => throwUnsupportedSyntax
where decimal : Nat × Bool × Nat → String := fun (m, negative, e) => s!"{m}.0e{if negative then "-" else ""}{e}"

partial def _root_.J2L.Import.ViewValue.toToml : ViewValue → String
  | .name x => quote x
  | .bool b => toString b
  | .number t => s!"\{number = {quote t}}"
  | .make t vs => s!"\{type = {quote t}, values = [{list vs}]}"
  | .tuple vs => s!"\{values = [{list vs}]}"
where
  quote (s : String) : String := (toJson s).compress
  list (vs : Array ViewValue) : String := ", ".intercalate (vs.toList.map toToml)

/-- A line, and its part of the TOML text. -/
private def parseCase (view : Name) (stx : TSyntax ``viewCase) : CommandElabM (ViewCase × String) := do
  let (ctor, bs, value) ← match stx with
    | `(viewCase| | $ctor:ident $bs:viewArg* => $fs:viewFields) => pure (ctor, bs, Sum.inl fs)
    | `(viewCase| | $ctor:ident $bs:viewArg* => $v:julia_value) => pure (ctor, bs, Sum.inr v)
    | _ => throwUnsupportedSyntax
  let name ← simpleName ctor
  let mut args : Array (Name × Name) := #[]
  for b in bs do
    let `(viewArg| ($[$ids:ident]* : $ty:ident)) := b | throwUnsupportedSyntax
    let t := ty.getId
    unless t == view || t == ``Bool || t == ``Float || t == ``Float32 || prims.any (·.type == t) do
      throwErrorAt ty "expected `{view}`, `Bool`, `Float`, `Float32` or a machine integer such as `Int64`"
    for id in ids do
      let x ← simpleName id
      if [view, `self, `nothing, `true, `false].contains x || args.any (·.1 == x) then
        throwErrorAt id "reserved or repeated argument `{x}`"
      args := args.push (x, t)
  let value ← match value with
    | .inr v => pure s!"value = {(← parseValue v).toToml}"
    | .inl fs => do
      let `(viewFields| $fs:viewField,*) := fs | throwUnsupportedSyntax
      let mut fields : Array (Name × String) := #[]
      for f in fs.getElems do
        let `(viewField| $id:ident = $v:julia_value) := f | throwUnsupportedSyntax
        let key ← simpleName id
        if fields.any (·.1 == key) then throwErrorAt id "repeated field `{key}`"
        fields := fields.push (key, (← parseValue v).toToml)
      pure s!"fields = \{{", ".intercalate (fields.toList.map fun (k, v) => s!"{k} = {v}")}}"
  let list (xs : Array Name) := (toJson (xs.map (·.toString))).compress
  return (⟨name, args⟩, s!"[[views.cases]]\nname = {(toJson name.toString).compress}\n\
    args = {list (args.map (·.1))}\ntypes = {list (args.map (·.2))}\n{value}\n")

@[command_elab declareView] def elabDeclareView : CommandElab := fun stx => do
  let `($[$doc:docComment]? julia_view $id:ident for $julia:str where $cs:viewCase*) := stx | throwUnsupportedSyntax
  let view ← simpleName id
  let type := (← getCurrNamespace) ++ view
  let mut cases : Array ViewCase := #[]
  let module := (← getEnv).mainModule
  let mut toml := s!"[[views]]\nname = {(toJson type.toString).compress}\njulia = {(toJson julia.getString).compress}\n\
    module = {(toJson module.toString).compress}\n"
  for stx in cs do
    let (c, text) ← parseCase view stx
    if cases.any (·.name == c.name) then throwErrorAt stx "repeated constructor `{c.name}`"
    cases := cases.push c
    toml := toml ++ text
  unless cases.any (fun c => !c.args.any (·.2 == view)) do
    throwErrorAt id "a view needs a line without an argument of type `{view}`: otherwise it describes no value"
  let ctors ← cases.mapM fun c => do
    let args ← c.args.mapM fun (x, t) => `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent x) : $(mkIdent t)))
    `(Lean.Parser.Command.ctor| | $(mkIdent c.name):ident $[$args]*)
  elabCommand (← `($[$doc:docComment]? inductive $id:ident where $[$ctors]* deriving DecidableEq, Repr, Inhabited))
  -- Declare the short names once, alongside the inductive type. Lean resolves the
  -- layout at the use site, where two imports must not silently pick one world.
  let atId := mkIdent (view ++ `At)
  let mono := mkIdent (view ++ `At.mono)
  let tidy := mkIdent (view ++ `exists_tidy)
  let existsId := mkIdent (view ++ `exists)
  let layout := mkIdent (type ++ `At.layout)
  let l := mkIdent `layout
  let h := mkIdent `h
  let v := mkIdent `v
  let t := mkIdent `t
  let heap := mkIdent `heap
  let heap' := mkIdent `heap'
  let e := mkIdent `e
  elabCommand (← `(abbrev $atId:ident ($h:ident : Heap) ($v:ident : Val) ($t:ident : $id)
      ($l:ident : View.Layout $id := by exact $layout) : Prop := ($l).predicate $h $v $t))
  elabCommand (← `(theorem $mono:ident ($heap:ident $heap':ident : Heap) ($e:ident : Heap.Extends $heap $heap')
      ($v:ident : Val) ($t:ident : $id) {$l:ident : View.Layout $id} ($h:ident : $atId $heap $v $t $l) :
      $atId $heap' $v $t $l := ($l).mono $heap $heap' $e $v $t $h))
  elabCommand (← `(theorem $tidy:ident ($t:ident : $id) ($l:ident : View.Layout $id := by exact $layout) :
      ∃ h v, $atId h v $t $l ∧ Heap.Tidy ($l).world h ∧ Array.size h = ($l).heapSize $t :=
    ($l).exists_tidy $t))
  elabCommand (← `(theorem $existsId:ident ($t:ident : $id) ($l:ident : View.Layout $id := by exact $layout) :
      ∃ h v, $atId h v $t $l := by
    obtain ⟨h, v, p, _⟩ := $tidy $t $l
    exact ⟨h, v, p⟩))
  modifyEnv (viewSpecs.addEntry · { type, module, toml })

/-! ## The predicate in one world -/

/-- A line's value as Julia stores it in one translated world. -/
inductive Stored where
  | nothing
  /-- A number of this Lean type, or the bits of a float. -/
  | number (type : Name) (value : Int)
  | argument (name : String)
  | self
  /-- Any number of this Lean type. -/
  | any (type : Name)
  /-- Any value. -/
  | anything
  /-- Any value, or none yet: a field of an object can be uninitialized. -/
  | field
  /-- A field of an object that is not set. -/
  | unset
  /-- A constant of a primitive type that is not one of Lean's numbers, such as an `@enum` value. -/
  | constant (type : String) (width : Nat) (value : Int)
  /-- A value of such a type whose bits are an argument. -/
  | bits (type : String) (width : Nat) (name : String)
  /-- A reference to any object. -/
  | reference
  /-- An immutable value. If `unset`, more fields can follow or not, as far as it was initialized. -/
  | struct (type : String) (fields : Array Stored) (unset : Bool)
  /-- A tuple whose type depends on its values. An empty type is that of the value. -/
  | tuple (types : Array String) (fields : Array Stored)
  | object (type : String) (fields : Array Stored)
  deriving Inhabited

private partial def Stored.read (j : Json) : Except String Stored := do
  let str (key : String) : Except String String := j.getObjValAs? String key
  let fields : Except String (Array Stored) := do (← (← j.getObjVal? "fields").getArr?).mapM Stored.read
  match ← str "kind" with
  | "nothing" => return .nothing
  | "argument" => return .argument (← str "name")
  | "self" => return .self
  | "field" => return .field
  | "unset" => return .unset
  | "constant" =>
    let text ← str "value"
    let some value := text.toInt? | throw s!"not a number: {text}"
    return .constant (← str "type") (← j.getObjValAs? Nat "width") value
  | "bits" => return .bits (← str "type") (← j.getObjValAs? Nat "width") (← str "name")
  | "reference" => return .reference
  | "any" =>
    let type ← str "type"
    return if type.isEmpty then .anything else .any type.toName
  | "number" =>
    let text ← str "value"
    let value ← match text with
      | "true" => pure 1
      | "false" => pure 0
      | _ => match text.toInt? with | some n => pure n | none => throw s!"not a number: {text}"
    return .number (← str "type").toName value
  | "struct" => return .struct (← str "type") (← fields) (← j.getObjValAs? Bool "unset")
  | "tuple" => return .tuple (← j.getObjValAs? (Array String) "types") (← fields)
  | "object" => return .object (← str "type") (← fields)
  | kind => throw s!"unknown kind of value: {kind}"

private structure LayoutCase where
  /-- The Lean constructor. -/
  constructor : String
  /-- The names and the Lean types of its arguments. -/
  args : Array (Array String)
  value : Json
  deriving FromJson

private structure LayoutInto where
  name : String
  /-- The Lean function that takes a value of this view to the same one of that view. -/
  map : String
  deriving FromJson

private structure Layout where
  /-- The Lean type. -/
  name : String
  /-- What the translator calls the view. -/
  key : String
  /-- The name of the predicate's namespace in the generated module. Empty: next to the type. -/
  root : Array String
  /-- The views that have all values of this one. -/
  into : Array LayoutInto
  /-- Does a value have mutable objects? -/
  objects : Bool
  /-- Does a method of the import change objects? Then `At.Owns` says which ones belong to a value. -/
  owns : Bool
  cases : Array LayoutCase
  deriving FromJson

/-- An argument of a constructor: a number, or a value with a view. -/
private structure Argument where
  name : Name
  type : Expr
  view : Option View

/-- Lean code that the translator wrote. -/
private def termOf (text : String) : CommandElabM Term := do
  match Parser.runParserCategory (← getEnv) `term text with
  | .ok stx => return ⟨stx⟩
  | .error e => throwError "invalid Lean term `{text}`: {e}"

private def typeOf (text : String) : CommandElabM Expr := do
  let stx ← termOf text
  liftTermElabM do instantiateMVars (← Term.elabType stx)

private def layoutType (world : Ident) (s : String) : CommandElabM Ident := do
  -- `jtype` emits a reference to a declaration in the generated world.
  unless s.startsWith "ty" && (s.drop 2).toString.toNat?.isSome do
    throwError "expected a translated type identifier, got `{s}`"
  return mkIdent (world.getId.getPrefix ++ Name.mkSimple s)

private def localId (stem : String) (n : Name) := mkIdent (Name.mkSimple (stem ++ "_" ++ n.toString))

/-- What a line says about its value, beside its form. -/
private structure Parts where
  /-- What exists: a name, its type, and what it is in the proof that every value exists. -/
  vars : Array (Ident × Term × Term) := #[]
  /-- Further facts, with their proofs. -/
  facts : Array (Term × Term) := #[]

/-- The Julia type of a value, if the constructor fixes it. A value with a view has the type that `juliaType` says. -/
private partial def storedType? (world : Ident) (args : Array Argument) : Stored → CommandElabM (Option Term)
  | .nothing => return some (← `(Val.tag (nothingVal $world)))
  | .number t _ | .any t => return some (← `(Val.tag (JuliaPrim.val $world (default : $(mkIdent t)))))
  | .argument x => do
    let some { name := x, type, view } := args.find? (·.name == Name.mkSimple x) | throwError "missing argument `{x}`"
    let some view := view | return some (← `(Val.tag (JuliaPrim.val $world (default : $(mkIdent type.getAppFn.constName!)))))
    let name := view.at_.getPrefix ++ `juliaType
    unless (← getEnv).contains name do return none
    return some (← `($(mkIdent (`_root_ ++ name)) $(localId "x" x)))
  | .constant t .. | .bits t .. | .struct t .. | .object t _ => return some (← layoutType world t)
  | .tuple types fields => do
    let mut tags : Array Term := #[]
    for t in types, f in fields do
      let some t ← if t.isEmpty then storedType? world args f else some <$> (layoutType world t : CommandElabM Term) | return none
      tags := tags.push (← `(TParam.ty $t))
    return some (← `(JType.dt (WellKnown.tuple (World.wk $world)) [$tags,*]))
  | _ => return none

/-- The interpreter's value for `v`. Children are the variables `v_x`. -/
private partial def storedTerm (world : Ident) (args : Array Argument) (object last : Ident) :
    Stored → StateT Parts CommandElabM Term
  | .nothing => `(nothingVal $world)
  | .self => `(Val.obj $object)
  | .number t n => do
    if t == ``Float || t == ``Float32 then return ← float t (quote n.toNat)
    if t == ``Bool then return ← `(JuliaPrim.val $world $(quote (n == 1)))
    let k : Term := quote n.natAbs
    if n < 0 then `(JuliaPrim.val $world (-$k : $(mkIdent t))) else `(JuliaPrim.val $world ($k : $(mkIdent t)))
  | .argument x => do
    let some { name := x, type, view } := args.find? (·.name == Name.mkSimple x) | throwError "missing argument `{x}`"
    if view.isSome then return localId "v" x
    let .const t _ := type | throwError "`{type}` has no view"
    let arg := localId "x" x
    unless t == ``Float || t == ``Float32 do return ← `(JuliaPrim.val $world $arg)
    let bits := localId "bits" x
    let raw ← float t bits
    let readBits := mkIdent (if t == ``Float then ``read64_toBits else ``read32_toBits)
    let fact ← `(JuliaPrim.represents $world $arg $raw)
    let proof ← `(⟨rfl, $readBits $arg⟩)
    let value ← `(($(mkIdent (t ++ `toBits)) $arg).toBitVec)
    modify fun p => { vars := p.vars.push (bits, width t, value), facts := p.facts.push (fact, proof) }
    return raw
  | .any t => do
    if t == ``Float || t == ``Float32 then return ← float t (← fresh "bits" (width t) (← `(0)))
    let x ← fresh "x" (mkIdent t) (← if t == ``Bool then `(true) else `(0))
    `(JuliaPrim.val $world $x)
  | .anything => return ← fresh "u" (mkIdent ``Val) (← `(nothingVal $world))
  | .field | .unset => throwError "a field outside an object"
  | .constant t width n => do
    let k : Term := quote n.natAbs
    let value ← if n < 0 then `(BitVec.ofInt $(quote width) (-$k)) else `(BitVec.ofNat $(quote width) $k)
    `(Val.bits $(← layoutType world t) $(quote width) $value)
  | .bits t width x => do
    let some { name := x, .. } := args.find? (·.name == Name.mkSimple x) | throwError "missing argument `{x}`"
    `(Val.bits $(← layoutType world t) $(quote width) ($(localId "x" x)).toBitVec)
  | .reference => do `(Val.obj $(← fresh "a" (mkIdent ``Nat) (← `(Array.size $last))))
  | .struct t fields unset => do
    let fields ← fields.mapM (storedTerm world args object last)
    let more : Term ← if unset then fresh "more" (← `(List Val)) (← `([])) else `([])
    `(Val.struct_ $(← layoutType world t) $(← fields.foldrM (fun x xs => `($x :: $xs)) more))
  | .tuple types fields => do
    let some t ← storedType? world args (.tuple types fields) | throwError "a tuple of values without a type"
    let fields ← fields.mapM (storedTerm world args object last)
    `(Val.struct_ $t [$fields,*])
  | .object .. => throwError "an object inside a value"
where
  width (t : Name) : Term := if t == ``Float then Syntax.mkApp (mkIdent ``BitVec) #[quote 64] else Syntax.mkApp (mkIdent ``BitVec) #[quote 32]
  float (t : Name) (bits : Term) : StateT Parts CommandElabM Term := do
    let tag := mkIdent (if t == ``Float then ``WellKnown.float64 else ``WellKnown.float32)
    `(Val.bits (.dt ($tag (World.wk $world)) []) $(quote (if t == ``Float then 64 else 32)) $bits)
  fresh (stem : String) (type value : Term) : StateT Parts CommandElabM Ident := do
    let x := mkIdent (Name.mkSimple s!"{stem}{(← get).vars.size}")
    modify fun p => { p with vars := p.vars.push (x, type, value) }
    return x

/-- Generate the predicate and its witness together. Make the children from left to right, then
the value itself. Each step preserves everything already allocated. A child is a value with a view: this one
(`self`), or one that has its layout already. `short` says that `julia_view` declared short names for the predicate. -/
private def defineLayout (world : Ident) (layout : Layout) (short : Bool) : CommandElabM Unit := do
  let view ← termOf layout.name
  let type ← typeOf layout.name
  let .const typeName _ := type.getAppFn | throwError "`{type}` is not an inductive type"
  let root := if layout.root.isEmpty then typeName else layout.root.foldl .str world.getId.getPrefix
  let names := (`_root_ ++ root)
  let atId := mkIdent (names ++ `At)
  let size := mkIdent (names ++ `heapSize)
  let alloc := mkIdent (names ++ `allocate)
  let tidy := mkIdent (names ++ `exists_tidy)
  let existsId := mkIdent (names ++ `exists)
  let mono := mkIdent (names ++ `At.mono)
  let model := mkIdent (names ++ `At.layout)
  let h := mkIdent `h
  let a := mkIdent `a
  let v := mkIdent `v
  let t := mkIdent `t
  let own : View := { type, at_ := root ++ `At }
  let cases ← layout.cases.mapM fun c => do
    let value ← match Stored.read c.value with | .ok v => pure v | .error e => throwError e
    let ctor : Ident ← match ← termOf c.constructor with
      | `($x:ident) => pure x
      | _ => throwError "`{c.constructor}` is not a constructor"
    let args ← c.args.mapM fun arg => do
      let #[name, text] := arg | throwError "an argument needs a name and a type"
      let argType ← typeOf text
      let view ← if argType == type then pure (some own) else liftTermElabM (viewOf? argType)
      return { name := Name.mkSimple name, type := argType, view : Argument }
    return (value, ctor, args, args.map fun arg => localId "x" arg.name)
  -- The type of a tuple can depend on the values in it.
  let types ← cases.mapM fun (value, ctor, args, xs) => do
    (← storedType? world args value).mapM fun t => `(Parser.Term.matchAltExpr| | $ctor:ident $xs* => $t)
  if let some types := types.mapM id then
    elabCommand (← `(noncomputable def $(mkIdent (names ++ `juliaType)):ident ($t:ident : $view) : JType := match $t:ident with $types:matchAlt*))
  let mut alts := #[]
  let mut sizes := #[]
  let mut minors := #[]
  for (value, ctor, args, xs) in cases do
    let children := args.filterMap fun arg => arg.view.map (arg.name, ·)
    let isSelf (w : View) : Bool := w.at_ == own.at_
    -- What another view's layout defined has its names next to its predicate.
    let of (w : View) (n : Name) : Ident := mkIdent (`_root_ ++ w.at_.getPrefix ++ n)
    -- Inside its own definition, Lean knows a name only without `_root_`.
    let inside (w : View) (n : Name) : Ident := if isSelf w then mkIdent (root ++ n) else of w n
    let ihs := children.filterMap fun (x, w) => if isSelf w then some (localId "ih" x) else none
    let mut steps := #[]
    let mut last := h
    let mut equations := #[size, mkIdent ``Nat.add_zero, mkIdent ``Nat.add_assoc, mkIdent ``Array.size_push]
    for (x, w) in children do
      let next := localId "h" x
      let sz := localId "size" x
      let made ← if isSelf w then `($(localId "ih" x) $last) else `($(of w `allocate) $(localId "x" x) $last)
      steps := steps.push (← `(tactic| obtain ⟨$next, $(localId "v" x), $(localId "g" x), $sz, $(localId "p" x)⟩ := $made))
      equations := equations.push sz
      last := next
    let mut parts : Parts := {}
    -- Children first: the names of everything else count from there.
    for (x, _) in children do
      parts := { parts with vars := parts.vars.push (localId "v" x, mkIdent ``Val, localId "v" x) }
    -- The value, and for an object what is at its address.
    let mut form : Array (Term × Term) := #[]
    let mut object : Option Term := none
    match value with
    | .object ty fields =>
      parts := { parts with vars := #[((a, mkIdent ``Nat, a) : Ident × Term × Term)] ++ parts.vars }
      let mut out : Array Term := #[]
      for f in fields do
        if f matches .field then
          let u := mkIdent (Name.mkSimple s!"u{parts.vars.size}")
          parts := { parts with vars := parts.vars.push (u, ← `(Option Val), ← `(none)) }
          out := out.push u
        else if f matches .unset then
          out := out.push (← `(none))
        else
          let (x, parts') ← (storedTerm world args a last f).run parts
          parts := parts'
          out := out.push (← `(some $x))
      let o ← `(({ ty := $(← layoutType world ty), fields := #[$out,*] } : HeapObject))
      object := some o
      form := #[(← `($v = Val.obj $a), ← `(rfl)), (← `($h[$a]? = some $o), ← `(Array.getElem?_push_size))]
    | value =>
      let (x, parts') ← (storedTerm world args a last value).run parts
      parts := parts'
      form := #[(← `($v = $x), ← `(rfl))]
    let grown0 := mkIdent `grown
    let mut count ← if object.isSome then `(1) else `(0)
    let mut grown : Term := grown0
    let mut facts : Array (Term × Term) := #[]
    for (x, w) in children.reverse do
      let arg := localId "x" x
      let val := localId "v" x
      let preserved ← `($(of w `At.mono) _ _ (Heap.Grown.kept $grown) $val $arg $(localId "p" x))
      facts := facts.push (← `($(inside w `At) $h $val $arg), preserved)
      grown ← `(Heap.Grown.trans $(localId "g" x) $grown)
      count ← `($(inside w `heapSize) $arg + $count)
    sizes := sizes.push (← `(Parser.Term.matchAltExpr| | $ctor:ident $xs* => $count))
    let claims := form ++ facts.reverse ++ parts.facts
    let mut (pred, witness) := claims.back!
    for (p, q) in claims.pop.reverse do
      pred ← `($p ∧ $pred)
      witness ← `(⟨$q, $witness⟩)
    let mut lets := #[]
    for (x, t, value) in parts.vars.reverse do
      pred ← `(∃ ($x:ident : $t), $pred)
      witness ← `(⟨$x, $witness⟩)
      unless value.raw.getId == x.getId do lets := lets.push (← `(tactic| let $x:ident : $t := $value))
    alts := alts.push (← `(Parser.Term.matchAltExpr| | $ctor:ident $xs* => $pred))
    let lemmas ← equations.mapM fun eq => `(Parser.Tactic.simpLemma| $eq:ident)
    steps := steps ++ (← match object with
      | some o => pure <| #[← `(tactic| let $a := Array.size $last)] ++ lets.reverse ++ #[← `(tactic| let o := $o),
          ← `(tactic| have $grown0 : Heap.Grown $world $last (Array.push $last o) := Heap.Grown.push _ (o := o) rfl),
          ← `(tactic| refine ⟨Array.push $last o, .obj $a, $grown, ?_, $witness⟩)]
      | none => pure <| lets.reverse ++ #[← `(tactic| have $grown0 : Heap.Grown $world $last $last := Heap.Grown.refl _ _),
          ← `(tactic| refine ⟨$last, _, $grown, ?_, $witness⟩)])
    minors := minors.push (← `(fun $xs* $ihs* $h => by
      $steps:tactic*
      simp only [$lemmas,*]))
  elabCommand (← `(def $atId:ident ($h:ident : Heap) ($v:ident : Val) ($t:ident : $view) : Prop :=
    match $t:ident with $alts:matchAlt*))
  liftTermElabM (registerView { own with key := layout.key, hasObjects := layout.objects })
  if layout.owns then
    let some registered := (juliaViews.getState (← getEnv))[type]? | throwError "no view for `{type}`"
    liftTermElabM (defineOwns registered)
  elabCommand (← `(def $size:ident ($t:ident : $view) : Nat := match $t:ident with $sizes:matchAlt*))
  let motive ← `(fun (t : $view) => ∀ h : Heap, ∃ h' v, Heap.Grown $world h h' ∧
    Array.size h' = Array.size h + $size t ∧ $atId h' v t)
  elabCommand (← `(theorem $alloc:ident ($t:ident : $view) : $motive $t :=
    $(mkIdent (`_root_ ++ typeName ++ `rec)) (motive := $motive) $minors* $t))
  elabCommand (← `(theorem $tidy:ident ($t:ident : $view) :
      ∃ h v, $atId h v $t ∧ Heap.Tidy $world h ∧ Array.size h = $size $t := by
    obtain ⟨h, v, g, s, p⟩ := $alloc $t #[]
    exact ⟨h, v, p, g.tidy (by intro i o m hi; simp at hi), by simpa using s⟩))
  for i in layout.into do
    let views := juliaViews.getState (← getEnv)
    let some target := views[← typeOf i.name]? | throwError "no layout for `{i.name}`"
    let function : Ident ← match ← termOf i.map with
      | `($x:ident) => pure x
      | _ => throwError "`{i.map}` is not a function"
    let thm := root ++ `At ++ Name.mkSimple s!"into{target.type.getAppFn.constName!.getString!}"
    elabCommand (← `(theorem $(mkIdent (`_root_ ++ thm)):ident ($h:ident : Heap) ($v:ident : Val) ($t:ident : $view) (p : $atId $h $v $t) :
        $(mkIdent (`_root_ ++ target.at_)) $h $v ($function $t) := by cases $t:ident; exact p))
    let function ← liftTermElabM (realizeGlobalConstNoOverload function)
    modifyEnv (juliaEmbeddings.addEntry · { source := own.at_, target := target.at_, function, theorem_ := thm })
  unless short do
    elabCommand (← `(theorem $existsId:ident ($t:ident : $view) : ∃ h v, $atId h v $t := by
      obtain ⟨h, v, p, _⟩ := $tidy $t
      exact ⟨h, v, p⟩))
    return
  elabCommand (← `(noncomputable def $model:ident : View.Layout $view :=
    ⟨$world, $atId, $size, $mono, $tidy⟩))
  elabCommand (← `(theorem $existsId:ident ($t:ident : $view) : ∃ h v, $atId h v $t :=
    $(mkCIdent (typeName ++ `exists)) $t $model))
  -- A hypothesis from an agreement theorem uses the concrete predicate. Let
  -- `At.mono` infer its layout just as it does for a hypothesis written with `At`.
  elabCommand (← `(unif_hint $(mkIdent (names ++ `At.inferLayout)):ident
      (l : View.Layout $view) (h : Heap) (v : Val) (t : $view) where
    l =?= $model
    ⊢ l.predicate h v t =?= $atId h v t))
  modifyEnv (addAlias · (typeName ++ `At.layout) (root ++ `At.layout))

/-- `julia_layout "T" world "layouts.json"` says what the values of the Lean type `T` are in `world`. -/
syntax (name := juliaLayout) "julia_layout " str ident str : command

@[command_elab juliaLayout] def elabJuliaLayout : CommandElab := fun stx => do
  let `(julia_layout $name:str $world:ident $file:str) := stx | throwUnsupportedSyntax
  let folder := (System.FilePath.mk (← getFileName)).parent.getD "."
  let data ← IO.FS.readFile (folder / file.getString)
  let .ok (layouts : Array Layout) := Json.parse data >>= fromJson? | throwErrorAt file "invalid Julia layouts"
  let #[layout] := layouts.filter (·.name == name.getString) | throwErrorAt file "expected one layout for `{name.getString}`"
  let world ← liftTermElabM (realizeGlobalConstNoOverload world)
  let specs := viewSpecs.getState (← getEnv)
  let short := (← typeOf layout.name).constName?.any specs.contains
  defineLayout (mkIdent world) layout short

end ViewSyntax
end J2L.Import
