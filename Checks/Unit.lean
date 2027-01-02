import Julia2Lean.Runtime.Show

namespace J2L.Unit

set_option maxRecDepth 10000

/-- The hand-built worlds below list their tables as arrays; key `i` is element `i`. -/
private instance {α : Type} : Coe (Array α) (IdMap α) := ⟨fun xs => IdMap.ofList xs.toList⟩

private def wk : WellKnown := { (default : WellKnown) with any := 0, tuple := 1, bool := 2, int8 := 3, int64 := 4, uint64 := 5, type_ := 6, dataType := 7, float64 := 10, float32 := 11, namedTuple := 1000 }
private def names : Array TypeNameDef := #[
  { name := "Any", params := [], super := .dt 0 [], kind := .abstract, fieldNames := [], fieldTypes := [], constFields := [], atomicFields := [], nInitialized := 0 },
  { name := "Tuple", params := [], super := .dt 0 [], kind := .special, fieldNames := [], fieldTypes := [], constFields := [], atomicFields := [], nInitialized := 0 },
  { name := "Bool", params := [], super := .dt 0 [], kind := .primitive 8, fieldNames := [], fieldTypes := [], constFields := [], atomicFields := [], nInitialized := 0 },
  { name := "Int8", params := [], super := .dt 0 [], kind := .primitive 8, fieldNames := [], fieldTypes := [], constFields := [], atomicFields := [], nInitialized := 0 },
  { name := "Int64", params := [], super := .dt 0 [], kind := .primitive 64, fieldNames := [], fieldTypes := [], constFields := [], atomicFields := [], nInitialized := 0 },
  { name := "UInt64", params := [], super := .dt 0 [], kind := .primitive 64, fieldNames := [], fieldTypes := [], constFields := [], atomicFields := [], nInitialized := 0 }]
private def w : World := { (default : World) with wk := wk, typenames := names }
private def i8 (n : Int) : Val := .bits (.dt 3 []) 8 (BitVec.ofInt 8 n)

example : J2L.callIn w 100 (.builtin .add_int) [i8 127, i8 1] = .returned (i8 (-128)) := by decide
example : J2L.callIn w 100 (.builtin .checked_sadd_int) [i8 127, i8 1] =
    .returned (.struct_ (.dt 1 [.ty (.dt 3 []), .ty (.dt 2 [])]) [i8 (-128), .bits (.dt 2 []) 8 1]) := by decide
example : J2L.callIn w 100 (.builtin .«===») [i8 1, i8 1] = .returned (.bits (.dt 2 []) 8 1) := by decide

private def layoutInt (i off : Nat) : Val := .pointer (.dt wk.uint64 []) (.layout i) ⟨1, off⟩
private def atStride (stride index : Nat) : Val := ptrVal w (.addr (.layout 1) ⟨stride, index⟩)

example : callIn w 100 (.builtin .«===») [atStride 8 2, atStride 1 16] = .returned (boolVal w true) := by decide
example : callIn w 100 (.builtin .eq_int) [atStride 8 2, atStride 16 1] = .returned (boolVal w true) := by decide
example : callIn w 100 (.builtin .eq_int) [atStride 8 1, atStride 16 1] = .returned (boolVal w false) := by decide
example : callIn w 100 (.builtin .«===»)
    [.struct_ (.dt 1 []) [atStride 8 2], .struct_ (.dt 1 []) [atStride 16 1]] =
    .returned (boolVal w true) := by decide
example : egal (.svec [atStride 8 2]) (.svec [atStride 1 16]) = true := by decide
example : egal (atStride 8 (2^61 + 2)) (atStride 16 1) = true := by decide
example : egal (atStride 0 3) (atStride 1 0) = true := by decide
private def backToStart : Result Bool := do
  let p ← Config.movePointer {} (.object (2^22)) (-9000)
  let q ← Config.movePointer {} p 9000
  addressEqual w #[] {} q (.object (2^22))

example : (match backToStart with | .ok true => true | _ => false) = true := by decide
private def shared : Config := { addressEquality := some fun p q =>
  p == (.layout 1, 4) && q == (.layout 2, 8) }

example : callIn w 100 (.builtin .eq_int) [layoutInt 1 4, layoutInt 2 8] =
    .gap addressChoiceGap := by decide
example : callInWith w shared 100 (.builtin .eq_int) [layoutInt 1 4, layoutInt 2 8] =
    .returned (boolVal w true) := by decide
example : callInWith w shared 100 (.builtin .«===»)
    [.svec [atStride 1 4], .svec [ptrVal w (.addr (.layout 2) ⟨1,8⟩)]] =
    .returned (boolVal w true) := by decide
example : callInWith w shared 100 (.builtin .«===») [layoutInt 1 4, layoutInt 2 9] =
    .returned (boolVal w false) := by decide
example : callInWith w shared 100 (.builtin .sub_int) [layoutInt 1 4, layoutInt 2 8] =
    .gap addressChoiceGap := by decide
example : callInWith w shared 100 (.builtin .sub_int) [layoutInt 1 20, layoutInt 1 4] =
    .returned (uintVal w 16) := by decide
example : callInWith w shared 100 (.builtin .eq_int) [layoutInt 1 21, uintVal w 0] =
    .gap addressChoiceGap := by decide

private def emptyMemory (tag : Nat) : HeapObject :=
  { ty := .dt wk.genericMemory [.ty (.dt tag [])], fields := #[],
    memory := some { storage := .boxed, zeroinit := true, length := 0 } }

private def emptyHeap : Heap := #[emptyMemory 4, emptyMemory 4, emptyMemory 5]

example : (match identical w emptyHeap {} (.obj 0) (.obj 1) with | .ok true => true | _ => false) = true := by decide
example : (match identical w emptyHeap {} (.obj 0) (.obj 2) with | .ok false => true | _ => false) = true := by decide
example : (match addressEqual w emptyHeap shared (.object 0) (.object 1) with | .gap _ => true | _ => false) = true := by decide
example : (match addressEqual w emptyHeap { addressChoice := some 1 } (.object 0) (.object 1) with
  | .gap _ => true | _ => false) = true := by decide

private def limited : Config := { maxAllocation := 8, assumeMemory := true }
example : (match allocString w #[] limited 7 with | .ok _ => true | _ => false) = true := by decide
example : (match allocString w #[] limited 8 with | .gap msg => msg | _ => "") = outOfMemoryGap := by decide
example : (match allocString w #[] { limited with assumeMemory := false } 8 with | .gap msg => msg | _ => "") =
    "missing OutOfMemoryError declaration" := by decide

private def tv : TVar := .mk 42 0 .bottom (.dt 0 [])
private def diagonal : JType := .unionAll tv (.dt 1 [.ty (.var 42),.ty (.var 42)])
example : (match matchSignature w #[] diagonal [i8 1,intVal w 1] with
  | .ok none => true | _ => false) = true := by decide
example : callIn w 100 (.builtin .isa) [.type_ (.dt 3 []),.type_ (.dt 7 [])] =
    .returned (boolVal w true) := by decide
example : callIn w 100 (.builtin .apply_type)
    [.type_ (.dt 1 [.ty (.vararg (some (.dt 0 [])) none)]),.type_ (.dt 3 []),.type_ (.dt 4 [])] =
    .returned (.type_ (.dt 1 [.ty (.dt 3 []),.ty (.dt 4 [])])) := by decide

private def f64 (n : Nat) : Val := .bits (.dt 10 []) 64 (BitVec.ofNat 64 n)
example : callIn w 100 (.builtin .add_float) [f64 0x3ff8000000000000,f64 0x4004000000000000] =
    .returned (f64 0x4010000000000000) := by decide
example : callIn w 100 (.builtin .add_float) [f64 0x7ff0000000000017,f64 0x4004000000000000] =
    .returned (f64 0x7ff8000000000017) := by decide
example : callIn w 100 (.builtin .rint_llvm) [f64 0x4004000000000000] =
    .returned (f64 0x4000000000000000) := by decide

private def mutableNames : Array TypeNameDef := names ++ #[
  { name := "Type", params := [tv], super := .dt 0 [], kind := .abstract, fieldNames := [], fieldTypes := [], constFields := [], atomicFields := [], nInitialized := 0 },
  { name := "DataType", params := [], super := .dt 0 [], kind := .special, fieldNames := [], fieldTypes := [], constFields := [], atomicFields := [], nInitialized := 0 },
  { name := "Cell", params := [], super := .dt 0 [], kind := .struct_ true, fieldNames := [0], fieldTypes := [.dt 3 []], constFields := [], atomicFields := [], nInitialized := 1 },
  { name := "fn", params := [], super := .dt 0 [], kind := .struct_ false, fieldNames := [], fieldTypes := [], constFields := [], atomicFields := [], nInitialized := 0 }]
private def fn : Val := .struct_ (.dt 9 []) []
private def body (stmts : Array Stmt) : CodeInfo :=
  { code := stmts, inbounds := #[], slotNames := #[0], propagateInbounds := false }
private def method (code : CodeInfo) : MethodDef := {
  name := "unit", sig := .dt 1 [.ty (.dt 9 [])], nargs := 1, isva := false,
  nsparams := 0, minWorld := 0, maxWorld := 1, moreSpecificThan := [], body := some code }
private def worldFor (stmts : Array Stmt) : World := {
  w with typenames := mutableNames, methods := #[method (body stmts)], table := IdMap.empty.insert (BucketKey.fn 9).index [0] }

example : callIn (worldFor #[
    .eval (.new_ (.lit (.type_ (.dt 8 []))) [.lit (i8 1)]),
    .eval (.call (.lit (.builtin .«setfield!»)) [.ssa 1,.lit (intVal w 1),.lit (i8 2)]),
    .eval (.call (.lit (.builtin .getfield)) [.ssa 1,.lit (intVal w 1)]),
    .ret (.ssa 3)]) 100 fn [] = .returned (i8 2) := by decide
example : callIn (worldFor #[
    .enter 4 none,
    .eval (.call (.lit (.builtin .throw)) [.lit (i8 9)]),
    .ret (.lit (i8 0)),
    .eval .theException,
    .popException (.ssa 1),
    .ret (.ssa 4)]) 100 fn [] = .returned (i8 9) := by decide

example : callIn w 100 (.builtin .«<:»)
    [.type_ (.union [.dt 3 [],.dt 4 []]),.type_ (.union [.dt 3 [],.dt 4 [],.dt 5 []])] =
    .returned (boolVal w true) := by decide
private def repeated : JType := .unionAll tv (.dt 1 [.ty (.vararg (some (.var 42)) none)])
example : (match matchSignature w #[] repeated [i8 1,intVal w 1] with
  | .ok none => true | _ => false) = true := by decide

example : callIn w 100 (.builtin .bitcast) [.type_ (.dt 2 []),i8 2] =
    .returned (boolVal w false) := by decide
private def errorWorld : World := { w with
  wk := { wk with errorException := 6 }
  typenames := names.push {
    name := "ErrorException", params := [], super := .dt 0 [], kind := .struct_ false,
    fieldNames := [0], fieldTypes := [.dt 0 []], constFields := [], atomicFields := [], nInitialized := 1 } }
example : callIn errorWorld 100 (.builtin .sext_int) [.type_ (.dt 3 []),i8 1] =
    .threw (.struct_ (.dt 6 []) [stringVal "SExt: output bitsize must be > input bitsize"]) := by decide

private def invariantLast : JType := .unionAll tv (.dt 1 [.ty (.var 42),.ty (.dt 6 [.ty (.var 42)])])
private def invariantFirst : JType := .unionAll tv (.dt 1 [.ty (.dt 6 [.ty (.var 42)]),.ty (.var 42)])
example : (match matchSignature w #[] invariantLast [i8 1,.type_ (.dt 0 [])] with
  | .ok (some [.type_ (.dt 0 [])]) => true | _ => false) = true := by decide
example : (match matchSignature w #[] invariantFirst [.type_ (.dt 0 []),i8 1] with
  | .ok (some [.type_ (.dt 0 [])]) => true | _ => false) = true := by decide

private def throwingWorld : World := worldFor #[
  .eval (.new_ (.lit (.type_ (.dt 8 []))) [.lit (i8 1)]),
  .eval (.call (.lit (.builtin .throw)) [.ssa 1]),
  .ret (.lit (i8 0))]
example : agrees throwingWorld 100 {
    label := "mutable exception", f := fn, args := [], julia := .threwType (.dt 8 []) } = true := by decide

example : callIn w 100 (.builtin .apply_type)
    [.type_ (.dt 1 [.ty (.vararg (some (.dt 0 [])) none)]),
     .type_ (.vararg (some (.dt 3 [])) (some (.val (intVal w 2))))] =
    .returned (.type_ (.dt 1 [.ty (.dt 3 []),.ty (.dt 3 [])])) := by decide

example : callIn (worldFor #[.eval (.boundscheck (some false)),.ret (.ssa 1)]) 100 fn [] =
    .returned (boolVal w true) := by decide
example : callIn (worldFor #[.eval .theException,.ret (.ssa 1)]) 100 fn [] =
    .returned (nothingVal w) := by decide
example : callIn (worldFor #[.eval (.gcPreserveBegin [.global_ 999]),.ret (.ssa 1)]) 100 fn [] =
    .returned (nothingVal w) := by decide

private def boundsWorld : World := { w with
  wk := { wk with boundsError := 6 }
  typenames := names.push {
    name := "BoundsError", params := [], super := .dt 0 [], kind := .struct_ false,
    fieldNames := [0,1], fieldTypes := [.dt 0 [],.dt 0 []], constFields := [], atomicFields := [], nInitialized := 2 } }
example : callIn boundsWorld 100 (.builtin .getfield) [i8 1,intVal w 1] =
    .threw (.struct_ (.dt 6 []) [i8 1,intVal w 1]) := by decide

private def branching : JType := .unionAll tv
  (.dt 1 [.ty (.union [.var 42,.dt 3 []]),.ty (.var 42)])
example : (match matchSignature w #[] branching [i8 1,intVal w 1] with
  | .ok (some [.type_ (.dt 4 [])]) => true | _ => false) = true := by decide

example : (match matchSignature { w with typenames := mutableNames } #[] diagonal
    [.type_ (.dt 3 []),.type_ (.dt 4 [])] with
  | .ok (some [.type_ (.dt 7 [])]) => true | _ => false) = true := by decide

private def flaggedWorld (constant atomic : Bool) (op : Builtin) (args : List Arg) : World :=
  let decl := { (mutableNames[8]!) with
    constFields := if constant then [1] else []
    atomicFields := if atomic then [1] else [] }
  let exceptions : Array TypeNameDef := #[
    { name := "Core.ErrorException", params := [], super := .dt 0 [], kind := .struct_ false,
      fieldNames := [0], fieldTypes := [.dt 0 []], constFields := [], atomicFields := [], nInitialized := 1 },
    { name := "Core.ConcurrencyViolationError", params := [], super := .dt 0 [], kind := .struct_ false,
      fieldNames := [0], fieldTypes := [.dt 0 []], constFields := [], atomicFields := [], nInitialized := 1 }]
  let stmts := #[
    Stmt.eval (.new_ (.lit (.type_ (.dt 8 []))) [.lit (i8 1)]),
    .eval (.call (.lit (.builtin op)) (.ssa 1::args)),
    .ret (.ssa 2)]
  { (worldFor stmts) with
    wk := { wk with errorException := 10 }
    symbols := #["value","not_atomic","unordered","monotonic","acquire","release","acquire_release","sequentially_consistent","consume"]
    typenames := (mutableNames.set! 8 decl) ++ exceptions }
private def writeArgs (order : Option Nat) : List Arg :=
  [.lit (intVal w 1),.lit (i8 2)] ++ (order.toList.map (fun n => .lit (.sym n)))
private def readArgs (index : Nat) (order : Option Nat) : List Arg :=
  [.lit (intVal w index)] ++ (order.toList.map (fun n => .lit (.sym n)))
private def atomicFailure (s : String) : Outcome := .threw (.struct_ (.dt 11 []) [stringVal s])

example : callIn (flaggedWorld true false .«setfield!» (writeArgs none)) 100 fn [] =
    .threw (.struct_ (.dt 10 []) [stringVal "setfield!: const field .value of type Cell cannot be changed"]) := by decide
example : callIn (flaggedWorld false true .«setfield!» (writeArgs none)) 100 fn [] =
    atomicFailure "setfield!: atomic field cannot be written non-atomically" := by decide
example : callIn (flaggedWorld false false .«setfield!» (writeArgs (some 3))) 100 fn [] =
    atomicFailure "setfield!: non-atomic field cannot be written atomically" := by decide
example : callIn (flaggedWorld false true .«setfield!» (writeArgs (some 3))) 100 fn [] =
    .returned (i8 2) := by decide
example : callIn (flaggedWorld false true .«setfield!» (writeArgs (some 4))) 100 fn [] =
    atomicFailure "invalid atomic ordering" := by decide
example : callIn (flaggedWorld false true .getfield (readArgs 1 none)) 100 fn [] =
    .returned (i8 1) := by decide
example : callIn (flaggedWorld false true .getfield (readArgs 1 (some 1))) 100 fn [] =
    atomicFailure "getfield: atomic field cannot be accessed non-atomically" := by decide
example : callIn (flaggedWorld false false .getfield (readArgs 1 (some 3))) 100 fn [] =
    atomicFailure "getfield: non-atomic field cannot be accessed atomically" := by decide
example : callIn (flaggedWorld false true .isdefined (readArgs 2 (some 3))) 100 fn [] =
    atomicFailure "isdefined: atomic ordering cannot be specified for nonexistent field" := by decide

example : callIn (flaggedWorld false true .«setfield!» (writeArgs (some 2))) 100 fn [] =
    .returned (i8 2) := by decide
example : callIn (flaggedWorld false true .«setfield!» (writeArgs (some 5))) 100 fn [] =
    .returned (i8 2) := by decide
example : callIn (flaggedWorld false true .«setfield!» (writeArgs (some 7))) 100 fn [] =
    .returned (i8 2) := by decide
example : callIn (flaggedWorld false true .getfield (readArgs 1 (some 5))) 100 fn [] =
    atomicFailure "invalid atomic ordering" := by decide
example : callIn (flaggedWorld false true .getfield (readArgs 1 (some 8))) 100 fn [] =
    atomicFailure "invalid atomic ordering" := by decide
example : callIn (flaggedWorld false true .getfield (readArgs 1 (some 7) ++ [.lit (boolVal w false)])) 100 fn [] =
    .returned (i8 1) := by decide
example : callIn (flaggedWorld false true .isdefined (readArgs 1 (some 1))) 100 fn [] =
    atomicFailure "isdefined: atomic field cannot be accessed non-atomically" := by decide
example : callIn (flaggedWorld false false .isdefined (readArgs 1 (some 3))) 100 fn [] =
    atomicFailure "isdefined: non-atomic field cannot be accessed atomically" := by decide
example : callIn (flaggedWorld true false .«setfield!» (writeArgs (some 3))) 100 fn [] =
    .threw (.struct_ (.dt 10 []) [stringVal "setfield!: const field .value of type Cell cannot be changed"]) := by decide

private def uninitializedBitsWorld : World :=
  let base := worldFor #[
    .eval (.new_ (.lit (.type_ (.dt 8 []))) []),
    .eval (.call (.lit (.builtin .getfield)) [.ssa 1,.lit (intVal w 1)]),
    .ret (.ssa 2)]
  { base with typenames := mutableNames.set! 8 { (mutableNames[8]!) with nInitialized := 0 } }
example : callIn uninitializedBitsWorld 100 fn [] = .gap unwrittenGap := by decide
example : callInWith uninitializedBitsWorld
    { (Config.forWorld uninitializedBitsWorld) with uninitializedByte := some fun _ _ => 0xff } 100 fn [] =
    .returned (i8 (-1)) := by decide

private def invariantUnion : JType := .unionAll tv
  (.dt 1 [.ty (.dt 6 [.ty (.union [.dt 3 [],.var 42])])])
example : (match matchSignature w #[] invariantUnion [.type_ (.dt 4 [])] with
  | .ok none => true | _ => false) = true := by decide

private def genericWorld : World :=
  let cell : TypeNameDef := { (mutableNames[8]!) with
    params := [tv], super := .dt 10 [], fieldTypes := [.var 42] }
  let number : TypeNameDef := { (mutableNames[0]!) with name := "Num" }
  { w with typenames := (mutableNames.set! 8 cell).push number }
private def genericFamily : JType := .unionAll tv (.dt 8 [.ty (.var 42)])
private def boundedTypeSignature (upper : JType) : JType :=
  .unionAll (.mk 43 0 .bottom upper) (.dt 1 [.ty (.dt 6 [.ty (.var 43)])])
example : (match matchSignature genericWorld #[] (boundedTypeSignature (.dt 10 [])) [.type_ genericFamily] with
  | .ok (some [v]) => egal v (.type_ genericFamily) | _ => false) = true := by decide
example : (match matchSignature genericWorld #[] (boundedTypeSignature genericFamily) [.type_ (.dt 8 [.ty (.dt 3 [])])] with
  | .ok (some [v]) => egal v (.type_ (.dt 8 [.ty (.dt 3 [])])) | _ => false) = true := by decide

example : (match normalizeUnion w [.dt 5 [],.dt 3 []] with
  | .ok t => typeEgal [] t (.union [.dt 3 [],.dt 5 []]) | _ => false) = true := by decide
example : (match normalizeUnion { w with typenames := mutableNames } [.dt 3 [],.dt 9 []] with
  | .ok t => typeEgal [] t (.union [.dt 9 [],.dt 3 []]) | _ => false) = true := by decide

private def armWorld : World := { w with arch := "aarch64" }
private def x86World : World := { w with arch := "x86_64" }
example : callIn armWorld 100 (.builtin .fptosi) [.type_ (.dt 4 []),f64 0x7ff0000000000000] =
    .returned (intVal armWorld (signedMax 64)) := by decide
example : callIn armWorld 100 (.builtin .fptosi) [.type_ (.dt 4 []),f64 0xfff0000000000000] =
    .returned (intVal armWorld (signedMin 64)) := by decide
example : callIn armWorld 100 (.builtin .fptosi) [.type_ (.dt 4 []),f64 0x7ff8000000000017] =
    .returned (intVal armWorld 0) := by decide
example : callIn armWorld 100 (.builtin .fptoui) [.type_ (.dt 5 []),f64 0xc004000000000000] =
    .returned (uintVal armWorld 0) := by decide
example : callIn x86World 100 (.builtin .fptosi) [.type_ (.dt 4 []),f64 0x7ff0000000000000] =
    .returned (intVal x86World (signedMin 64)) := by decide
example : callIn x86World 100 (.builtin .fptoui) [.type_ (.dt 5 []),f64 0x7ff8000000000017] =
    .returned (uintVal x86World (2^63)) := by decide
example : callIn armWorld 100 (.builtin .fptosi) [.type_ (.dt 4 []),f64 0x4004000000000000] =
    .returned (intVal armWorld 2) := by decide

example : callIn armWorld 100 (.builtin .fptosi) [.type_ (.dt 3 []),f64 0x7ff0000000000000] =
    .returned (i8 (-1)) := by decide
example : callIn armWorld 100 (.builtin .fptosi) [.type_ (.dt 3 []),f64 0xc060200000000000] =
    .returned (i8 127) := by decide
example : callInWith armWorld
    { (Config.forWorld armWorld) with floatToIntChoice := some (fun _ => 17) }
    100 (.builtin .fptosi) [.type_ (.dt 4 []),f64 0x7ff8000000000017] =
    .returned (intVal armWorld 17) := by decide

private def tupleAlias (nested : Bool) : JType :=
  let count := TVar.mk 200 0 .bottom (.dt 0 [])
  let element := TVar.mk 201 0 .bottom (.dt 0 [])
  let tuple := JType.dt 1 [.ty (.vararg (some (.var 201)) (some (.ty (.var 200))))]
  .unionAll count (.unionAll element (if nested then .dt 202 [.ty tuple] else tuple))

example : (match applyType w (tupleAlias false) [intVal w 4, .type_ (.dt 3 [])] with
    | .ok (.type_ t) => t == .dt 1 (List.replicate 4 (.ty (.dt 3 [])))
    | _ => false) = true := by decide

example : (match applyType w (tupleAlias true) [intVal w 4, .type_ (.dt 3 [])] with
    | .ok (.type_ t) => t == .dt 202 [.ty (.dt 1 (List.replicate 4 (.ty (.dt 3 []))))]
    | _ => false) = true := by decide

end J2L.Unit
