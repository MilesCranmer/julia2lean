import Julia2Lean.Runtime.Machine

namespace J2L

def unsignedType (w : World) (n : Nat) : Bool :=
  [w.wk.uint8,w.wk.uint16,w.wk.uint32,w.wk.uint64,w.wk.uint128].contains n

def signedType (w : World) (n : Nat) : Bool :=
  [w.wk.int8,w.wk.int16,w.wk.int32,w.wk.int64,w.wk.int128].contains n

def hexNat (digits n : Nat) : String :=
  let ds := Nat.toDigits 16 n
  "0x" ++ String.ofList (List.replicate (digits-ds.length) '0' ++ ds)

mutual
  /-- Generic Julia-style type display, using only exported declarations. -/
  def showType (fuel : Nat) (w : World) (t : JType) : String :=
    match fuel with
    | 0 => "<type depth>"
    | fuel+1 => match t with
      | .dt n ps =>
        let name := (w.typenames[n]?).map (·.name) |>.getD ("<type " ++ toString n ++ ">")
        name ++ if ps.isEmpty then "" else "{" ++ String.intercalate ", " (ps.map (showParam fuel w)) ++ "}"
      | .union ts => "Union{" ++ String.intercalate ", " (ts.map (showType fuel w)) ++ "}"
      | .unionAll (.mk i name l u) b =>
        showType fuel w b ++ " where " ++ (w.symbols[name]?).getD ("T" ++ toString i) ++
          " >: " ++ showType fuel w l ++ " <: " ++ showType fuel w u
      | .var i => "T" ++ toString i
      | .bottom => "Union{}"
      | .vararg t n => "Vararg{" ++ (t.map (showType fuel w)).getD "Any" ++
          (n.map (fun p => ", " ++ showParam fuel w p)).getD "" ++ "}"

  def showParam (fuel : Nat) (w : World) (p : TParam) : String :=
    match fuel with
    | 0 => "<parameter depth>"
    | fuel+1 => match p with
      | .ty t => showType fuel w t
      | .val v => showValue fuel w v

  /-- Julia primitive signedness and hexadecimal unsigned display, followed by
structural printing for composite values. Printing does not affect execution. -/
  def showValue (fuel : Nat) (w : World) (v : Val) : String :=
    match fuel with
    | 0 => "<value depth>"
    | fuel+1 => match v with
      | .bits t n b => match t with
        | .dt name _ =>
          if name == w.wk.bool then if b.toNat == 0 then "false" else "true"
          else if signedType w name then toString b.toInt
          else if unsignedType w name then hexNat ((n+3)/4) b.toNat
          else if name == w.wk.float64 && n == 64 then
            toString (Float.ofBits (UInt64.ofNat b.toNat)) ++ " (bits " ++ hexNat 16 b.toNat ++ ")"
          else if name == w.wk.float32 && n == 32 then
            toString (Float32.ofBits (UInt32.ofNat b.toNat)) ++ "f0 (bits " ++ hexNat 8 b.toNat ++ ")"
          else showType fuel w t ++ "(" ++ hexNat ((n+3)/4) b.toNat ++ ")"
        | _ => showType fuel w t ++ "(" ++ hexNat ((n+3)/4) b.toNat ++ ")"
      | .struct_ t fs =>
        showType fuel w t ++ "(" ++ String.intercalate ", " (fs.map (showValue fuel w)) ++ ")"
      -- base/pointer.jl: a Ptr and its integer bitcast share an address.
      | .pointer t p x =>
        if isPointerType w t then
          let target := match p with
            | .object i => "object @" ++ toString i
            | .layout i => "layout @" ++ toString i
            | .session i => "session @" ++ toString i
          showType fuel w t ++ "(<" ++ target ++ " + " ++ toString x.bytes ++ ">)"
        else "<address-dependent integer>"
      | .obj a => "<object @" ++ toString a ++ ">"
      | .type_ t => showType fuel w t
      | .tvar (.mk i name _ _) => (w.symbols[name]?).getD ("T" ++ toString i)
      | .sym i => ":" ++ (w.symbols[i]?).getD ("<symbol " ++ toString i ++ ">")
      | .str bs => reprStr (String.fromUTF8! (ByteArray.mk bs.toArray))
      | .svec fs => "svec(" ++ String.intercalate ", " (fs.map (showValue fuel w)) ++ ")"
      | .builtin b => "Core." ++ reprStr b
      | .module_ i => (w.modules[i]?).getD ("<module " ++ toString i ++ ">")
      | .typeName i => "typename(" ++ ((w.typenames[i]?).map (·.name)).getD ("<type name " ++ toString i ++ ">") ++ ")"
end

def showOutcome (w : World) : Outcome → String
  | .returned v => "returned " ++ showValue 64 w v
  | .threw e => "threw " ++ showValue 64 w e
  | .gap m => "gap: " ++ m
  | .ub m => "undefined behavior: " ++ m
  | .outOfFuel => "out of fuel"

end J2L
