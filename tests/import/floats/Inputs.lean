import FloatLaws

open Lean J2L

run_meta do
  for (name, ty, width, patterns) in [
      (`square, ``Float, 64, [0, 0x8000000000000000, 0x7ff8000000000000, 0xfff8000000000000,
        0x7ff8000000000001, 0x7ff0000000000000, 0xfff0000000000000, 1, 0x7fefffffffffffff]),
      (`square32, ``Float32, 32, [0, 0x80000000, 0x7fc00000, 0xffc00000, 0x7fc00001,
        0x7f800000, 0xff800000, 1, 0x7f7fffff])] do
    let some m := (juliaMethods.getState (← getEnv)).find? name | throwError "missing {name}"
    let path := (← findOLean m.module).withExtension "json"
    let samples ← ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson? (α := Array Import.Sample))
    let candidates ← Refute.samples (mkConst ty) [] [] 24
    let inputs ← candidates.mapM (Refute.argumentBits? width ty)
    for bits in patterns do
      unless samples.any (·.arguments == #[toString bits]) do throwError "Julia missed {ty} bits {bits}"
      unless inputs.contains (some bits) do throwError "refute missed {ty} bits {bits}"
