#!/usr/bin/env bash
# Exercise sampling separately: the importer refuses this floating-point @simd loop before sampling.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
export JULIA=${JULIA:-julia +1.13.3}
cd "$work"
cp "$root/tests/import/floats/simd.jl" sample.jl
printf '\ncompiled() = reinterpret(UInt64, norm2(0.1))\ntimed() = compiled()\n' >> sample.jl
expected=$($JULIA --project=@stdlib --startup-file=no -e 'include("sample.jl"); print(compiled())')
plain=$($JULIA --project=@stdlib --startup-file=no -O0 -e 'include("sample.jl"); print(compiled())')
printf 'separate = []\nconstants = []\ncode = []\n[timed]\n"compiled()" = false\n"timed()" = true\n' > sampling.toml
$JULIA --project=@stdlib --startup-file=no "$root/translator/import.jl" --samples "$PWD/sample.jl" "$PWD/sample.jl" "$PWD"
cp "$root/lean-toolchain" .
lean --stdin <<EOF
import Lean
open Lean
run_meta do
  let rows ← ofExcept (Json.parse (← IO.FS.readFile "samples.json") >>= Json.getArr?)
  for name in ["compiled()", "timed()"] do
    let some row := rows.find? (fun r => (r.getObjValAs? String "signature").toOption == some name)
      | throwError "no samples for {name}"
    let #[sample] ← ofExcept (row.getObjVal? "samples" >>= Json.getArr?)
      | throwError "expected one sample for {name}"
    let args ← ofExcept (sample.getObjValAs? (Array String) "arguments")
    let result ← ofExcept (sample.getObjValAs? String "result")
    let other ← ofExcept (sample.getObjValAs? (Option String) "unoptimized")
    let conflict := name == "timed()" && "$plain" != "$expected"
    unless args.isEmpty && result == "$expected" && other == (if conflict then some "$plain" else none) do
      throwError "unexpected result for {name}: {sample}"
EOF
echo 'ok    Julia samples use default optimization and record conflicting timings'
