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
printf 'separate = []\n[timed]\n"compiled()" = false\n"timed()" = true\n' > sampling.toml
$JULIA --project=@stdlib --startup-file=no "$root/translator/import.jl" --samples "$PWD/sample.jl" "$PWD/sample.jl" "$PWD"
grep -Fq "\"signature\": \"compiled()\", \"samples\": [{\"arguments\": [], \"result\": \"$expected\"" samples.json || { cat samples.json; exit 1; }
if [ "$expected" != "$plain" ]; then
  grep -q 'timed().*different results.*-O0' samples.json || { cat samples.json; exit 1; }
fi
echo 'ok    Julia samples use default optimization and reject conflicting timings'
