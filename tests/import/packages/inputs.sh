#!/usr/bin/env bash
# Run inside the temporary copy made by packages/accept.sh.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root/tests/import"
export JULIA=${JULIA:-julia +1.13.3}
importer=$root/translator/import.jl
fail() { cat inputs.log; echo "FAIL  $1"; exit 1; }
host=(Threads.nthreads\(\) Threads.maxthreadid\(\) Threads.nthreadpools\(\) Threads.ngcthreads\(\)
      Sys.CPU_THREADS Sys.CPU_NAME Sys.cpu_info\(\) Sys.free_memory\(\) Sys.total_memory\(\)
      Sys.uptime\(\) Sys.loadavg\(\) Base.JLOptions\(\) versioninfo\(\))
for expr in "${host[@]}"; do
  name=${expr##*.}; name=${name%()}
  printf 'using InteractiveUtils\nconst WORKERS = %s\nchunk(n::Int64) = cld(n, WORKERS)\n' "$expr" > Host.jl
  if $JULIA --startup-file=no --project=@stdlib "$importer" --call "$PWD/Host.jl" "$PWD/Host.jl" 'chunk(100)' > inputs.log 2>&1 ||
     ! grep -q "Host.jl:2: .*cannot track .*$name" inputs.log; then fail "load-time $expr"; fi
done
echo 'ok    host information at load time'
cat > Host.jl <<'EOF'
using InteractiveUtils
import Base.Sys: CPU_THREADS as cpus
module Alpha
helper(x::Int64) = x + 1
end
plusone(x::Int64) = Alpha.helper(x)
workers() = Threads.nthreads()
chunk(n::Int64) = cld(n, workers())
alias_cores() = cpus
cpu_name() = getfield(Sys, :CPU_NAME)
EOF
for expr in "${host[@]}"; do
  name=${expr##*.}; name=${name%()}
  printf 'read_%s() = %s\n' "$name" "$expr" >> Host.jl
done
cat > Host.lean <<'EOF'
import Julia2Lean
import_julia "Host.jl"
#check Alpha.helper.agrees
example (n : Int64) : plusone n = Alpha.helper n := rfl
example (n : Int64) : Alpha.helper n = n + 1 := rfl
EOF
lake env lean Host.lean > inputs.log 2>&1 || fail 'functions inside a module'
for expr in "${host[@]}"; do
  name=${expr##*.}; name=${name%()}
  grep -Eq "read_$name.*not imported: .*${name}" inputs.log || fail "call-time $expr"
done
grep -Eq 'chunk.*not imported: .*nthreads' inputs.log || fail 'thread count through a helper'
grep -Eq 'alias_cores.*not imported: .*CPU_THREADS' inputs.log || fail 'core count through an imported alias'
grep -Eq 'cpu_name.*not imported: .*CPU_NAME' inputs.log || fail 'CPU name through getfield'
echo 'ok    module functions import and host-dependent methods are refused'
bash "$root/tests/import/packages/sampling.sh"
