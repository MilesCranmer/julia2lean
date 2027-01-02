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
      Sys.free_physical_memory\(\) Sys.maxrss\(\) Sys.uptime\(\) Sys.loadavg\(\) Base.JLOptions\(\) versioninfo\(\)
      Base.get_world_counter\(\))
for expr in "${host[@]}"; do
  name=${expr##*.}; name=${name%()}
  printf 'using InteractiveUtils\nconst WORKERS = %s\nchunk(n::Int64) = cld(n, WORKERS)\n' "$expr" > Host.jl
  if $JULIA --startup-file=no --project=@stdlib "$importer" --call "$PWD/Host.jl" "$PWD/Host.jl" 'chunk(100)' > inputs.log 2>&1 ||
     ! grep -q "Host.jl:2: .*cannot track .*$name" inputs.log; then fail "load-time $expr"; fi
done
echo 'ok    host information at load time'
generators=('@generated function f(x::Int64); n = Sys.CPU_THREADS; :(x + $n); end'
            '@generated f(x::Int64) = :(x + $(Sys.CPU_THREADS))'
            'function f(x::Int64); if @generated; n = Sys.CPU_THREADS; :(x + $n); else; x; end; end'
            'macro m(); :($(Sys.CPU_THREADS)); end; f(x::Int64) = x + @m'
            '@eval f(x::Int64) = x + $(Sys.CPU_THREADS)'
            'eval(:(const N = Sys.CPU_THREADS)); f(x::Int64) = x + N')
for code in "${generators[@]}"; do
  echo "$code" > Host.jl
  if $JULIA --startup-file=no --project=@stdlib "$importer" --call "$PWD/Host.jl" "$PWD/Host.jl" 'f(1)' > inputs.log 2>&1 ||
     ! grep -q 'Host.jl:1: .*cannot track .CPU_THREADS' inputs.log; then fail "$code"; fi
done
echo 'ok    host information in generators, macros and eval'
cat > Host.jl <<'EOF'
using InteractiveUtils
import Base.Sys: CPU_THREADS as cpus
module Alpha
helper(x::Int64) = x + 1
end
module Constants
const a = 11
const b = 12
const c = 13
const c = 14
end
module Imported
import ..Constants: a as renamed
end
import .Imported: renamed as twice
using .Constants: b as alias_b
import .Constants: c as current
module Inner
const limit = 1
const maximum_limit = 2
step_size(x::Int64) = x + 1
big_step(x::Int64) = x + 100
end
module Api
import ..Inner: maximum_limit as limit, big_step as step_size
import Base.Sys: CPU_THREADS as cores
export limit, step_size, cores
end
using .Api
rare_limit(x::Int64) = x == 987654321 ? limit : 0
rare_step(x::Int64) = x == 987654321 ? step_size(x) : 0
exported_cores() = cores
through_imports() = twice
through_using() = alias_b
through_redefinition() = current
plusone(x::Int64) = Alpha.helper(x)
workers() = Threads.nthreads()
chunk(n::Int64) = cld(n, workers())
alias_cores() = cpus
cpu_name() = getfield(Sys, :CPU_NAME)
c_world() = Int(ccall(:jl_get_world_counter, UInt, ()))
c_age() = Int(ccall(:jl_get_tls_world_age, UInt, ()))
c_options() = Int(unsafe_load(cglobal(:jl_options, Int8)))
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
example : through_imports = 11 := rfl
example : through_using = 12 := rfl
example : through_redefinition = 14 := rfl
example : rare_limit 987654321 = 2 := by decide
example : rare_step 987654321 = 987654421 := by decide
EOF
lake env lean Host.lean > inputs.log 2>&1 || fail 'functions inside a module'
for expr in "${host[@]}"; do
  name=${expr##*.}; name=${name%()}
  grep -Eq "read_$name.*not imported: .*${name}" inputs.log || fail "call-time $expr"
done
grep -Eq 'chunk.*not imported: .*nthreads' inputs.log || fail 'thread count through a helper'
grep -Eq 'alias_cores.*not imported: .*CPU_THREADS' inputs.log || fail 'core count through an imported alias'
grep -Eq 'exported_cores.*not imported: .*CPU_THREADS' inputs.log || fail 'core count through an exported alias'
grep -Eq 'cpu_name.*not imported: .*CPU_NAME' inputs.log || fail 'CPU name through getfield'
for name in world:jl_get_world_counter age:jl_get_tls_world_age options:jl_options; do
  grep -Eq "c_${name%:*}.*not imported: .*${name#*:}" inputs.log || fail "the C library's ${name#*:}"
done
echo 'ok    module functions import and host-dependent methods are refused'
cat > Sessions.jl <<'EOF'
const H = Int(hash(Ref(0)) % 1000003)
const T = Int(ccall(:jl_hrtime, UInt64, ()) % 1000)
const C = Int(Base.cumulative_compile_time_ns()[1] % 1000003)
const IDS = IdDict{Any, Int}(Ref(i) => i for i in 1:9)
module Inner
const K = Int(hash(Ref(0)) % 1000003)
end
# Both processes of an import run on one machine, but with other settings.
const CORES = getglobal(Sys, Symbol("CPU_", "THREADS"))::Int
const THREADS = getglobal(Threads, Symbol("n", "threads"))()
const USER = hash(get(getglobal(Base, Symbol("E", "NV")), "USER", ""))
const VARIABLES = length(getglobal(Base, Symbol("E", "NV")))
@generated cores(x::Int) = :(x + $(getglobal(Sys, Symbol("CPU_", "THREADS"))))
@eval literal(x::Int) = x == 987654321 ? $(Int(hash(Ref(0)) % 1000003)) : 0
@generated generated(x::Int) = :(x + $(Int(ccall(:jl_hrtime, UInt64, ()) % 1000003)))
hashed(x::Int) = x == 987654321 ? H : 0
clock(x::Int) = x == 987654321 ? T : 0
compiled(x::Int) = x == 987654321 ? C : 0
ids(x::Int) = x == 987654321 ? length(IDS) : 0
inner(x::Int) = x == 987654321 ? Inner.K : 0
load_cores(x::Int) = x == 987654321 ? CORES : 0
load_threads(x::Int) = x == 987654321 ? THREADS : 0
load_user(x::Int) = x == 987654321 ? USER : UInt(0)
load_variables(x::Int) = x == 987654321 ? VARIABLES : 0
EOF
printf 'import Julia2Lean\nimport_julia "Sessions.jl"\n' > Sessions.lean
if lake env lean Sessions.lean > inputs.log 2>&1; then fail 'constants of one session'; fi
for name in H T C IDS Inner.K CORES THREADS USER VARIABLES; do
  grep -q "\`$name\` has another value in every Julia session" inputs.log || fail "the constant $name of one session"
done
for name in literal generated cores; do
  grep -q "the code of \`$name(.*is different in every Julia session" inputs.log || fail "the code of $name of one session"
done
echo 'ok    constants and code that differ between two sessions are refused'
cat > Sessions.jl <<'EOF'
struct Point; x::Int; y::Int; end
module Shapes
struct Square; side::Int; end
struct Unit end
const UNIT = Square(1)
end
const TABLE = Dict(:a => 1, :b => 2)
const V = [1, 2, 3]
const S = Set([3, 1, 2])
const P = (1.5, "x")
const ORIGIN = Point(0, 7)
const RAW = "\xff"
# Both have memory that nothing has written.
const SQUARES = Dict(i => i^2 for i in 1:150)
const ODD = Int[]
foreach(i -> push!(ODD, 2i - 1), 1:300)
const add = let n = 3; x -> x + n; end
const UNUSED = Int(hash(Ref(0)) % 1000003)
for n in (1, 2)
    @eval $(Symbol(:plus, n))(x::Int) = x + $n
end
@generated twice(x::Int) = :(x + x)
table() = TABLE[:b]
squares() = length(SQUARES)
odd(x::Int) = length(ODD) + x
third(x::Int) = V[3] + x
member() = 3 in S
half() = P[1]
height(x::Int) = ORIGIN.y + x
side(x::Int) = Shapes.UNIT.side + x
added(x::Int) = add(x)
raw() = ncodeunits(RAW)
bytes(s::String) = ncodeunits(s)
identity_hash() = objectid(Shapes.Unit)
EOF
cat > Sessions.lean <<'EOF'
import Julia2Lean
import_julia "Sessions.jl"
example (n : Int64) : height n = 7 + n := rfl
example (n : Int64) : side n = 1 + n := rfl
example (n : Int64) : added n = n + 3 := rfl
example (n : Int64) : plus2 n = n + 2 := rfl
example (n : Int64) : twice n = n + n := rfl
example : raw = 1 := rfl
#check half.agrees
#check bytes.agrees
EOF
lake env lean Sessions.lean > inputs.log 2>&1 || fail 'constants that are the same in every session'
# The constants are accepted, but no method may read an object that other code can change.
for name in table squares odd third member; do
  grep -q "$name(.*not imported: .*it uses a mutable global object" inputs.log || fail "the mutable constant that $name reads"
done
grep -q 'identity_hash.*not imported' inputs.log || fail 'the identity of a type in a new module'
echo 'ok    constants that are the same in every session import'
bash "$root/tests/import/packages/sampling.sh"
