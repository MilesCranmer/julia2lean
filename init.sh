#!/bin/sh
set -eu

if [ -e lean ] || [ -L lean ]; then
  echo "lean/ already exists. Remove or rename it first." >&2
  exit 1
fi

julia=${JULIA:-julia +1.13.3}
missing=0
if ! command -v lake >/dev/null 2>&1; then
  echo "lake is not installed. Install Lean with:" >&2
  echo "  curl -fsSL https://elan.lean-lang.org/elan-init.sh | sh" >&2
  missing=1
fi
if $julia --version </dev/null 2>/dev/null | grep -Fq '1.13.3'; then
  :
elif [ -n "${JULIA:-}" ]; then
  echo "JULIA=\"$JULIA\" does not run Julia 1.13.3." >&2
  missing=1
elif ! command -v juliaup >/dev/null 2>&1; then
  echo "juliaup is not installed. Install it with:" >&2
  echo "  curl -fsSL https://install.julialang.org | sh" >&2
  missing=1
else
  echo "Julia 1.13.3 is not installed. Install it with:" >&2
  echo "  juliaup add 1.13.3" >&2
  missing=1
fi
[ "$missing" -eq 0 ] || exit 1

pkg=""
if [ -f Project.toml ]; then
  pkg=$($julia --startup-file=no -e '
    using TOML
    p = TOML.parsefile("Project.toml")
    if haskey(p, "name") && haskey(p, "uuid")
      print(p["name"])
    end
  ' </dev/null)
fi

cleanup() { rm -rf lean; }
mkdir lean
trap cleanup EXIT
trap 'cleanup; exit 130' INT
trap 'cleanup; exit 143' TERM

printf 'leanprover/lean4:v4.34.1\n' > lean/lean-toolchain
printf '.lake/\n' > lean/.gitignore

if [ -n "$pkg" ]; then
  (cd lean && $julia --startup-file=no --project=. -e 'using Pkg; Pkg.develop(path="..")' </dev/null)
  cat > lean/functions.jl <<EOF
using $pkg

# Every argument needs a concrete type.
double(x::Int) = 2x
EOF
else
  cat > lean/functions.jl <<'EOF'
# Every argument needs a concrete type.
double(x::Int) = 2x
EOF
fi

cat > lean/Functions.lean <<'EOF'
import Julia2Lean
import_julia "functions.jl"
EOF

cat > lean/Laws.lean <<'EOF'
import Functions

#print double

theorem double_eq (x : Int64) : double x = x + x := by
  unfold double; grind

-- Remove the dashes below to see the counterexample.
-- example (x : Int64) : x > 0 → double x > x := by refute
EOF

cat > lean/lakefile.toml <<'EOF'
name = "laws"
defaultTargets = ["Laws"]

[[require]]
name = "julia2lean"
git = "https://github.com/MilesCranmer/julia2lean"

[[input_file]]
name = "functions.jl"
EOF

if [ -n "$pkg" ]; then
  needs='"functions.jl", "Project.toml", "Manifest.toml", "package_project"'
  cat >> lean/lakefile.toml <<'EOF'

[[input_file]]
name = "Project.toml"

[[input_file]]
name = "Manifest.toml"

[[input_file]]
name = "package_project"
path = "../Project.toml"
EOF
  if [ -d src ]; then
    needs="$needs, \"src\""
    cat >> lean/lakefile.toml <<'EOF'

[[input_dir]]
name = "src"
path = "../src"
EOF
  fi
  if [ -d ext ]; then
    needs="$needs, \"ext\""
    cat >> lean/lakefile.toml <<'EOF'

[[input_dir]]
name = "ext"
path = "../ext"
EOF
  fi
else
  needs='"functions.jl"'
fi

cat >> lean/lakefile.toml <<EOF

[[lean_lib]]
name = "Functions"
needs = [$needs]

[[lean_lib]]
name = "Laws"
EOF

trap - EXIT INT TERM

cat <<'EOF'
Created lean/:
  lean/functions.jl    Julia functions to verify (concrete argument types)
  lean/Functions.lean  imports functions.jl into Lean
  lean/Laws.lean       laws and proofs about those functions

Run:
  cd lean && lake build
EOF
