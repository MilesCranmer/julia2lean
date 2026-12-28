#!/usr/bin/env bash
# Usage: scripts/generate.sh [NAME...]
# Translate examples/NAME.jl for each NAME (default: every example) into Gen/ and
# Replays/. Set JULIA to use a Julia 1.13.3 other than `julia +1.13.3`.
set -euo pipefail
cd "$(dirname "$0")/.."
read -r -a julia <<< "${JULIA:-julia +1.13.3}"
if [ $# -eq 0 ]; then
  for script in examples/*.jl; do set -- "$@" "$(basename "$script" .jl)"; done
fi
for name in "$@"; do
  [ -f "examples/$name.jl" ] || { echo "scripts/generate.sh: no examples/$name.jl" >&2; exit 2; }
done
"${julia[@]}" --startup-file=no -e 'VERSION == v"1.13.3" || error("need Julia 1.13.3, not $VERSION")'
for name in "$@"; do
  case $name in
    canaries) world=Canary ;;
    *) world=$(tr '[:lower:]' '[:upper:]' <<< "${name:0:1}")${name:1} ;;
  esac
  rm -rf "Gen/$world" "Replays/$world"
  "${julia[@]}" --startup-file=no translator/translate.jl "examples/$name.jl" "$world"
done
