#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
cp "$here/boundary_extract.v" "$here/emit_boundary_plan.ml" .
bash "$root/rocq.sh" compile -Q "$root/theories" RelationalParsing boundary_extract.v
export PATH="$HOME/.local/bin:$PATH"
opam exec --switch="${ROCQ_SWITCH:-ranvier-proofs}" -- ocamlopt -o emit boundary_desc.mli boundary_desc.ml emit_boundary_plan.ml
./emit > GeneratedBoundaryPlan.fs
case "${1:-}" in
  --check) cmp GeneratedBoundaryPlan.fs "$here/GeneratedBoundaryPlan.fs" ;;
  "") cp GeneratedBoundaryPlan.fs "$here/GeneratedBoundaryPlan.fs" ;;
  *) echo "usage: generate_boundary_plan.sh [--check]" >&2; exit 2 ;;
esac
