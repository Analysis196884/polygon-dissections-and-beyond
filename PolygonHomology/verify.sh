#!/usr/bin/env bash
# Run inside Lake's environment, but build all project modules in a fresh dir.
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${1:-} != --in-lake ]]; then
  exec lake env bash ./verify.sh --in-lake
fi
work="$(mktemp -d ./.check.XXXXXX)"
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/PolygonHomology"
export LEAN_PATH="$PWD/$work:${LEAN_PATH:-}"
lean --version
while read -r kw mod; do
  [[ "$kw" == import && "$mod" == PolygonHomology.* ]] || continue
  src="${mod//.//}"
  printf 'Checking %s\n' "$mod"
  lean -DwarningAsError=true -o "$work/$src.olean" "$src.lean"
done < PolygonHomology.lean
for src in PolygonHomology/*.lean; do
  [[ -f "$work/${src%.lean}.olean" ]] || { echo "Unlisted source $src" >&2; exit 1; }
done
lean -DwarningAsError=true -o "$work/PolygonHomology.olean" PolygonHomology.lean
lean -DwarningAsError=true Audit.lean
echo 'All checks passed.'
