#!/usr/bin/env bash
# Regenerate the Lean extraction of the Rust protocol (Charon + Aeneas),
# the Rust analogue of re-vendoring the Thales TS output.
#
# Charon and Aeneas are pinned to compatible revisions (Charon must match
# the LLBC version Aeneas expects: charon 0.1.212 <-> this Aeneas).
#   CHARON=...  AENEAS=...  ./extract.sh
# By default they are built from this repository's pinned flake (`..#charon`, `..#aeneas`).
# Override with CHARON=... AENEAS=... ./extract.sh if already on PATH or elsewhere.
set -euo pipefail
cd "$(dirname "$0")"

if [ -z "${CHARON:-}" ]; then
  if command -v charon >/dev/null 2>&1; then
    CHARON=$(command -v charon)
  else
    CHARON="$(nix build --no-link --print-out-paths ..#charon)/bin/charon"
  fi
fi
if [ -z "${AENEAS:-}" ]; then
  if command -v aeneas >/dev/null 2>&1; then
    AENEAS=$(command -v aeneas)
  else
    AENEAS="$(nix build --no-link --print-out-paths ..#aeneas)/bin/aeneas"
  fi
fi

"$CHARON" cargo --preset=aeneas
mkdir -p lean-out
"$AENEAS" molt_petit.llbc -backend lean -dest lean-out

# Vendor into the Lean project with a header (see Spec/Rust.lean).
{
  sed -n '1,/^-\/$/p' ../Spec/Rust.lean   # keep the existing vendor header
  cat lean-out/MoltPetit.lean
} > ../Spec/Rust.lean.new
mv ../Spec/Rust.lean.new ../Spec/Rust.lean
echo "Regenerated Spec/Rust.lean"
