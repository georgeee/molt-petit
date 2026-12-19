#!/usr/bin/env bash
# Build molt.pdf with latexmk: from PATH, else TeX Live from the pinned nixpkgs.
set -e
cd "$(dirname "$0")"
# Record the commit this PDF is built from (printed at the end of the paper
# and stored in the PDF metadata); "-dirty" marks uncommitted changes.
rev=$(git rev-parse --short=8 HEAD 2>/dev/null || echo unknown)
if [ "$rev" != unknown ] && [ -n "$(git status --porcelain -- . ../Spec ../Paper 2>/dev/null)" ]; then
  rev="$rev-dirty"
fi
printf '\\newcommand{\\moltbuild}{%s}\n' "$rev" > buildinfo.tex
if ! command -v latexmk >/dev/null 2>&1; then
  if command -v nix >/dev/null 2>&1; then
    # TeX Live from the same nixpkgs the flake pins.
    exec nix shell github:NixOS/nixpkgs/c27cdad491a991b11ed731760aa2ef8db0cb0410#texliveMedium \
      --command latexmk -pdf -interaction=nonstopmode -halt-on-error molt.tex
  fi
  echo "latexmk not found: install TeX Live (latexmk), or run inside nix develop" >&2
  exit 1
fi
latexmk -pdf -interaction=nonstopmode -halt-on-error molt.tex
