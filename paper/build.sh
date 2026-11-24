#!/usr/bin/env bash
# Build molt.pdf via TeX Live from nixpkgs — no system LaTeX needed.
set -e
cd "$(dirname "$0")"
# Record the commit this PDF is built from (printed at the end of the paper
# and stored in the PDF metadata); "-dirty" marks uncommitted changes.
rev=$(git rev-parse --short=8 HEAD 2>/dev/null || echo unknown)
if [ "$rev" != unknown ] && [ -n "$(git status --porcelain -- . ../Spec ../Paper 2>/dev/null)" ]; then
  rev="$rev-dirty"
fi
printf '\\newcommand{\\moltbuild}{%s}\n' "$rev" > buildinfo.tex
if command -v latexmk >/dev/null 2>&1; then
  latexmk -pdf -interaction=nonstopmode -halt-on-error molt.tex
elif [ -x /nix/store/xwg31kngm9c3p4cgqhjhyc0hzb8i24ji-texlive-2025-r78234-final-env/bin/latexmk ]; then
  nix-run /nix/store/xwg31kngm9c3p4cgqhjhyc0hzb8i24ji-texlive-2025-r78234-final-env/bin/latexmk -pdf -interaction=nonstopmode -halt-on-error molt.tex
else
  nix-run nix shell github:NixOS/nixpkgs/c27cdad491a991b11ed731760aa2ef8db0cb0410#texliveMedium --command latexmk -pdf -interaction=nonstopmode -halt-on-error molt.tex
fi
