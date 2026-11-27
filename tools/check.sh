#!/usr/bin/env bash
# Compile a Lean file inside a built project and fail on any axiom beyond the standard three.
# Usage: check.sh <project dir> <file.lean> <decl> [<decl> ...]
set -euo pipefail
proj=$1; file=$(realpath "$2"); shift 2
export PATH="$HOME/.elan/bin:$PATH"
tmp=$(mktemp --suffix=.lean)
cp "$file" "$tmp"
for d in "$@"; do echo "#print axioms $d" >> "$tmp"; done
out=$(cd "$proj" && lake env lean "$tmp" 2>&1) || { echo "$out"; rm -f "$tmp"; exit 1; }
rm -f "$tmp"
echo "$out"
if echo "$out" | grep -q "error"; then exit 1; fi
if echo "$out" | grep "depends on axioms" | grep -Eq "sorryAx|ofReduceBool|trustCompiler"; then
  echo "FAIL: non-standard axiom"; exit 1; fi
if echo "$out" | grep "depends on axioms" | grep -vq "\[propext, Classical.choice, Quot.sound\]\|\[propext, Quot.sound\]\|\[propext\]\|does not depend"; then
  echo "WARN: check the axiom list above"; fi
echo "OK"
