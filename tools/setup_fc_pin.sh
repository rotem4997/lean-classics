#!/usr/bin/env bash
# Create a formal-conjectures worktree at a given commit that reuses an existing package build.
# Usage: setup_fc_pin.sh <formal-conjectures clone> <commit> <dest> <dir with built .lake/packages>
# Then: cd <dest> && lake build 'FormalConjectures.<Path>' (only that module and its deps build).
set -euo pipefail
src=$1; commit=$2; dest=$3; pkgs=$4
git -C "$src" fetch -q origin "$commit" 2>/dev/null || true
git -C "$src" worktree add -q "$dest" "$commit"
mkdir -p "$dest/.lake"
ln -sfn "$(realpath "$pkgs")/.lake/packages" "$dest/.lake/packages"
diff <(grep -A2 '"name": "mathlib"' "$dest/lake-manifest.json" | grep rev) \
     <(grep -A2 '"name": "mathlib"' "$pkgs/lake-manifest.json" | grep rev) >/dev/null \
  || echo "WARNING: Mathlib revs differ; the shared packages may not match this pin"
echo "ready: $dest"
