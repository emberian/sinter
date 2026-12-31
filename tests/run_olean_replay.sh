#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
dir=$(mktemp -d)
trap 'rm -r "$dir"' EXIT
cat > "$dir/Sample.lean" <<'SAMPLE'
def idNat (x : Nat) := x
def poly {α : Type} (x : α) := x
def erasedAfter (x : Nat) (_ : True) := x
def answer : Nat := 42
def leftNat (x _y : Nat) := x
def changed (x : Nat) := x + 1
SAMPLE
lake env lean --root="$dir" -o "$dir/Sample.olean" "$dir/Sample.lean"
lake env lean --run tests/OleanReplay.lean "$dir/Sample.olean" "$dir"
lake env lean --run tests/Arm64Link.lean "$dir/Sample.olean"
for f in idNat poly erasedAfter; do
  chmod +x "$dir/$f"
  for n in 0 1 42 4611686018427387903; do
    value=$(timeout 4 "$dir/$f" "$n")
    [[ "$value" == "$n" ]] || { echo "$f $n printed $value" >&2; exit 1; }
  done
done
echo 'PASS .olean projection recognition, relocation, linked Arm execution and ELF launch'
