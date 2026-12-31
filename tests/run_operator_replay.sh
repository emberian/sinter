#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == "Linux x86_64" ]] || exit 2
dir=$(mktemp -d)
trap 'rm -r "$dir"' EXIT
cat > "$dir/Operators.lean" <<'SAMPLE'
def plus (x y : Nat) := x + y
def minus (x y : Nat) := x - y
def times (x y : Nat) := x * y
def mixed (x y : Nat) := (x * y + 7) * (x - y)
def repeated (x y : Nat) := x * x + y * y
def shared (x y : Nat) := let t := x * y; t + t
def chain (x y z : Nat) := let a := x + y; let b := a * z; (a + b) * x
def swap (x y : Nat) := y - x
def offset (x : Nat) := x + 18446744073709551616
def three (x y z : Nat) := (x + y) * z
section
local instance custom : HAdd Nat Nat Nat := ⟨Nat.mul⟩
def shadow (x y : Nat) := x + y
end
@[instance_reducible] def other : Add Nat := ⟨Nat.sub⟩
def viaOther (x y : Nat) := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat other) x y
def unrelated (x : Nat) := x
SAMPLE
driver=(lake env lean)
if [[ -n "${LEAN_PATH:-}" ]]; then driver=(lean); fi
"${driver[@]}" --root="$dir" -o "$dir/Operators.olean" "$dir/Operators.lean"
"${driver[@]}" --run tests/OperatorReplay.lean "$dir/Operators.olean" "$dir"
chmod +x "$dir"/{plus,shadow,chain}
[[ $(timeout 4 "$dir/plus" 7 3) == 10 ]]
[[ $(timeout 4 "$dir/shadow" 7 3) == 21 ]]
[[ $(timeout 4 "$dir/chain" 3 4 5) == 126 ]]
echo "PASS fresh arithmetic ELF launches"
