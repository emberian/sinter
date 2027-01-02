#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Native teardown must finish after printing, even for a broad release frontier.
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
compiler=$(realpath "${1:-.lake/build/bin/sinterc}")
lib=$(lean --print-prefix)/lib/lean
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
ulimit -c 0
find "$lib"/{Init,Std}{,.olean} -name '*.olean' | LC_ALL=C sort > "$d/libs"
cat > "$d/Release.lean" <<'LEAN'
@[noinline] def cells : Nat → Array (List Nat) → Array (List Nat)
  | 0, a => a
  | n+1, a => cells n (a.push [n])
def fan (n : Nat) : Nat := (cells n (Array.mkEmpty n)).size

@[noinline] def pairs : Nat → Array (List Nat) → Array (List Nat)
  | 0, a => a
  | n+1, a =>
    let t := [n]
    pairs n ((a.push t).push t)
def grouped (n : Nat) : Nat :=
  let a := pairs (n / 2) (Array.mkEmpty n)
  (if n % 2 == 0 then a else a.push [n]).size
LEAN
lean -R "$d" -o "$d/Release.olean" "$d/Release.lean"
for mode in fan grouped; do
  "$compiler" compile-olean --lib-list "$d/libs" "$d/Release.olean" --entry "$mode" \
    --exe --verify --no-catalog --jobs 2 -o "$d/$mode"
  # The old mapping reserved six words before its first queue slot.
  cap=$((32 * 1024 * 1024 / 8 - 6))
  if [[ $mode == grouped ]]; then cap=$((cap*2)); fi
  for n in 0 $((cap-1)) "$cap" $((cap+1)) $((cap+2)); do
    timeout 15 "$d/$mode" "$n" > "$d/result"
    grep -Fxq "$n" "$d/result"
  done
done
echo 'PASS native release of distinct and shared array elements'
