#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
compiler=$(realpath "${SINTERC:-.lake/build/bin/sinterc}")
lean_bin=$(lean --print-prefix)/bin/lean
dir=$(mktemp -d)
trap 'rm -r "$dir"' EXIT
(
  cd "$dir"
  export LEAN_PATH="$dir"
  echo 'def echoNat (n : Nat) := n' > Base.lean
  echo 'def echoNat (n : Nat) := Nat.add n 5' > Other.lean
  printf 'import Base\ndef relay (n : Nat) := echoNat n\n' > Caller.lean
  for name in Base Other Caller; do "$lean_bin" -o "$name.olean" "$name.lean"; done
  "$compiler" compile-mod Base.olean -o Base.sinter.o
  "$compiler" compile-mod Other.olean -o Other.sinter.o
  "$compiler" compile-mod Caller.olean --deps Base.sinter.rmeta -o Caller.sinter.o
  "$compiler" link-mods Caller.sinter.o Base.sinter.o --entry relay -o relay
  "$compiler" link-mods Caller.sinter.o Other.sinter.o --entry relay -o replaced
  [[ $(./replaced 37) == 42 ]]
  for n in 0 1 37 4611686018427387903; do [[ $(./relay "$n") == "$n" ]]; done
)
lake env lean --run tests/ThinProjection.lean "$dir"
