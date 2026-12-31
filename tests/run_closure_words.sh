#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run from the repository root on Linux x86-64 after building sinterc.
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
out=${1:-build/closure-words}
mkdir -p "$out"
p="$(lean --print-prefix)/lib/lean/Init"
lean -o "$out/ClosureWords.olean" tests/ClosureWords.lean
for entry in closureWord closureResult attachedField; do
  .lake/build/bin/sinterc compile-olean \
    "$p"/{Prelude,Core,GetElem,Data/UInt/Basic,Data/UInt/BasicAux,Data/Array/Basic,Data/List/Basic,Data/List/BasicAux,Control/Id}.olean \
    --private-olean "$p/Data/Option/Attach.olean" \
    "$out/ClosureWords.olean" --entry "$entry" --allow-partial --sandbox-heap \
    --target x86_64 --verify --exe -o "$out/$entry"
  for n in 41 42 255 258 65535 65538; do
    case $entry in
      closureWord)   expected=$(( (n + n % 2) % 65536 )) ;;
      closureResult) expected=$(( (n + n % 2) % 256 )) ;;
      attachedField) expected=$(( n + 1 )) ;;
    esac
    actual=$("$out/$entry" "$n")
    if [[ "$actual" != "$expected" ]]; then
      echo "$entry($n) returned $actual, expected $expected" >&2
      exit 1
    fi
  done
done
