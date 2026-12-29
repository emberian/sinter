#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail

# Build both images once on Linux. Copy the artifact directory to macOS
# and pass the Linux trace as the optional second argument there.
out=${1:-vat-artifacts}
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64)
    lake build sinter-emit-vat
    .lake/build/bin/sinter-emit-vat "$out"
    lake env lean -DwarningAsError=true "$out/VatCert.lean"
    image=libsinter_vat.so
    trace=x86_64.trace
    readelf -d "$out/$image" > "$out/elf.dynamic"
    if grep -q '(NEEDED)' "$out/elf.dynamic"; then exit 1; fi
    ;;
  Darwin-arm64)
    image=libsinter_vat.dylib
    trace=arm64.trace
    codesign -s - -f "$out/$image"
    codesign --verify "$out/$image"
    otool -L "$out/$image"
    ;;
  *) echo "Requires x86-64 Linux or arm64 macOS" >&2; exit 2 ;;
esac
cc -O3 -std=c11 -Wall -Wextra -Werror -pthread tests/vat_native_gate.c \
  -o "$out/gate-$(uname -m)" -ldl
(
  cd "$out"
  gate="./gate-$(uname -m)"
  "$gate" "./$image" "$trace"
  "$gate" "./$image" vat.scene "$trace.full" 1
  "$gate" "./$image" vat.slice "$trace.sliced" 6263
  cmp "$trace.full" "$trace.sliced"
)
if [[ -n ${2:-} ]]; then
  cmp "$out/$trace" "$2"
  echo "All 10000 frame digests match."
fi
