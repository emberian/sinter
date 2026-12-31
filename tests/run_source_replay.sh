#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
dir=$(mktemp -d)
trap 'rm -r "$dir"' EXIT
lake env lean --run tests/SourceReplay.lean "$dir"
chmod +x "$dir"/{identity,literal-*}
for n in 0 1 37 4611686018427387903; do
  value=$(timeout 4 "$dir/identity" "$n")
  [[ "$value" == "$n" ]] || { echo "identity $n printed $value" >&2; exit 1; }
done
# 32768 needs more than the one MOVZ described by the Arm certificate.
# The underlying x86 executable still has to run correctly.
for n in 0 42 32767 32768; do
  value=$(timeout 4 "$dir/literal-$n")
  [[ "$value" == "$n" ]] || { echo "literal $n printed $value" >&2; exit 1; }
done
echo 'PASS binary source replay, both CPU models and Linux ELF launch'
