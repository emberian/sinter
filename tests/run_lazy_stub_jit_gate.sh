#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $(uname -sm) != "Linux x86_64" ]]; then
  printf '%s\n' "The native lazy JIT gate requires Linux x86-64." >&2
  exit 1
fi
lake build Sinter.Jit.LazyStubJit Sinter.Jit.LazyStubJitTest
lake env lean --run Sinter/Jit/LazyStubJitTest.lean --bench "${1:-3}"
