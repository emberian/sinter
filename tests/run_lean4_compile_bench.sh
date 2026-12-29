#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Build on Linux. Run the resulting directory independently on either host.
set -euo pipefail
cd "$(dirname "$0")/.."
phase=${1:-run}
out=${2:-build/lean4_compile_bench}
case "$(uname -sm):$phase" in
  "Linux x86_64:compile"|"Linux x86_64:reference"|"Linux x86_64:sinter")
    mkdir -p "$out"
    if [[ $phase != reference ]]; then
      lake build sinterc Sinter.Frontend.ExecutableChecks Sinter.Runtime.AllocatorChecks Sinter.Runtime.ArrayChecks Sinter.Runtime.DrainChecks Sinter.Perceus.CheckPerceusSim Sinter.Perceus.LowerSsaSim
    fi
    export LEAN_SYSROOT="$(lake env lean --print-prefix)"
    ;;
  "Linux x86_64:run")
    cc -O2 -Wall -Wextra -Werror tests/lean4_compile_bench/host.c -ldl -o "$out/host"
    ;;
  "Darwin arm64:run")
    clang -O2 -Wall -Wextra -Werror tests/lean4_compile_bench/host.c -o "$out/host"
    ;;
  *) echo "usage: $0 {compile|reference|sinter|run} OUT [program ...]" >&2; exit 2 ;;
esac
shift "$(( $# >= 2 ? 2 : $# ))"
exec python3 tests/lean4_compile_bench/gate.py "$phase" "$out" "$@"
