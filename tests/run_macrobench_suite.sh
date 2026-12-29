#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $(uname -sm) != 'Linux x86_64' || $# -lt 2 ]]; then
    echo "usage (Linux x86-64) $0 {build|run} OUT [workload ...]" >&2
    exit 2
fi
case "$1" in
    build)
        lake build sinterc
        export LEAN_SYSROOT="$(lake env lean --print-prefix)"
        mkdir -p "$2"
        cc -O2 -DNDEBUG -Wall -Werror -isystem "$LEAN_SYSROOT/include" tests/macrobench/host.c -ldl -o "$2/host"
        ;;
    run)
        : "${LEAN_SYSROOT:=$HOME/.elan/toolchains/$(sed 's|/|--|g;s|:|---|g' lean-toolchain)}"
        export LD_LIBRARY_PATH="$LEAN_SYSROOT/lib/lean${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
        ulimit -s unlimited
        ;;
    *) exit 2 ;;
esac
exec python3 tests/macrobench/suite.py "$@"
