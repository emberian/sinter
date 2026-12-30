#!/bin/sh
# SPDX-License-Identifier: AGPL-3.0-only
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake build sinter-atomic-native sinter-atomic-frontend
.lake/build/bin/sinter-atomic-native "$out"
cc -std=c11 -Wall -Wextra -Werror -O2 -pthread tests/atomic_pthreads.c -ldl -o "$out/stress"
"$out/stress" "$out/atomic.so"
node tests/atomic_threads.js "$out/atomic.wasm"
.lake/build/bin/sinter-atomic-frontend
