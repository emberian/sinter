#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run from the Sinter package root on Linux x86-64.
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || { echo 'Requires Linux x86-64' >&2; exit 1; }
lake build Sinter.Jit.OpenNbe Sinter.Jit.OpenNbeTest sinter-check-env
.lake/build/bin/sinter-check-env Sinter.Jit.OpenNbeTest
cli=${SINTERC:-.lake/build/bin/sinterc}
if [[ ! -x $cli ]]; then lake build sinterc; fi
out=$(mktemp -d "${TMPDIR:-.lake}/open-nbe-XXXXXXXX")
trap 'rm -rf "$out"' EXIT
lib=.lake/build/lib/lean/Sinter
lake env lean --run tests/real_apps_bench/Imports.lean Sinter.Jit.OpenNbe > "$out/imports"
grep -v '/Sinter/' "$out/imports" > "$out/init"
mapfile -t sinter < <(grep '/Sinter/' "$out/imports")
# The entry includes both the generic evaluator and elaborated prefix
# staging. This bounds compiler recursion, independently of evaluator fuel.
"$cli" compile-olean --fuel 4096 --lib-list "$out/init" "${sinter[@]}" "$lib/Jit/OpenNbeTest.olean" \
  --entry Sinter.Jit.OpenNbeTest.nativeBench --target x86_64 --exe --verify -o "$out/bench"
readelf -h "$out/bench" | grep 'Machine:.*X86-64'
python3 - "$out/bench" <<'PY'
import statistics
import subprocess
import sys
import time

def trial(mode, rounds, bound):
    start = time.perf_counter_ns()
    result = subprocess.check_output([sys.argv[1], str(mode), str(rounds), str(bound)], timeout=20)
    elapsed = time.perf_counter_ns() - start
    expected = rounds * (rounds + 1) // 2 if bound <= 1 else 0
    if result != f"{expected}\n".encode():
        raise SystemExit(f"mode={mode}, bound={bound}: expected {expected}, got {result!r}")
    return elapsed / rounds / 1000

names = ['tree WHNF', 'NbE reused prefix', 'NbE including decode']
samples = [[] for _ in names]
for mode in range(4):
    for bound in [0, 1, 2, 2**80]:
        trial(mode, 17, bound)
for rep in range(5):
    for index in range(len(names)):
        mode = (rep + index) % len(names)
        samples[mode].append(trial(mode, 2000, 1))
medians = [statistics.median(times) for times in samples]
for name, duration in zip(names, medians):
    print(f"{name}: {duration:.3f} us/query, {medians[0]/duration:.2f}x vs tree")
if medians[1] >= medians[0]:
    raise SystemExit("prefix reuse did not improve on tree WHNF")
PY
