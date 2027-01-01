#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64, via lake env after building sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
lean -DwarningAsError=true -o "$out/TraceShared.olean" tests/TraceShared.lean
lean --run tests/real_apps_bench/Imports.lean > "$out/init"
args=(compile-olean --lib-list "$out/init" "$out/TraceShared.olean"
      --exe --no-catalog --allow-partial --jobs 2 --verify)
for entry in shared exclusive immediate terminated unrelated uniqueRows aliases indexed dependent; do
  "$cli" "${args[@]}" --entry "TraceShared.$entry" -o "$out/$entry" |tee "$out/$entry.log"
done
# An unused diagnostic elsewhere in the same module cannot force this
# scalar entry through the process launcher.
grep -q '^CERTIFIED ' "$out/unrelated.log"
if "$cli" "${args[@]}" --entry TraceShared.dynamic -o "$out/dynamic" >"$out/dynamic.log" 2>&1; then
  echo 'expected an unsupported dynamic label to be refused' >&2
  exit 1
fi
grep -q 'unregisteredExtern dbgTraceIfShared' "$out/dynamic.log"
python3 - "$out" <<'PY'
from pathlib import Path
import subprocess, sys

root = Path(sys.argv[1])
for n in [0, 1, 2, 5, 17, 80]:
    def check(case, number, label="", copies=0):
        run = subprocess.run([root / case, str(n)], capture_output=True, timeout=10, check=True)
        expected = f"{number}\n".encode(), f"shared RC {label}\n".encode() * copies
        if (run.stdout, run.stderr) != expected:
            raise SystemExit(f"{case} at {n} returned {run.stdout!r}, stderr {run.stderr!r}")
    check("shared", 2*n+1, "reused α", 1)
    check("exclusive", n+1)
    check("immediate", n+1)
    check("terminated", 2*n+1, "left", 1)
    check("unrelated", n+2)
    check("uniqueRows", n*(n+1)//2)
    check("aliases", 18*n*n+n, "map", n)
    check("indexed", 18*n*n+n*(n-1)//2, "index", n)
    check("dependent", 18*n*n+n*(n-1)//2, "fin", n)
print("PASS sharing observations, diagnostics, snapshots and exclusive rows")
PY
