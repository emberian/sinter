#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64. Run via lake env after building Sinter.Jit.OpenNetwork and sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ "$(uname -sm)" == "Linux x86_64" ]] || exit 2
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="${LEAN_PATH:-$PWD/.lake/build/lib/lean}"
lean -DwarningAsError=true -o "$out/OpenNetwork.olean" tests/OpenNetwork.lean
lean --run tests/real_apps_bench/Imports.lean Sinter.Jit.OpenNetwork >"$out/imports"
grep -v '/Sinter/' "$out/imports" >"$out/init"
mapfile -t sinter < <(grep '/Sinter/' "$out/imports")
"$cli" compile-olean --fuel 4096 --lib-list "$out/init" "${sinter[@]}" "$out/OpenNetwork.olean" \
  --entry Sinter.Jit.NetworkTest.answer --no-catalog --jobs 2 --target x86_64 \
  --exe --verify -o "$out/network" | tee "$out/build.log"
grep -q 'containsPartialDefs=false' "$out/build.log"
lean -DwarningAsError=true -o "$out/PartialProof.olean" tests/PartialProof.lean
for entry in answer layouts generic; do
  "$cli" compile-olean --fuel 4096 --lib-list "$out/init" "$out/PartialProof.olean" \
    --entry "PartialProof.$entry" --no-catalog --jobs 2 --target x86_64 \
    --exe --verify -o "$out/$entry" | tee "$out/$entry.log"
  grep -q 'containsPartialDefs=false' "$out/$entry.log"
done
python3 - "$out/network" "$out/answer" "$out/layouts" "$out/generic" <<'PY'
import subprocess, sys
for n, expected in [(0,5), (1,11), (2,0), (3,11), (4,5),
                    (10,1), (11,2), (12,0), (13,0), (1000,0)]:
    got = subprocess.check_output([sys.argv[1], str(n)], timeout=15)
    if got != f"{expected}\n".encode():
        raise SystemExit(f"{n} produced {got!r}, expected {expected}")
for n in (0, 1, 2, 3, 4, 5, 6, 7, 8, 32):
    got = subprocess.check_output([sys.argv[2], str(n)], timeout=15)
    expected = n + 1 if n <= 2 else 0
    if got != f"{expected}\n".encode():
        raise SystemExit(f"dependent closure at {n} produced {got!r}, expected {expected}")
    total = int(subprocess.check_output([sys.argv[3],str(n)],timeout=15))
    if total != 3*(n+19+2*(n%2)):
        raise SystemExit(f"closure layouts at {n} produced {total}")
    generic = int(subprocess.check_output([sys.argv[4],str(n)],timeout=15))
    if generic != 0:
        raise SystemExit(f"generic closure at {n} failed check {generic}")
print("PASS partial proof ABI")
print("PASS native wakeup, rollback branches, unresolved input and indexed cuts")
PY
