#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run on Linux x86-64 with a built worker and the patched kernel.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
fork=$(realpath "${LEAN_SINTER:?set LEAN_SINTER to the patched lean4-sinter executable}")
worker=$(realpath "${SINTERC:-$(dirname "$fork")/../providers/bin/sinterc}")
stock=$(lean --print-prefix)
[[ $("$stock/bin/lean" --githash) == 6be762c4573d467cf3159beda61a8e74cc269a36 ]]
[[ $("$fork" --githash) == "$("$stock/bin/lean" --githash)" ]]
out=$(mktemp -d "${TMPDIR:-.lake}/open-conversion-XXXXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/tests/decide"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean:$stock/lib/lean" LEAN_NUM_THREADS=1
unset LEAN_SINTER_WORKER LEAN_SINTER_FUEL LEAN_SINTER_TRACE LEAN_SINTER_TRUST_WORKER
export LEAN_SINTER_META_LIB=''
for mod in Inputs OpenSupport Open; do
    "$stock/bin/lean" -j1 -o "$out/tests/decide/$mod.olean" "tests/decide/$mod.lean"
done
"$stock/bin/lean" --run tests/decide/OpenFrames.lean "$out"
python3 - "$worker" "$out" <<'PY'
import pathlib, subprocess, sys
worker, out = sys.argv[1:]
def query(files, expected):
    frames = [pathlib.Path(out, f).read_bytes() for f in files.split()]
    data = b''.join(str(len(f)).encode() + b'\n' + f for f in frames)
    reply = subprocess.check_output([worker, 'decide-worker'], input=data, timeout=15)
    assert reply == b''.join(b'R2' + bytes([c]) + b'\n' for c in expected), (files, reply)
query('first delta local mismatch delta', b'===?=')
query('first first delta', b'=!')
query('first closed', b'=!')
query('local other', b'=?')
for name in ('loose', 'bad', 'missing', 'delta'):
    query(name, b'!')
PY
negative() {
    local engine=$1 log=$2
    if "$engine" -j1 tests/decide/OpenNegative.lean >"$log" 2>&1; then
        echo "accepted a false conversion" >&2
        exit 1
    fi
    for name in differentTail differentLists offByOne differentLiterals wrongThreshold hiddenAxiom hiddenOpaque notAppend; do
        grep -Fq "(kernel) declaration type mismatch, 'OpenKernel.$name'" "$log" || { cat "$log"; exit 1; }
    done
}
negative "$stock/bin/lean" "$out/stock"
export LEAN_SINTER_WORKER="$worker" LEAN_SINTER_TRUST_WORKER=1 LEAN_SINTER_TRACE=1
for budget in 512 0; do
    export LEAN_SINTER_FUEL=$budget
    "$fork" -j1 -o "$out/tests/decide/Open.olean" tests/decide/Open.lean >"$out/log" 2>&1
    cat "$out/log"
    [[ $(grep -c 'sinter: open equal ' "$out/log") -ge 4 ]]
    if [[ $budget == 0 ]]; then [[ $(grep -c 'sinter: open equal ' "$out/log") == 7 ]]; fi
    grep -q 'sinter: open readback=true delta=0' "$out/log"
    ! grep -q 'sinter: open fallback' "$out/log" || exit 1
    "$stock/bin/leanchecker" --verbose tests.decide.Open | grep -Fx 'replaying tests.decide.Open'
done
negative "$fork" "$out/wrong"
[[ $(grep -c 'sinter: open readback=false' "$out/wrong") -ge 6 ]]
grep -q 'sinter: rejected Reflection.uncertain' "$out/wrong"
grep -q 'sinter: rejected Reflection.sealed' "$out/wrong"
if grep -q 'sinter: open equal ' "$out/wrong"; then exit 1; fi
# In diagnostic mode an old Boolean response is never an equality witness.
# An external responder cannot settle even a well-formed equality.
cat > "$out/responder" <<'PY'
#!/usr/bin/env python3
import os, sys
stream = sys.stdin.buffer
while line := stream.readline():
    stream.read(int(line))
    print(os.environ['ANSWER'], flush=True)
PY
chmod +x "$out/responder"
export LEAN_SINTER_WORKER="$(realpath "$out/responder")" ANSWER=R21 LEAN_SINTER_TRUST_WORKER=0
negative "$fork" "$out/legacy"
grep -q 'worker refusal or malformed reply' "$out/legacy"
export ANSWER=R2=
negative "$fork" "$out/replay"
grep -q 'sinter: open worker disagrees with kernel' "$out/replay"
export LEAN_SINTER_TRUST_WORKER=1
negative "$fork" "$out/substitute"
grep -q 'sinter: refusing unbundled worker' "$out/substitute"
echo 'PASS open kernel conversion, refusal, protocol isolation and stock replay'
