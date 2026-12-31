#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake env lean --run tests/decide/Large.lean "$out"
"$cli" decide "$out/full.sinterkv" --entry _sinterKernelGoal --expected true
"$cli" decide "$out/full.sinterkv" --entry bit0 --expected false
python3 - "$cli" "$out" <<'PY'
import os, pathlib, re, subprocess, sys
cli, root = sys.argv[1:]
def query(names, expected):
    src = bytearray()
    for name in names:
        frame = pathlib.Path(root, name + ".sinterkv").read_bytes()
        src.extend(f"{len(frame)}\n".encode() + frame)
    p = subprocess.run([cli, "decide-worker"], input=src, capture_output=True,
                       timeout=30, env=dict(os.environ, LEAN_SINTER_TRACE="1"))
    log = p.stderr.decode()
    print(log, end="")
    assert p.returncode == 0 and p.stdout == expected, (p.returncode, p.stdout)
    return log
log = query(["full", "delta"], b"R21\nR20\n")
assert log.count("sinter: lazy compiled=") == 2 and "decls=4097" in log
log = query(["compact", "again", "bad", "retained", "again"], b"R20\nR21\nR2?\nR20\nR21\n")
assert re.findall(r"graph compiled=(\d+)", log) == ["13", "2", "1", "2"]
assert "unsupported decision operand" in log and "refused lazy JIT publication" not in log
query(["compact", "duplicate", "again"], b"R20\nR2!\n")
print("PASS large typed and compact deltas, lazy arms, refusal and duplicate rejection")
PY
