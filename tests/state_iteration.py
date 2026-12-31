# SPDX-License-Identifier: AGPL-3.0-only
"""Compare loop exits with Lean and check that dispatch cost stays constant."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from bench_corpus.run_corpus import closure

root = Path(__file__).resolve().parents[1]
cli = Path(os.environ.get("SINTERC", root / ".lake/build/bin/sinterc")).resolve()
src = Path(__file__).resolve().with_suffix(".lean")
tools = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
names = ["stateLoops", "customFor", "mapped", "repeated"]
with tempfile.TemporaryDirectory() as directory:
    out = Path(directory)
    module = out / "State.olean"
    subprocess.run([tools / "lean", "-o", module, src], cwd=root, check=True)
    oracle = subprocess.check_output([tools / "lean", "--run", src], cwd=root, text=True)
    rows = [line.split() for line in oracle.splitlines()]
    assert len(rows) == 9 and all(int(r[2]) == int(r[0]) + 41 for r in rows)
    lib, deps = closure(tools, out, ("Init",))
    for i, name in enumerate(names, 1):
        args = [*(lib / p for p in deps), module, "--entry", name, "--allow-partial"]
        exe = out / name
        subprocess.run([cli, "compile-olean", *args, "--exe", "--verify", "-o", exe], check=True)
        for row in rows:
            value = subprocess.check_output([exe, row[0]], text=True)
            assert value == row[i] + "\n", (name, row, value)
        counts = []
        for row in rows[-2:]:
            p = subprocess.run([cli, "profile-run", *args, "--json", "--", row[0]],
                               text=True, capture_output=True, check=True)
            r = json.loads(p.stderr)
            assert p.stdout == row[i] + "\n" and r["heap"]["residualBytes"] == 0
            counts.append((r["papAllocations"], r["applyNCalls"]))
        print(name, counts)
        # A callback may escape outside the loop. Adding iterations must
        # never return to generic dispatch after the first few workers.
        assert counts[0] == counts[1], (name, counts)
