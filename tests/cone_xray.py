# SPDX-License-Identifier: AGPL-3.0-only
"""End-to-end checks for the diagnostic CLI on fresh compiler inputs."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/sinterc"


def check(directory):
    def run(*argv, status=0):
        p = subprocess.run(argv, cwd=directory, env=dict(os.environ, LEAN_PATH=str(directory)),
                           text=True, capture_output=True, timeout=90)
        assert p.returncode == status, (argv, p.returncode, p.stdout[-300:], p.stderr)
        return p.stdout

    def build(module, source):
        (directory / (module+".lean")).write_text(source)
        run("lean", "-o", module+".olean", module+".lean")
        return module+".olean"

    def profile(*args):
        data = json.loads(run(CLI, "cone-xray", *args, "--json"))
        assert data["schema"] == "sinter.cone-xray.v1"
        stages = {s["name"]: s for s in data["stages"]}
        assert list(stages) == ["CursorIndex", "CursorDecode", "ConePrune", "Merge",
                                "DemandAnalysis", "Index", "LeanExpr", "Specialize", "Perceus",
                                "LinkRuntime", "RegionMiddle", "NativePrepare", "RegAlloc",
                                "X64", "Arm64", "Replay"]
        assert all(s["ns"] // 1000 == s["us"] for s in stages.values())
        assert sum(s["us"] for s in stages.values()) <= data["elapsedUs"]
        assert stages["CursorDecode"]["declarations"] == data["demanded"] <= data["indexed"]
        assert stages["X64"]["bytes"] == data["x86_64Bytes"] > 0
        assert stages["Arm64"]["bytes"] == data["arm64Bytes"] > 0
        assert stages["Replay"]["functions"] == stages["RegionMiddle"]["functions"]
        for key, field in [("largest", "bytes"), ("slowest", "compileNs"), ("fanout", "workers")]:
            scores = [f[field] for f in data[key]]
            assert scores == sorted(scores, reverse=True) and len(scores) <= 15
        for f in data["largest"] + data["slowest"]:
            assert f["compileNs"] == f["regAllocNs"] + f["x86_64Ns"] + f["arm64Ns"]
            assert f["bytes"] == f["x86_64Bytes"] + f["arm64Bytes"]
        return data

    run(CLI, "cone-xray", status=2)
    run(CLI, "cone-xray", "--entry", status=2)
    run(CLI, "cone-xray", "--entry", "--json", status=2)
    run(CLI, "cone-xray", "absent.olean", "--json", status=1)
    assert "cone-xray" in run(CLI, "cone-xray", "--help")
    leaf = build("Leaf", "def destination (n : Nat) := n\n")
    branches = build("Branches", """import Leaf
def detour (n : Nat) := destination n
def longPath (n : Nat) := detour n
def direct (n : Nat) := destination n
""")
    local = [leaf, branches, "--entry", "longPath", "--entry", "direct"]
    small = profile(*local)
    paths = {c["module"]: c["path"] for c in small["whyDemanded"]}
    assert paths["Leaf"] == ["direct", "destination"], paths
    assert small["exported"] == 2
    assert profile(leaf, branches)["exported"] == 3
    assert "Why demanded" in run(CLI, "cone-xray", *local)
    run(CLI, "cone-xray", leaf, "--entry", "missing", status=1)

    libs = run("lean", "--run", ROOT / "tests/real_apps_bench/Imports.lean")
    (directory / "libs").write_text(libs)
    gates = build("Gates", """theorem proofOnly : True := by trivial
def useProof (_ : True) (n : Nat) := n
def checkGates (n : Nat) := if n == 7 then panic! "unreachable" else useProof proofOnly n
""")
    args = ["--lib-list", "libs", gates, "--entry", "checkGates"]
    gated = profile(*args)
    assert gated["pruned"]["prop"] > 0 and gated["pruned"]["coldPanic"] > 0, gated["pruned"]
    assert all(c["path"][0] == "checkGates" for c in gated["whyDemanded"])
    assert any(c["module"].startswith("Init.") for c in gated["whyDemanded"])
    assert gated["stages"][-1]["vmHwmKiB"] > 0
    inspect = json.loads(run(CLI, "inspect", *args, "--no-catalog", "--json"))
    for target in ["x86_64Bytes", "arm64Bytes"]:
        assert gated[target] == inspect[target], (target, gated[target], inspect[target])
    assert gated["largest"] and gated["slowest"] and not gated["process"]
    layout = {f["index"]: f for f in inspect["functions"] + inspect["support"]}
    for f in gated["largest"] + gated["slowest"]:
        ref = layout[f["index"]]
        assert f["name"] == ref["name"]
        for isa in ("x86_64", "arm64"):
            assert f[isa+"Bytes"] == ref[isa]["bytes"]
    program = build("Program", 'def main : IO Unit := IO.println "ready"\n')
    process = profile("--lib-list", "libs", program, "--entry", "main")
    assert process["process"] and process["exported"] == 1
    assert all(f["compileNs"] > 0 for f in process["slowest"])


if __name__ == "__main__":
    scratch = ROOT / ".git/inplace"
    scratch.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(dir=scratch) as tmp:
        check(Path(tmp))
    print("cone-xray passed")
