#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Build fresh pigeonhole proofs with CaDiCaL and run Std's LRAT checker on both backends."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import select
import statistics
import subprocess as sp
import time

ROOT = Path(__file__).resolve().parents[1]
CHECKER = "Std.Tactic.BVDecide.LRAT.Checker"


def array(items):
    return "#[" + ", ".join(map(str, items)) + "]"


def certificate(d, holes):
    def var(i, j):
        return i * holes + j + 1
    pigeons = range(holes + 1)
    clauses = [[var(i, j) for j in range(holes)] for i in pigeons]
    clauses.extend([-var(i, j), -var(k, j)]
                   for i, k in itertools.combinations(pigeons, 2) for j in range(holes))
    dimacs = f"p cnf {holes * len(pigeons)} {len(clauses)}\n"
    dimacs += "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
    (d / "input.cnf").write_text(dimacs)
    with (d / "solver.log").open("w") as out:
        solver = sp.run(["cadical", "--plain", "--lrat", "--no-binary", "input.cnf", "proof.lrat"],
                        cwd=d, stdout=out)
    assert solver.returncode == 20, solver
    proof = (d / "proof.lrat").read_bytes()
    steps = []
    previous = len(clauses)
    deletions = 0
    for line in proof.decode().splitlines():
        fields = line.split()
        assert fields[-1] == "0"
        if fields[1] == "d":
            steps.append(f".del {array(map(int, fields[2:-1]))}")
            deletions += 1
            continue
        idx = int(fields[0])
        assert idx == previous + 1
        previous = idx
        zero = fields.index("0")
        literals = list(map(int, fields[1:zero]))
        hints = list(map(int, fields[zero+1:-1]))
        # --plain generates RUP and deletion records. Reject other formats.
        assert hints and all(0 < h < idx for h in hints)
        if literals:
            steps.append(f".addRup {idx} {array(literals)} {array(hints)}")
        else:
            steps.append(f".addEmpty {idx} {array(hints)}")
    assert steps[-1].startswith(".addEmpty ") and not any(x.startswith(".addEmpty ") for x in steps[:-1])
    final = steps.pop()
    cnf = [".ofLiterals [" + ", ".join(f"({abs(x)-1}, {str(x > 0).lower()})" for x in c) + "]"
           for c in clauses]
    header = f"""import {CHECKER}
open Std.Sat Std.Tactic.BVDecide
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def formula : CNF Nat := ⟨{array(cnf)}⟩
def prefixSteps : Array LRAT.IntAction := {array(steps)}
def lastStep : LRAT.IntAction := {final}
"""
    # Keep certificate construction outside the timed recurrence. A positive
    # input checks n full proofs. Zero checks the missing-hints control once.
    driver = header + f"def badStep : LRAT.IntAction := .addEmpty {previous} #[]\n" + """
@[noinline] def validate (proof : Array LRAT.IntAction) (cnf : CNF Nat) : Bool :=
  LRAT.check proof cnf

def loop (cnf : CNF Nat) (good bad : Array LRAT.IntAction) (n : Nat) : Nat → Nat → Nat
  | 0, score => score
  | i+1, score =>
    let proof := if i + score + 1 == n then good else bad
    let ok := validate proof cnf
    loop cnf good bad n i (score + if ok then 1 else 0)

def bench (n : Nat) : Nat :=
  let bad := prefixSteps.push badStep
  if n == 0 then (if validate bad formula then 1 else 0)
  else loop formula (prefixSteps.push lastStep) bad n n 0
"""
    (d / "Driver.lean").write_text(driver)
    return dict(holes=holes, clauses=len(clauses), steps=len(steps)+1, deletions=deletions,
                proofBytes=len(proof), proofSha256=hashlib.sha256(proof).hexdigest())


def execute(exe, n, expected=None):
    # Use posix_spawn to avoid inheriting the parent's high-water mark via fork.
    with (exe.parent / "answer").open("wb") as f:
        start = time.monotonic_ns()
        pid = os.posix_spawn(str(exe), [str(exe), str(n)], os.environ,
                             file_actions=[(os.POSIX_SPAWN_DUP2, f.fileno(), 1)])
        status = Path(f"/proc/{pid}/status")
        fd = os.pidfd_open(pid)
        rss = 0
        try:
            while True:
                try:
                    info = status.read_text()
                    match = re.search(r"^VmHWM:\s*(\d+)", info, re.M)
                    if match and info.startswith("Name:\t" + exe.name + "\n"):
                        rss = max(rss, int(match[1]))
                except (FileNotFoundError, ProcessLookupError):
                    pass
                done, rc, _ = os.wait4(pid, os.WNOHANG)
                if done:
                    break
                if time.monotonic_ns() - start > 60_000_000_000:
                    os.kill(pid, 9)
                    os.waitpid(pid, 0)
                    raise TimeoutError(str(exe))
                select.select([fd], [], [], 0.0004)
        finally:
            os.close(fd)
    ms = (time.monotonic_ns() - start) / 1e6
    answer = Path(f.name).read_text().strip()
    assert rc == 0 and answer == str(n if expected is None else expected), (exe, n, rc, answer)
    return round(ms, 4), rss


def benchmark(d, args, holes):
    d.mkdir(parents=True)
    if holes is None:
        (d/"Driver.lean").write_bytes((ROOT/"tests/LratActions.lean").read_bytes())
        row = dict(control="RAT, deletion, RUP, empty clause")
    else:
        row = certificate(d, holes)
    (d / "Main.lean").write_text('''import Driver
def main (args : List String) : IO Unit := do
  IO.println (bench (args.headD "0").toNat!)
''')
    env = dict(os.environ, LEAN_PATH=str(d), LEAN_NUM_THREADS="1", TMPDIR=str(d))
    def build(label, cmd):
        log = d / (label + ".log")
        with log.open("w") as out:
            t = time.monotonic()
            p = sp.Popen(cmd, cwd=d, env=env, stdout=out, stderr=sp.STDOUT)
            _, rc, usage = os.wait4(p.pid, 0)
            p.returncode = os.waitstatus_to_exitcode(rc)
        row[label] = dict(seconds=round(time.monotonic()-t, 4), kib=usage.ru_maxrss)
        assert not rc and usage.ru_maxrss * 1024 < 3_000_000_000, (label, row[label], log.read_text()[-900:])
    imports = ROOT / "tests/real_apps_bench/Imports.lean"
    libs = sp.check_output(["lean", "--run", imports, CHECKER], text=True, cwd=d, env=env)
    (d / "libs").write_text(libs)
    for unit in ("Driver", "Main"):
        build(unit, ["lean", "-j1", "-Dcompiler.postponeCompile=false",
                     "-o", unit+".olean", "-c", unit+".c", unit+".lean"])
    build("stock", ["leanc", "-O3", "-DNDEBUG", "Driver.c", "Main.c", "-o", "stock"])
    build("frontend", ["lean", "-j1", "-o", "Driver.olean", "Driver.lean"])
    common = ["--lib-list", "libs", "Driver.olean", "--entry", "bench", "--no-catalog"]
    for mode, flags in [("sinter", ["--allow-partial"]), ("strict", [])]:
        build(mode, [args.sinterc, "compile-olean", *common, *flags,
                     "--jobs", "1", "--exe", "--verify", "-o", mode])
    for name in ("stock", "sinter", "strict"):
        exe = d/name
        row[name]["bytes"] = exe.stat().st_size
        if ".symtab" in sp.check_output(["readelf", "-SW", exe], text=True):
            sp.run(["strip", "--strip-all", exe], check=True)
        row[name]["stripped"] = exe.stat().st_size
        if holes is None:
            for n, expected in enumerate([1, 0, 0, 0, 0, 0, 1]):
                execute(exe, n, expected)
        else:
            for n in (0, 1, 2, 7, args.iterations):
                execute(exe, n)
    if holes is None:
        print(json.dumps(row), flush=True)
        return
    pairs = []
    for i in range(args.runs):
        order = ["stock", "sinter"] if i % 2 == 0 else ["sinter", "stock"]
        pairs.append({name: execute(d/name, args.iterations) for name in order})
    for name in ("stock", "sinter"):
        row[name]["ms"] = statistics.median(pair[name][0] for pair in pairs)
        row[name]["rssKiB"] = max(pair[name][1] for pair in pairs)
    profile = sp.run([args.sinterc, "profile-run", *common, "--allow-partial",
                      "--json", "--", str(args.iterations)], cwd=d, env=env,
                     capture_output=True, text=True, check=True, timeout=120)
    (d/"heap.json").write_text(profile.stderr)
    assert profile.stdout.strip() == str(args.iterations)
    stats = json.loads(profile.stderr)
    assert stats["exitCode"] == 0 and stats["schema"] == "sinter.profile.v1"
    row["heap"] = {k:v for k,v in stats["heap"].items() if k != "classes"}
    row.update(pairs=pairs, iterations=args.iterations, ratio=row["stock"]["ms"]/row["sinter"]["ms"])
    print(json.dumps(row), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="new result directory")
    parser.add_argument("--sinterc", type=Path, default=ROOT/".lake/build/bin/sinterc")
    parser.add_argument("--holes", type=int, nargs="+", default=[3, 4, 5])
    parser.add_argument("--iterations", type=int, default=500)
    parser.add_argument("--runs", type=int, default=8)
    opts = parser.parse_args()
    opts.sinterc = opts.sinterc.resolve(strict=True)
    if opts.iterations < 1 or opts.runs < 1 or min(opts.holes) < 2:
        parser.error("use positive iterations and runs, and at least two holes")
    benchmark(opts.out.resolve()/"actions", opts, None)
    for h in opts.holes:
        benchmark(opts.out.resolve()/f"php{h}", opts, h)
