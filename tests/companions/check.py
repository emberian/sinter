#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Linux x86-64. Run after building sinterc."""
from pathlib import Path
import os
import struct
import sys
import tempfile

src = Path(__file__).resolve().parent
root = src.parents[1]
sys.path.insert(0, str(src.parent / "bench_corpus"))
from run_corpus import command, closure, invoke

prefix = Path(command(["lean", "--print-prefix"], root)[1])
cli = root / ".lake/build/bin/sinterc"
tools = prefix / "bin"
os.environ["LEAN_NUM_THREADS"] = "2"
os.environ["LD_LIBRARY_PATH"] = str(prefix / "lib/lean") + ":" + os.getenv("LD_LIBRARY_PATH", "")
out = Path(tempfile.mkdtemp(dir=root / ".lake", prefix="companions-"))
command(["cc", "-O2", "-isystem", prefix / "include", src.parent / "bench_corpus/host.c",
         "-ldl", "-o", out / "host"], out)
libdir, deps = closure(tools, out, ("Init",))
entries = ("viaST", "viaId", "viaWhile", "stepped", "unicode", "mixedLoop",
           "bigRange", "opaqueLoop", "flatLoop", "bufferLoop", "popSnapshot", "folded", "sine", "cosine")
for entry in sys.argv[1:] or entries:
    work = out / entry
    work.mkdir()
    (work / "Workload.lean").write_text((src / "Tiny.lean").read_text() +
        f"\n@[export corpus_entry] def bench (n : Nat) := {entry} n\n")
    command([tools / "lean", "-o", "Workload.olean", "-c", "Workload.c",
             "-Dcompiler.postponeCompile=false", "Workload.lean"], work)
    command([tools / "leanc", "-O3", "-DNDEBUG", "-DLEAN_EXPORTING", "-fPIC", "-shared",
             "Workload.c", "-o", "reference.so", "-Wl,--no-as-needed", "-lleanshared"], work)
    _, log = command([cli, "compile-olean", "--target", "all", *(libdir / p for p in deps), "Workload.olean",
                      "--entry", f"bench={entry}", "--allow-partial", "--name", "native",
                      "--out-dir", "."], work)
    print(entry, log.splitlines()[0], flush=True)
    assert log.count("CERTIFIED ") == 2
    trig = entry in ("sine", "cosine")
    for n in (range(10) if trig else (0, 3, 9, 10, 13, 14, 31, 1000)):
        ref = invoke(work, "leanc", n, 5)["digest"]
        native = invoke(work, "sinter", n, 5)
        actual = native["digest"]
        if entry in ("viaId", "viaWhile", "flatLoop"):
            assert native["allocations"] == 0, (entry, n, native)
        if entry == "bufferLoop":
            assert native["allocations"] <= 2, (entry, n, native)
        print(entry, n, ref, actual, flush=True)
        if trig and n >= 2:
            a, b = (struct.unpack(">d", bytes.fromhex(x))[0] for x in (ref, actual))
            assert abs(a - b) <= 4e-16
        else:
            assert ref == actual

if len(sys.argv) == 1:
    # The tiny segments both reuse a public root. An explicit request
    # checks them even when no declaration in that module is reachable.
    part = libdir / "Init/Control/Lawful/MonadLift.olean"
    base = out / "Lift.olean"
    for suffix in ("", ".server", ".private"):
        Path(str(base) + suffix).write_bytes(Path(str(part) + suffix).read_bytes())
    (out / "Guard.lean").write_text("""-- SPDX-License-Identifier: AGPL-3.0-only
axiom missing : Nat → Nat
noncomputable def useMissing (n : Nat) := missing n
def slow (n : Nat) := n
def fast (n : Nat) := n + 1
axiom bogus : slow = fast
@[csimp] theorem bad : slow = fast := bogus
def ok (n : Nat) := n
""")
    command([tools / "lean", "-o", "Guard.olean", "Guard.lean"], out)

    def compile_guard(entry, explicit=True):
        return command([cli, "compile-olean", "--target", "all", *(["--private-olean"] if explicit else []),
                        base, "Guard.olean", "--entry", entry, "--allow-partial", "--out-dir", "."], out)

    def refuse(entry, expected):
        try:
            compile_guard(entry)
        except RuntimeError as e:
            assert expected in str(e), str(e)
        else:
            raise AssertionError(f"accepted {entry} despite {expected}")

    compile_guard("ok")
    refuse("useMissing", "customAxiom")
    refuse("slow", "unprovedCsimp")
    server = Path(str(base) + ".server")
    original = server.read_bytes()
    for offset in (0, 5, 7, 40, 80, 88, 96):
        bad = bytearray(original)
        bad[offset] ^= 1
        server.write_bytes(bad)
        refuse("ok", "invalidHeader")
    # With automatic discovery the unused malformed sibling stays unopened.
    compile_guard("ok", explicit=False)
    print("PASS predecessor roots, demand isolation, header and axiom refusals")
