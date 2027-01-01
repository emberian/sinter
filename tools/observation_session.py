#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Inspect prebuilt project modules over stdin, keeping one Lean snapshot.

    lake env python3 tools/observation_session.py Project.Queries

After the ready line, send UTF-8 lines up to 8192 bytes, including newline.
{"id":1,"name":"Project.price","budget":128}
The budget is optional (0 to 4096). Names must be fully qualified. EOF exits.

Discover operations and inspect the checked rule library with
{"op":"capabilities"}
{"op":"rules","name":"Demo.fee","offset":0,"limit":16}
{"op":"rule","name":"Demo.below"}
A rules page lists offers then supplies, separately sorted by theorem name.
The rule command includes the full type of a registered theorem.

Run the checked optimizer in a disposable copy of the snapshot with
{"op":"plan","name":"Demo.bill","attempts":12,"explore":true,"detail":true}
{"op":"plan","name":"Demo.bill","skip":["_wake"],"prefer":"_recurrence"}
Use 0 to 96 attempts (default 12). Up to eight exact strategy tags can
be skipped. Skipping wins over preference. An unavailable preference
falls back to normal selection. Explore compares additional strategies.
A plan cannot publish changes or emit native code and always bypasses
the response cache. Winners are retained cuts. Alternatives are ranked
by static score. Missing premises refer to individual trials, even if
a caller later discharged them. Diagnostics are sampled. Use detail for
more rows and the provisional entry link. For a fresh CLI comparison,
pass replayFlags as individual arguments to tools/sinter_optimize.py
with the same application and law modules plus the desired output flags.

Compare up to 32 inspections with
{"op":"batch","items":[{"name":"Demo.bill"},{"name":"Demo.bill","budget":1}]}
The result contains ordered items and changedFields relative to the first
item. A null diff denotes an error in either member of that comparison.
Each item has its own budget and may carry a new id.

The session reuses up to 128 completed inspect results in FIFO order.
The cache key is the exact JSON object except id (including any explicit
defaults). A successful reply reports cache=hit, miss or bypass. Exhausted
and oversized (>32 KiB) results bypass reuse. Set "cache":false to bypass
reuse on a query. A cache hit replays original work counters unchanged.
Only import modules you trust. Imports have normal Lean initializer semantics.
Start a new session to pick up changes to the modules on disk. This launcher
uses the normal Lean frontend with dedicated Unix standard-stream pipes.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


MAX_BYTES = 8192


def module_name(s):
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", s):
        raise argparse.ArgumentTypeError("expected a dotted module name")
    return s


def reject(code, message):
    print(json.dumps({"id": None, "ok": False, "error": {"code": code, "message": message}}),
          flush=True)


def reject_number(_text):
    raise ValueError("expected a JSON integer")


def serve(proc):
    def reply(starting=False):
        while line := proc.stdout.readline():
            if starting:
                # Ordinary import diagnostics belong on stderr. Do not
                # consume a request until the snapshot is available.
                try:
                    if json.loads(line) != {"ready": True, "version": 1}:
                        raise ValueError()
                except ValueError:
                    sys.stderr.buffer.write(line)
                    continue
            sys.stdout.buffer.write(line)
            sys.stdout.buffer.flush()
            return
        raise RuntimeError("observation worker exited before replying")

    reply(starting=True)
    source = sys.stdin.buffer
    while line := source.readline(MAX_BYTES + 1):
        if len(line) > MAX_BYTES:
            while not line.endswith(b"\n"):
                line = source.readline(MAX_BYTES + 1)
                if not line:
                    break
            reject("size", f"Line exceeds {MAX_BYTES} bytes including newline")
            continue
        try:
            # Reject pathological nesting and exponent notation before
            # a number can be expanded into a Lean Nat or receipt ID.
            json.loads(line.decode("utf-8"), parse_float=reject_number,
                       parse_constant=reject_number)
        except UnicodeDecodeError:
            reject("utf8", "Expected UTF-8")
            continue
        except (ValueError, RecursionError):
            reject("json", "Expected JSON with integer numbers")
            continue
        proc.stdin.write(line if line.endswith(b"\n") else line + b"\n")
        proc.stdin.flush()
        reply()
    proc.stdin.close()
    return proc.wait()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+", type=module_name)
    args = parser.parse_args()
    # Only the startup argument list enters Lean source. Query bytes always
    # travel through the pipe, even when a declaration name looks like code.
    modules = dict.fromkeys(["Sinter.Elab.ObservationSession", *args.modules])
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Session.lean"
        path.write_text("".join(f"import {m}\n" for m in modules)
                        + "run_cmd Sinter.Elab.ObservationSession.serve (← Lean.getEnv)\n")
        with subprocess.Popen(["lean", "-j1", "--quiet", str(path)],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            try:
                return serve(proc)
            except (BrokenPipeError, RuntimeError) as e:
                print(e, file=sys.stderr)
                return 1


if __name__ == "__main__":
    sys.exit(main())
