#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Compile an existing Lean entry with checked observation synthesis.

Run under lake env after building sinterc and Sinter.Elab.ObservationAuto.
The application and optional law modules must already be built. Import
only trusted modules, just as when elaborating Lean source.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


def name_arg(text):
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", text):
        raise argparse.ArgumentTypeError("expected a dotted Lean identifier")
    return text


def run(args):
    started = time.perf_counter()
    compiler = args.sinterc or os.environ.get("SINTERC") or shutil.which("sinterc")
    if not compiler:
        compiler = Path(__file__).resolve().parents[1] / ".lake/build/bin/sinterc"
    target = (args.output or args.report).absolute()
    if args.output and args.report and args.report.resolve() == target.resolve():
        raise ValueError("choose different report and executable paths")
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".sinter-plan-", dir=target.parent) as temp:
        work = Path(temp)
        report = work / "plan.json"
        source = work / "SinterPlan.lean"
        olean = source.with_suffix(".olean")
        modules = [args.module, *args.laws, "Sinter.Elab.ObservationAuto"]
        imports = "".join(f"import {m}\n" for m in dict.fromkeys(modules))
        # Names are validated. Use Name values, not entry text as Lean syntax.
        source.write_text(imports + f"""
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open Lean Elab Command Sinter.Elab in
run_cmd liftTermElabM do
  let some file ← IO.getEnv "SINTER_PLAN" | throwError "missing report location"
  ObservationAuto.build "{args.module}".toName "{args.entry}".toName
    `sinterOptimized file {{attempts := {args.attempts}, wakeups := {args.wakeups}, blockWidth := {args.block_width}}}
""")
        env = dict(os.environ, SINTER_PLAN=str(report))
        stages = {}

        def execute(stage, command):
            start = time.perf_counter()
            try:
                subprocess.run(command, env=env, check=True)
            finally:
                stages[stage] = round(1000 * (time.perf_counter() - start), 3)

        emit = [] if args.plan_only else ["-o", olean]
        execute("elaborate", [args.lean, "-R", work, *emit, source])
        data = json.loads(report.read_text())
        plan = data["plan"]
        chosen = plan["selected"]
        selected = chosen != args.entry

        def save(compiled=None):
            data.update(compiledEntry=compiled, allowPartial=args.allow_partial, stagesMs=stages,
                        allowFfi=args.allow_ffi, linkLibs=args.link_lib,
                        totalMs=round(1000 * (time.perf_counter() - started), 3))
            if args.report:
                args.report.parent.mkdir(parents=True, exist_ok=True)
                args.report.write_text(json.dumps(data, ensure_ascii=False, indent=2)+"\n")

        if args.require_change and not selected:
            save()
            raise ValueError("search produced no checked replacement")
        if args.plan_only:
            save()
            print(f"{chosen} · {len(plan['trials'])} attempts · {plan['elapsedUs']/1000:.2f} ms search")
            return
        sysroot = Path(subprocess.check_output([args.lean, "--print-prefix"], text=True).strip())
        lib = sysroot.resolve() / "lib/lean"
        executable = work / "program"

        def compile_entry(entry, inputs, generated):
            paths = [Path(x).absolute() for x in inputs]
            libs = [p for p in paths if p.is_relative_to(lib)]
            files = [p for p in paths if not p.is_relative_to(lib)]
            catalog = work / "imports.txt"
            catalog.write_text("".join(str(p) + "\n" for p in libs))
            if generated:
                files.append(olean)
            cmd = [compiler, "compile-olean", "--lib-list", catalog, *files, "--entry", entry,
                   "--exe", "--verify", "--no-catalog", "--jobs", str(args.jobs), "-o", executable]
            if args.allow_partial:
                cmd.append("--allow-partial")
            if args.allow_ffi:
                cmd.append("--allow-ffi")
                for library in args.link_lib:
                    cmd.extend(["--link-lib", library])
            execute("native" if generated else "original", cmd)

        try:
            compile_entry(chosen, data["inputs"], selected)
        except subprocess.CalledProcessError as err:
            if not selected or args.require_change:
                data["nativeError"] = err.returncode
                save()
                raise
            print("Sinter declined the candidate. Compiling the original entry.", file=sys.stderr)
            data["nativeFallback"] = err.returncode
            chosen = args.entry
            compile_entry(chosen, data["originalInputs"], False)
        save(chosen)
        executable.replace(target)
        print(f"{args.entry} → {chosen} · {len(plan['trials'])} attempts · "
              f"{plan['elapsedUs']/1000:.2f} ms search · {data['totalMs']:.2f} ms total")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=name_arg)
    parser.add_argument("--entry", required=True, type=name_arg)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("-o", "--output", type=Path)
    mode.add_argument("--plan-only", action="store_true",
                      help="derive and check candidates without native emission, requires --report")
    parser.add_argument("--laws", type=name_arg, action="append", default=[],
                        help="additional built module with registered equations, repeatable")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--attempts", type=int, default=96)
    parser.add_argument("--wakeups", type=int, default=32,
                        help="bound retries of callers within --attempts, zero disables retries")
    parser.add_argument("--block-width", type=int, default=64,
                        help="transitions per block (2–64), or 0 to disable skipping")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--sinterc")
    parser.add_argument("--allow-partial", action="store_true")
    parser.add_argument("--allow-ffi", action="store_true",
                        help="trust extern prototypes and enable native linking")
    parser.add_argument("--link-lib", action="append", default=[],
                        help="shared library for --allow-ffi, repeatable")
    parser.add_argument("--require-change", action="store_true",
                        help="fail rather than returning the original executable")
    args = parser.parse_args()
    if not 0 <= args.wakeups <= 4096:
        parser.error("--wakeups must be between 0 and 4096")
    if args.link_lib and not args.allow_ffi:
        parser.error("--link-lib requires --allow-ffi")
    if args.block_width != 0 and not (2 <= args.block_width <= 64):
        parser.error("expected a block width of 0 or 2–64")
    if args.plan_only and not args.report:
        parser.error("--plan-only requires --report")
    if not (0 <= args.attempts <= 4096 and args.jobs > 0):
        parser.error("expected 0–4096 attempts and a positive job count")
    try:
        run(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"optimization failed · {error}\n")


if __name__ == "__main__":
    main()
