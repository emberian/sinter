#!/usr/bin/env python3
"""Differential checks and balanced, fresh-process Linux elaboration timings."""
import argparse
import hashlib
import os
from pathlib import Path
import random
import re
import shutil
import statistics
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
HASH = '6be762c4573d467cf3159beda61a8e74cc269a36'
ANSWER = '21 clauses, 4194304 assignments, 23 models'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def oracle_cases(count):
    rng = random.Random(1204)
    yield 'import Checker'
    for i in range(count):
        width = rng.randrange(3, 13)
        clauses = []
        for _ in range(rng.randrange(1, 20)):
            masks = [0, 0]
            for bit in rng.sample(range(width), 3):
                masks[rng.randrange(2)] |= 1 << bit
            clauses.append(tuple(masks))
        n = sum(all((b & p) | (~b & m) for p, m in clauses) for b in range(1 << width))
        yield f'#models m{i} : {width} {clauses} = {n}'
        yield f'example : m{i} = {n} := rfl'


def run(args, wd):
    for name in ['Checker.lean', 'Checks.lean', 'Module.lean', 'lakefile.toml']:
        shutil.copyfile(HERE / name, wd / name)
    env = dict(os.environ, LEAN_PATH='.', LEAN_NUM_THREADS='4')
    env.pop('SINTER_META_TRACE', None)
    modes = {'stock': [args.stock]}
    if args.control:
        modes['relinked'] = [args.control]
    modes['disabled'] = [args.patched]
    modes['jit'] = [args.patched, '--plugin=' + str(args.plugin)]
    for cmd in modes.values():
        git = subprocess.check_output([cmd[0], '--githash'], cwd=wd, env=env, text=True)
        require(git.strip() == HASH, f'unexpected Lean commit {git}')
    require('precompileModules = false' in (wd / 'lakefile.toml').read_text(), 'check package settings')

    def traced(mode, module, success=True):
        log = wd / 'exec.log'
        command = [args.strace, '-f', '-qq', '-e', 'trace=execve,execveat', '-o', log,
                   *modes[mode], '-o', module + '.olean', module + '.lean']
        p = subprocess.run(command, cwd=wd, text=True, capture_output=True,
                           env=dict(env, SINTER_META_TRACE='1'))
        require(p.returncode == (0 if success else 1), p.stdout + p.stderr)
        calls = [s for s in log.read_text().splitlines() if re.search(r'execve(at)?\(', s)]
        require(len(calls) == 1, f'unexpected subprocesses {calls}')
        print(f'{mode} {module} execs={len(calls)}', flush=True)
        return p.stdout, p.stderr

    # One stock-built, IR-only dependency is shared by all elaborations.
    traced('stock', 'Checker')
    stock, _ = traced('stock', 'Checks')
    jit, trace = traced('jit', 'Checks')
    require(stock == jit and 'probe ' in jit, 'ABI mismatch')
    for name in ['five', 'size', 'choose', 'narrow', 'mul32', 'first._redArg',
                 'atIndex._redArg', 'pair', 'larger']:
        require(f'Probe.{name} native hits=93\n' in trace, trace)
    # The boxed wrapper reaches the threshold one call before its dependency.
    require('Probe.rotate native hits=1\n' in trace, trace)
    require('Probe.rotate._boxed native hits=92\n' in trace, trace)
    require('Probe.swapLoop native hits=1\n' in trace, trace)
    for name in ['bump', 'unsupported', 'viaClosure']:
        require(f'Probe.{name} fallback hits=0\n' in trace, trace)
    require('Probe.cold ' not in trace, trace)
    print(trace.strip(), flush=True)

    (wd / 'RandomCases.lean').write_text('\n'.join(oracle_cases(64)) + '\n')
    stock, _ = traced('stock', 'RandomCases')
    reference = (wd / 'RandomCases.olean').read_bytes()
    jit, trace = traced('jit', 'RandomCases')
    require(stock == jit and reference == (wd / 'RandomCases.olean').read_bytes(), 'oracle mismatch')
    for name in ['accepts', 'models']:
        require(trace.count(f'Circuit.{name} native hits=') == 64, trace)
    (wd / 'BadCount.lean').write_text('import Checker\n#models offByOne : 12 [(1,0), (0,2)] = 1025\n')
    stock, _ = traced('stock', 'BadCount', success=False)
    jit, _ = traced('jit', 'BadCount', success=False)
    require(stock == jit and 'found 1024 models' in jit, 'different diagnostic')

    def digest():
        return hashlib.sha256((wd / 'Module.olean').read_bytes()).hexdigest()

    expected = None
    for mode in modes:
        stdout, stderr = traced(mode, 'Module')
        require(stdout.strip() == ANSWER, stdout)
        if mode == 'jit':
            for name in ['accepts', 'models']:
                require(f'Circuit.{name} native hits=' in stderr, stderr)
            print(stderr.strip(), flush=True)
        else:
            require('[sinter-meta]' not in stderr, stderr)
        expected = expected or digest()
        require(digest() == expected, 'different Module.olean')
    print(ANSWER, expected, flush=True)

    samples = {mode: [] for mode in modes}
    order = list(modes)
    for i in range(args.runs):
        for mode in order:
            cmd = [*modes[mode], '-o', 'Module.olean', 'Module.lean']
            with (wd / 'output').open('w+') as out:
                t = time.perf_counter_ns()
                with subprocess.Popen(cmd, cwd=wd, env=env, stdout=out, stderr=out) as child:
                    _, status, usage = os.wait4(child.pid, 0)
                    elapsed = (time.perf_counter_ns() - t) / 1e9
                    child.returncode = os.waitstatus_to_exitcode(status)
                out.seek(0)
                result = out.read().strip()
                require(child.returncode == 0 and result == ANSWER, result)
            require(digest() == expected, 'different Module.olean')
            samples[mode].append((elapsed, usage.ru_maxrss))
            print(f'{i+1} {mode} {elapsed:.6f} s {usage.ru_maxrss} KiB', flush=True)
        order = order[1:] + order[:1]
    for mode, rows in samples.items():
        times, rss = zip(*rows)
        print(f'{mode} median={statistics.median(times):.6f} s '
              f'range={min(times):.6f}..{max(times):.6f} '
              f'median_rss={statistics.median(rss)} KiB max_rss={max(rss)} KiB')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ['stock', 'control', 'patched', 'plugin']:
        parser.add_argument('--' + key, type=lambda s: Path(s).resolve(strict=True),
                            required=key != 'control')
    parser.add_argument('--runs', type=int, default=8)
    parser.add_argument('--strace', default='strace')
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        run(opts, Path(tmp))
