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
WORKLOADS = {
    'Module': ('21 clauses, 4194304 assignments, 23 models', ['Circuit.accepts', 'Circuit.models']),
    'Rewrite': ('48 rounds, 3145728 renamed bvars, sum 103154712576',
                ['Rewriter.' + name for name in ['build', 'walk', 'sum', 'pass', 'shift', 'shift._boxed']]),
}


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
    for src in [*HERE.glob('*.lean'), HERE / 'lakefile.toml']:
        shutil.copyfile(src, wd / src.name)
    env = dict(os.environ, LEAN_PATH='.', LEAN_NUM_THREADS='4')
    env.pop('SINTER_META_TRACE', None)
    modes = {'stock': [args.stock]}
    if args.control:
        modes['relinked'] = [args.control]
    modes['disabled'] = [args.patched]
    if args.baseline_plugin:
        modes['baseline'] = [args.patched, '--plugin=' + str(args.baseline_plugin)]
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

    def digest(module):
        return hashlib.sha256((wd / (module + '.olean')).read_bytes()).hexdigest()

    def require_native(trace, names):
        for name in names:
            require(re.search(r'\[sinter-meta\] ' + re.escape(name) + r' native hits=[1-9]\d*\n',
                              trace), f'{name} did not run natively\n{trace}')

    # Share exactly the same stock-built, IR-only dependencies across all modes.
    for module in ['Checker', 'Closures', 'Rewriter']:
        traced('stock', module)
        print(module, digest(module), flush=True)
    stock, _ = traced('stock', 'Checks')
    expected = digest('Checks')
    jit, trace = traced('jit', 'Checks')
    require(stock == jit and 'probe ' in jit and expected == digest('Checks'), 'ABI mismatch')
    print('Checks', expected, flush=True)
    for name in ['five', 'size', 'choose', 'narrow', 'mul32', 'first._redArg',
                 'atIndex._redArg', 'pair', 'larger', 'bump', 'viaClosure']:
        require(f'Probe.{name} native hits=93\n' in trace, trace)
    # The boxed wrapper reaches the threshold one call before its dependency.
    require('Probe.rotate native hits=1\n' in trace, trace)
    require('Probe.rotate._boxed native hits=92\n' in trace, trace)
    require('Probe.swapLoop native hits=1\n' in trace, trace)
    require('Probe.unsupported fallback hits=0\n' in trace, trace)
    require('Probe.cold ' not in trace, trace)
    print(trace.strip(), flush=True)

    stock, _ = traced('stock', 'ClosureChecks')
    expected = digest('ClosureChecks')
    jit, trace = traced('jit', 'ClosureChecks')
    require(stock == jit and 'closure and reference checks passed' in jit
            and expected == digest('ClosureChecks'), 'closure/ref mismatch')
    require_native(trace, ['Closures.' + name for name in [
        'capture', 'app2', 'app3', 'app4', 'app5', 'split', 'update',
        'left', 'right', 'isApp', 'longName']])
    print('ClosureChecks', expected, flush=True)
    print(trace.strip(), flush=True)

    (wd / 'RandomCases.lean').write_text('\n'.join(oracle_cases(64)) + '\n')
    stock, _ = traced('stock', 'RandomCases')
    reference = (wd / 'RandomCases.olean').read_bytes()
    jit, trace = traced('jit', 'RandomCases')
    require(stock == jit and reference == (wd / 'RandomCases.olean').read_bytes(), 'oracle mismatch')
    print('RandomCases', digest('RandomCases'), flush=True)
    for name in ['accepts', 'models']:
        require(trace.count(f'Circuit.{name} native hits=') == 64, trace)
    (wd / 'BadCount.lean').write_text('import Checker\n#models offByOne : 12 [(1,0), (0,2)] = 1025\n')
    stock, _ = traced('stock', 'BadCount', success=False)
    jit, _ = traced('jit', 'BadCount', success=False)
    require(stock == jit and 'found 1024 models' in jit, 'different diagnostic')

    for module, (answer, names) in WORKLOADS.items():
        expected = None
        for mode in modes:
            stdout, stderr = traced(mode, module)
            require(stdout.strip() == answer, stdout)
            if mode == 'jit':
                require_native(stderr, names)
            if mode in ('baseline', 'jit'):
                print(stderr.strip(), flush=True)
            else:
                require('[sinter-meta]' not in stderr, stderr)
            expected = expected or digest(module)
            require(digest(module) == expected, f'{mode} produced different {module}.olean')
        print(module, answer, expected, flush=True)
        if args.runs:
            measure(wd, env, modes, args.runs, module, answer, expected, digest)


def measure(wd, env, modes, runs, module, answer, expected, digest):
    samples = {mode: [] for mode in modes}
    order = list(modes)
    for i in range(runs):
        for mode in order:
            cmd = [*modes[mode], '-o', module + '.olean', module + '.lean']
            with (wd / 'output').open('w+') as out:
                t = time.perf_counter_ns()
                with subprocess.Popen(cmd, cwd=wd, env=env, stdout=out, stderr=out) as child:
                    _, status, usage = os.wait4(child.pid, 0)
                    elapsed = (time.perf_counter_ns() - t) / 1e9
                    child.returncode = os.waitstatus_to_exitcode(status)
                out.seek(0)
                result = out.read().strip()
                require(child.returncode == 0 and result == answer, result)
            require(digest(module) == expected, f'{mode} produced different {module}.olean')
            samples[mode].append((elapsed, usage.ru_maxrss))
            print(f'{module} {i+1} {mode} {elapsed:.6f} s {usage.ru_maxrss} KiB', flush=True)
        order = order[1:] + order[:1]
    for mode, rows in samples.items():
        times, rss = zip(*rows)
        print(f'{module} {mode} median={statistics.median(times):.6f} s '
              f'range={min(times):.6f}..{max(times):.6f} '
              f'median_rss={statistics.median(rss)} KiB max_rss={max(rss)} KiB', flush=True)
    medians = {mode: statistics.median(t for t, _ in rows) for mode, rows in samples.items()}
    for mode, median in medians.items():
        if mode != 'jit':
            print(f'{module} {mode}/jit={median / medians["jit"]:.3f}x', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ['stock', 'control', 'patched', 'plugin', 'baseline-plugin']:
        parser.add_argument('--' + key, type=lambda s: Path(s).resolve(strict=True),
                            required=key not in ('control', 'baseline-plugin'))
    parser.add_argument('--runs', type=int, default=8)
    parser.add_argument('--strace', default='strace')
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        run(opts, Path(tmp))
