#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Fresh-process cache checks and an optional paired multi-module Lake benchmark."""
import argparse
import collections
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import statistics
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
EVENT = re.compile(r'\[sinter-cache\] (emit|hit) ([0-9a-f]{32}\.bin) (\d+) ns')


def invoke(cwd, cache, *cmd, trace=True):
    env = dict(os.environ, LEAN_NUM_THREADS='2')
    if cache is None:
        env.pop('LEAN_SINTER_CACHE_DIR', None)
        env['XDG_CACHE_HOME'] = str(cwd)
    else:
        env['LEAN_SINTER_CACHE_DIR'] = str(cache)
    env.pop('SINTER_META_CACHE_TRACE', None)
    if trace:
        env['SINTER_META_CACHE_TRACE'] = '1'
    result = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    log = result.stderr + result.stdout
    events = EVENT.findall(log)
    if cache == 'off' and '-v' in cmd:
        events = re.findall(r'\[sinter-cache\] (uncached) (-) (\d+) ns', log)
    return result.stdout, events


def check(exe, wd):
    cache = wd / 'cache'
    def probe(n, mode=cache):
        source = f'@[noinline] def cached (x : UInt64) := x + {n}\n'
        source += '#eval cached (cached (cached (cached (cached 7))))\n'
        path = wd / f'Check{n}.lean'
        if not path.exists():
            path.write_text(source)
        out, events = invoke(wd, mode, exe, '-j1', path.name)
        assert out.strip() == str(7 + 5*n), (out, events)
        return events

    cold = probe(1)
    assert len(cold) == 1 and cold[0][0] == 'emit', cold
    name = cold[0][1]
    blob = cache / name
    original = blob.read_bytes()
    warm = probe(1)
    assert [(k, f) for k, f, _ in warm] == [('hit', name)], warm
    # Changing the IR under the same declaration name must miss.
    other = probe(2)
    assert other[0][0] == 'emit' and other[0][1] != name, other
    for bad in (original[:12], original[:-1] + bytes([original[-1] ^ 1]),
                (cache / other[0][1]).read_bytes()):
        blob.write_bytes(bad)
        assert probe(1)[0][0] == 'emit' and blob.read_bytes() == original
    assert not probe(1, 'off')
    assert not probe(1, blob)
    assert probe(1, None)[0][0] == 'emit'
    assert (wd / 'sinter-meta' / name).read_bytes() == original
    (wd / '.lake/build').mkdir(parents=True)
    assert probe(1, None)[0][0] == 'emit'
    assert (wd / '.lake/build/sinter-meta' / name).read_bytes() == original
    race = wd / 'race'
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda _: probe(1, race), range(4)))
    assert list(race.iterdir()) == [race / name]
    assert (race / name).read_bytes() == original
    print('fresh process, invalidation, corruption, opt-out, I/O failure and concurrent publication passed')

    # Includes published raw calls, escaping closures, recursive groups, runtime
    # helpers, dynamic Lean symbols and boxed/stack arguments.
    for src in ['Closures.lean', 'ClosureChecks.lean']:
        shutil.copyfile(HERE / src, wd / src)
    os.environ['LEAN_PATH'] = str(wd)
    invoke(wd, 'off', exe, '-j1', '-o', 'Closures.olean', 'Closures.lean')
    cmd = (exe, '-j1', '-o', 'ClosureChecks.olean', 'ClosureChecks.lean')
    ref, _ = invoke(wd, 'off', *cmd)
    expected = (wd / 'ClosureChecks.olean').read_bytes()
    for mode in ['emit', 'hit']:
        out, events = invoke(wd, cache, *cmd)
        assert ref == out and 'closure and reference checks passed' in out
        assert (wd / 'ClosureChecks.olean').read_bytes() == expected
        counts = collections.Counter(k for k, _, _ in events)
        assert counts[mode] >= 5, counts
        print('closures', counts)
    del os.environ['LEAN_PATH']


def child_cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def benchmark(lake, wd, rounds, large):
    # Each fresh importer runs the same tactic on variable inputs. Independent
    # non-inlined helpers make repeated compilation visible above startup noise.
    count, steps = (224, 48) if large else (96, 24)
    print('helpers', count, 'multiply-adds per helper', steps)
    modules = [f'Use{i}' for i in range(8)]
    (wd / 'lakefile.toml').write_text('name = "cachebench"\nprecompileModules = false\n'
        'defaultTargets = ["Cases"]\n[[lean_lib]]\nname = "Cases"\n'
        f'roots = {json.dumps(["Cases", "Hot", *modules])}\n')
    helpers = ['import Lean.Elab.Tactic.Basic', 'open Lean Elab Tactic']
    calls = []
    for i in range(count):
        expr = 'x'
        for j in range(steps):
            expr = f'({expr} * 131 + {1+i+j})'
        helpers.append(f'@[noinline] def hot{i} (x : UInt64) := {expr}')
        calls.append(f'    acc := hot{i} acc')
    expected = 1
    for _ in range(8):
        for i in range(count):
            for j in range(steps):
                expected = (expected * 131 + 1+i+j) % 2**64
    helpers += ['elab "check_hot" : tactic => do', '  let mut acc : UInt64 := 1',
                '  for _ in [:8] do', *calls,
                f'  if acc != {expected} then throwError "unexpected checksum"',
                '  closeMainGoal `check_hot (mkConst `True.intro)']
    (wd / 'Hot.lean').write_text('\n'.join(helpers) + '\n')
    (wd / 'Cases.lean').write_text(''.join(f'import {m}\n' for m in modules))
    for m in modules:
        (wd / (m + '.lean')).write_text('import Hot\nexample : True := by check_hot\n')
    # Establish the imported olean once. Vary a source comment to force new
    # elaboration jobs without clearing Lake artifacts between measurements.
    invoke(wd, 'off', lake, 'build', '+Hot')
    cache = wd / 'bench'
    def build(i, mode, trace):
        for m in modules:
            (wd / (m + '.lean')).write_text(
                f'import Hot\nexample : True := by check_hot\n-- measurement {i}\n')
        initial_cpu = child_cpu()
        start = time.monotonic()
        _, events = invoke(wd, mode, lake, '-v', 'build', trace=trace)
        elapsed = time.monotonic() - start
        cpu = child_cpu() - initial_cpu
        hashes = [hashlib.sha256((wd / '.lake/build/lib/lean' / (m + '.olean')).read_bytes()).digest()
                  for m in modules]
        return (elapsed, cpu), events, hashes

    _, _, expected_hashes = build(-1, cache, False)
    samples = {'off': [], 'warm': []}
    for i in range(rounds):
        for label in (['off', 'warm'] if i % 2 == 0 else ['warm', 'off']):
            t, _, hashes = build(f'{i}-{label}', 'off' if label == 'off' else cache, False)
            assert hashes == expected_hashes, label
            samples[label].append(t)
    for column, metric in enumerate(['wall', 'cpu']):
        medians = {}
        for label, measurements in samples.items():
            times = [m[column] for m in measurements]
            medians[label] = statistics.median(times)
            print(metric, label, times, 'median', medians[label])
        print(metric, 'speedup', medians['off'] / medians['warm'])
    _, control, _ = build('trace-off', 'off', True)
    emits = [int(t) for k, _, t in control if k == 'uncached']
    print('uncached', len(emits), 'median emit ns', statistics.median(emits))
    _, events, _ = build('trace-on', cache, True)
    hits = [int(t) for k, _, t in events if k == 'hit']
    assert not any(k == 'emit' for k, _, _ in events)
    print('hits', len(hits), 'median hit ns', statistics.median(hits))
    print('provider speedup', statistics.median(emits) / statistics.median(hits))
    assert min(len(emits), len(hits)) >= len(modules) * count


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean', type=Path)
    parser.add_argument('--rounds', default=0, type=int)
    parser.add_argument('--large', action='store_true', help='exercise 224 larger tactic helpers')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exe = args.lean.absolute()
        check(exe, Path(tmp))
        if args.rounds:
            benchmark(exe.with_name('lake'), Path(tmp), args.rounds, args.large)
