#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Build, check, and time the wide benchmark packs. Linux x86-64, Python >= 3.10."""
import argparse
import csv
import hashlib
import importlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import signal
import statistics
import subprocess as sp
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(1, str(HERE.parent))
PACKS = ('community', 'compiler', 'mixed', 'upstream', 'projects')
MAIN = """
def main (args : List String) : IO Unit := do
  IO.println (bench (args.headD "0").toNat!)
"""


def digest(b):
    return hashlib.sha256(b).hexdigest()


def save(path, value):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')
    tmp.replace(path)


def load_pack(pack, args):
    if pack == 'upstream' and args.upstream_json:
        cases = json.loads(args.upstream_json.read_text())
    else:
        cases = importlib.import_module(pack).CASES
    for key in cases:
        if not re.fullmatch(r'[a-z][a-z0-9_-]*', key):
            raise ValueError(f'invalid case name {key!r}')
    return cases


def invoke(cmd, directory, env, log, timeout):
    start = time.perf_counter()
    if guard := env.get('SINTER_BUILD_GUARD'):
        cmd = [sys.executable, guard, directory / (log+'.rss.json'), *cmd]
    with (directory / log).open('wb') as stream:
        with sp.Popen(cmd, cwd=directory, env=env, stdout=stream,
                      stderr=sp.STDOUT, start_new_session=True) as proc:
            try:
                status = proc.wait(timeout)
            except sp.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                raise
    if status:
        lines = (directory / log).read_text(errors='replace').splitlines()
        # A printed compiler invocation can be much longer than the diagnostic.
        messages = [s for s in lines if 'error' in s.lower() or s.startswith('sinterc:')]
        detail = '\n'.join(messages or lines[-6:])[:1400]
        raise ValueError(f'{log} exited {status} · {detail}')
    return (time.perf_counter() - start) * 1000


def project_sources(case):
    if 'repo' not in case:
        return {}
    from projects import pins
    return pins(case)


def project_objects(work, case, env, args, command):
    from projects import checked, path_for
    if not args.projects:
        raise ValueError('projects needs --projects pointing to the verified sources')
    # Isolate equal module names across projects. Never put the checkout
    # on LEAN_PATH or load any of its build tools or prebuilt artifacts.
    tag = digest(json.dumps(project_sources(case)).encode())
    local = work / tag
    objects = []
    for i, unit in enumerate(case['units']):
        data = checked(args.projects/path_for(case, unit), case['digest'][unit])
        src = local / (unit+'.lean')
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_bytes(data)
        obj = src.with_suffix('.c')
        command('dependency-'+str(i), [args.lean, '-R', local, '-Dcompiler.postponeCompile=false',
                '-o', src.with_suffix('.olean'), '-c', obj, src], dict(env, LEAN_PATH=str(local)))
        objects.append(obj)
    env['LEAN_PATH'] = str(local) + os.pathsep + env['LEAN_PATH']
    return objects


def inputs(work, case, env, args, command):
    """Prepare the same Lean source for stock and all Sinter paths."""
    (work / 'Work.lean').write_text(case['source'] + '\n' + MAIN)
    if 'repo' in case:
        return project_objects(work, case, env, args, command)
    objects = []
    if project := case.get('project'):
        if not args.zoo:
            raise ValueError('community needs --zoo pointing to the staged modules')
        project_dir = (args.zoo / project).resolve()
        env['LEAN_PATH'] = str(project_dir) + os.pathsep + env['LEAN_PATH']
        from community_zoo import sources
        objects = [project_dir / (unit + '.c') for unit in sources(project)]
    return objects


def build(item):
    pack, name, case, args = item
    work = args.output / pack / name
    work.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS='2')
    env['LEAN_PATH'] = os.pathsep.join([str(work), *[str(Path(p).resolve())
        for p in env.get('LEAN_PATH', '').split(os.pathsep) if p]])
    row = dict(pack=pack, case=name, family=case['family'],
               n=case['n'], small=case.get('small', 17), description=case['description'],
               source=digest(case['source'].encode()), build_ms={}, errors={}, images={})
    if 'expected' in case:
        row['expected'] = case['expected']
    if 'repo' in case:
        row.update(project=case['repo'], pins=project_sources(case))
    elif 'project' in case:
        row['project'] = case['project']

    libraries_for_case = case.get('link_libs', []) if args.allow_ffi else []
    row['link_libs'] = libraries_for_case

    def command(stage, cmd, context=env):
        row['build_ms'][stage] = invoke(cmd, work, context, stage+'.log', args.build_timeout)

    def libraries(modules, target):
        # Build independent, trusted library lemmas without the client on LEAN_PATH.
        paths = [p for p in env['LEAN_PATH'].split(os.pathsep) if p and p != str(work)]
        context = dict(env, LEAN_PATH=os.pathsep.join([str(target), *paths]))
        sources = args.laws.parent
        row['laws'] = {}
        for mod in modules:
            source = sources / (mod+'.lean')
            row['laws'][mod] = digest(source.read_bytes())
            command('law-'+mod, [args.lean, '-R', sources, '-DwarningAsError=true',
                    '-o', target / (mod+'.olean'), source], context)
        return dict(env, LEAN_PATH=os.pathsep.join([str(work),context['LEAN_PATH']]))

    def link(label):
        path = work / label
        row['images'][label] = dict(bytes=path.stat().st_size, sha=digest(path.read_bytes()))

    try:
        objects = inputs(work, case, env, args, command)
        row['imports'] = {(str(p.relative_to(work)) if 'repo' in case else p.name): digest(p.with_suffix('.olean').read_bytes()) for p in objects}
        command('front', [args.lean, '-Dcompiler.postponeCompile=false', '-o', 'Work.olean',
                          '-c', 'Work.c', 'Work.lean'])
    except Exception as exc:
        row['errors']['source'] = str(exc)
    else:
        try:
            if pack == 'compiler':
                from compiler import stock_objects
                mods = re.findall(r'^import\s+(Sinter\.[\w.]+)', case['source'], re.M)
                command('imports', [args.lean, '--run', ROOT/'tests/real_apps_bench/Imports.lean', *mods])
                objects = stock_objects((work/'imports.log').read_text().splitlines(),args.overrides)
            command('stock', [args.leanc, '-O3', '-DNDEBUG', 'Work.c', *objects, '-o', 'stock'])
            link('stock')
        except Exception as exc:
            row['errors']['stock'] = str(exc)
        if not args.stock_only:
            variants = [('ordinary', ['--attempts', '0']), ('auto', [])]
            modules = args.packs.get(row.get('project'))
            if modules:
                variants.append(('auto_laws', ['--laws', modules[-1]]))
            for label, extra in variants:
                try:
                    report = label+'.json'
                    cmd = [sys.executable, ROOT/'tools/sinter_optimize.py',
                           'Work', '--entry', 'bench', '--allow-partial',
                           '--lean', args.lean, '--sinterc', args.sinterc,
                           '--report', report, *extra, '-o', label]
                    if libraries_for_case:
                        cmd.append('--allow-ffi')
                        for library in libraries_for_case:
                            cmd.extend(['--link-lib',library])
                    if label == 'auto_laws':
                        with tempfile.TemporaryDirectory(dir=work) as target:
                            command(label, cmd, libraries(modules, Path(target)))
                    else:
                        command(label, cmd)
                    plan = json.loads((work / report).read_text())
                    link(label)
                    row['images'][label].update(entry=plan['compiledEntry'],
                        search_ms=plan['plan']['elapsedUs']/1000, cuts=plan['plan']['cuts'],
                        fallback=plan.get('nativeFallback'), stages_ms=plan['stagesMs'])
                except Exception as exc:
                    row['errors'][label] = str(exc)
    save(work / 'build.json', row)
    print('BUILD', pack, name, sorted(row['images']), list(row['errors']), flush=True)
    return row


def execute(path, n, timeout):
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start = time.perf_counter_ns()
        with sp.Popen([path, str(n)], stdout=out, stderr=err, start_new_session=True) as proc:
            def stop(signum, frame):
                raise TimeoutError(f'{path.name} at {n} timed out after {timeout}s')
            old = signal.signal(signal.SIGALRM, stop)
            try:
                signal.setitimer(signal.ITIMER_REAL, timeout)
                _, status, usage = os.wait4(proc.pid, 0)
                proc.returncode = os.waitstatus_to_exitcode(status)
                wall = (time.perf_counter_ns() - start) * 1e-6
            except TimeoutError:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                raise
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
                signal.signal(signal.SIGALRM, old)
            out.seek(0)
            raw = out.read(128)
            if proc.returncode or not re.fullmatch(rb'[0-9]+\n', raw):
                err.seek(0)
                raise ValueError(f'{path.name} at {n} exit {proc.returncode} stdout {raw!r} stderr {err.read(200)!r}')
            err.seek(0)
            diagnostics = hashlib.sha256()
            for chunk in iter(lambda: err.read(65536), b''):
                diagnostics.update(chunk)
            return int(raw), diagnostics.hexdigest(), [1000*(usage.ru_utime+usage.ru_stime), wall, usage.ru_maxrss]


def measure(item):
    pack, name, case, args = item
    work = args.output / pack / name
    row = json.loads((work/'build.json').read_text())
    if row.get('pins', {}) != project_sources(case):
        raise ValueError(f'stale pinned modules for {name}')
    if (row['source'],row['n'],row['small']) != (digest(case['source'].encode()),case['n'],case.get('small',17)):
        raise ValueError(f'stale input {name}')
    if 'expected' in case:
        row['expected'] = case['expected']
    row.update(answers={}, diagnostics={}, samples={}, cpu_ms={}, wall_ms={}, cpu=args.cpu)
    sizes = list(dict.fromkeys([0, 1, row['small'], row['n']//3+7, row['n'], row['n']+13]))
    valid = []
    if 'stock' not in row['images']:
        row['errors'].setdefault('reference', 'no stock executable')
        save(work / 'result.json', row)
        print('SKIP',pack,name,'no reference',flush=True)
        return row
    for label, image in row['images'].items():
        if args.stock_only and label != 'stock':
            continue
        try:
            if digest((work/label).read_bytes()) != image['sha']:
                raise ValueError('image changed since build')
            with tempfile.TemporaryDirectory() as tmp:
                text = Path(tmp) / 'code'
                sp.run(['objcopy','-O','binary','-j','.text',work/label,text], check=True)
                if not text.stat().st_size:
                    raise ValueError('empty native text')
                image['text'] = digest(text.read_bytes())
            for k in sizes:
                value, stderr, _ = execute(work/label, k, args.timeout)
                if label == 'stock':
                    row['answers'][k] = value
                    row['diagnostics'][k] = stderr
                if stderr != row['diagnostics'][k]:
                    raise ValueError(f'{label} at {k} stderr differs from stock')
                want = row['answers'][k]
                if k == row['small'] and 'expected' in row and want != row['expected']:
                    raise ValueError(f"independent oracle {row['expected']} disagrees with stock {want}")
                if value != want:
                    raise ValueError(f'{label} at {k} expected {want}, got {value}')
            valid.append(label)
        except Exception as exc:
            row['errors'][label] = str(exc)
            if label == 'stock':
                break
    if 'stock' in valid:
        for label in valid:
            row['samples'][label] = []
        for trial in range(args.rounds):
            if trial % 2 == 0:
                order = valid.copy()
                random.Random(193+trial).shuffle(order)
            else:
                order.reverse()
            for label in order:
                if label in row['errors']:
                    continue
                try:
                    value, stderr, sample = execute(work/label, row['n'], args.timeout)
                    if value != row['answers'][row['n']] or stderr != row['diagnostics'][row['n']]:
                        raise ValueError('output changed during timing')
                    row['samples'][label].append(sample)
                except Exception as exc:
                    row['errors'][label] = str(exc)
        for label, samples in row['samples'].items():
            if len(samples) == args.rounds:
                row['cpu_ms'][label] = statistics.median(x[0] for x in samples)
                row['wall_ms'][label] = statistics.median(x[1] for x in samples)
    save(work / 'result.json', row)
    print('RESULT',pack,name,row['cpu_ms'],list(row['errors']),flush=True)
    return row


def summary(rows, dest):
    save(dest/'results.json', rows)
    with (dest/'results.csv').open('w', newline='') as f:
        writer = csv.writer(f)
        writer.writerow(['pack','id','family','n','stock_cpu_ms','ordinary_cpu_ms',
                         'auto_cpu_ms','stock_wall_ms','ordinary_wall_ms','auto_wall_ms',
                         'auto_speedup','search_ms','entry','text_changed','failure','detail',
                         'auto_laws_cpu_ms','auto_laws_wall_ms','laws_entry','laws_text_changed'])
        for r in rows:
            cpu,wall = r['cpu_ms'],r['wall_ms']
            image = r['images'].get('auto',{})
            assisted = r['images'].get('auto_laws',{})
            keys = ('stock','ordinary','auto')
            ratio = cpu['stock']/cpu['auto'] if cpu.get('stock') and cpu.get('auto') else ''
            writer.writerow([r['pack'],r['case'],r['family'],r['n'],
                *(cpu.get(k,'') for k in keys), *(wall.get(k,'') for k in keys),
                ratio,image.get('search_ms',''),image.get('entry',''),
                image['text'] != r['images']['ordinary']['text']
                if 'text' in image and 'text' in r['images'].get('ordinary',{}) else '',
                ','.join(r['errors']),str(r['errors']) if r['errors'] else '',
                cpu.get('auto_laws',''), wall.get('auto_laws',''), assisted.get('entry',''),
                assisted['text'] != image['text'] if 'text' in assisted and 'text' in image else ''])
    groups = list(dict.fromkeys(row['pack'] for row in rows))
    with (dest/'summary.csv').open('w', newline='') as out:
        stats = csv.writer(out)
        stats.writerow(['pack','cases','stock_pass','paired','faster_than_stock','auto_changes',
                        'stock_ms','ordinary_ms','auto_ms','stock_over_auto','geomean'])
        for pack in [*groups, 'total']:
            members = [r for r in rows if r['pack'] == pack or pack == 'total']
            stock = sum('stock' in r['cpu_ms'] for r in members)
            good = [r for r in members if all(r['cpu_ms'].get(k,0) > 0
                                             for k in ('stock','ordinary','auto'))]
            sums = [sum(r['cpu_ms'][k] for r in good) for k in ('stock','ordinary','auto')]
            ratios = [r['cpu_ms']['stock']/r['cpu_ms']['auto'] for r in good]
            changes = sum(r['images']['ordinary']['text'] != r['images']['auto']['text'] for r in good)
            wins = sum(v > 1 for v in ratios)
            stats.writerow([pack,len(members),stock,len(good),wins,changes,*sums,
                            sums[0]/sums[2] if good else '',statistics.geometric_mean(ratios) if good else ''])
            print(f'{pack} · {len(good)}/{len(members)} paired · {changes} changed · {wins} faster than stock')
    from impact import write_impact
    write_impact(rows, dest)
    for row in rows:
        if row['errors']:
            print('FAILED',row['pack'],row['case'],list(row['errors']))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--pack', action='append', choices=PACKS, help='repeatable, default all')
    ap.add_argument('--stock-only', action='store_true')
    ap.add_argument('--phase', choices=('build','measure','both','report'), default='both')
    ap.add_argument('--output', type=Path, required=True)
    ap.add_argument('--zoo', type=Path)
    ap.add_argument('--allow-ffi', action='store_true',
                    help='trust typed externs on cases explicitly declaring shared libraries')
    ap.add_argument('--projects', type=Path, help='verified sources from stage_projects.py')
    ap.add_argument('--case', action='append', help='restrict to a case name, repeatable')
    ap.add_argument('--laws', type=Path, help='JSON mapping projects to ordered Lean law modules')
    ap.add_argument('--upstream-json', type=Path)
    ap.add_argument('--lean', default='lean')
    ap.add_argument('--leanc', default='leanc')
    ap.add_argument('--sinterc', default=os.environ.get('SINTERC') or shutil.which('sinterc') or
                    str(ROOT/'.lake/build/bin/sinterc'))
    ap.add_argument('--objects', type=Path, help='optional JSON with stock module object overrides')
    ap.add_argument('--jobs', type=int, choices=(1,2,3), default=1)
    ap.add_argument('--rounds', type=int, default=6)
    ap.add_argument('--cpu', type=int)
    ap.add_argument('--timeout', type=float, default=12)
    ap.add_argument('--build-timeout', type=float, default=180)
    args = ap.parse_args()
    if min(args.rounds,args.timeout,args.build_timeout) <= 0:
        ap.error('timing limits must be positive')
    args.output = args.output.resolve()
    args.output.mkdir(exist_ok=True, parents=True)
    args.overrides = json.loads(args.objects.read_text()) if args.objects else {}
    args.packs = {}
    if args.laws:
        args.laws = args.laws.resolve()
        args.packs = json.loads(args.laws.read_text())
        if not isinstance(args.packs, dict) or not all(
                isinstance(seq, list) and seq and all(isinstance(mod, str) and
                    re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', mod) and mod != 'Work' for mod in seq)
                for seq in args.packs.values()):
            ap.error('expected a project map with nonempty lists of simple law module names')
    items=[]
    selection = args.pack or [p for p in PACKS if p != 'projects' or args.projects]
    for pack in dict.fromkeys(selection):
        cases=load_pack(pack,args)
        items.extend((pack,n,cases[n],args) for n in sorted(cases))
    if args.case:
        wanted = set(args.case)
        items = [i for i in items if i[1] in wanted]
        missing = wanted - {i[1] for i in items}
        if missing:
            ap.error(f'unknown cases in selected packs {sorted(missing)}')
    if args.phase == 'report':
        rows = []
        for pack,name,case,_ in items:
            row = json.loads((args.output/pack/name/'result.json').read_text())
            if (row.get('pins', {}) != project_sources(case) or
                    (row['source'],row['n']) != (digest(case['source'].encode()),case['n'])):
                raise ValueError(f'stale measurements for {name}')
            rows.append(row)
        summary(rows,args.output)
        if any(r['errors'] for r in rows):
            raise SystemExit(1)
        return
    if args.phase != 'measure':
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            builds = list(pool.map(build,items))
        if args.phase == 'build' and any(r['errors'] for r in builds):
            raise SystemExit(1)
    if args.phase != 'build':
        if args.cpu is not None:
            os.sched_setaffinity(0,{args.cpu})
        rows=[measure(item) for item in items]
        summary(rows,args.output)
        if any(r['errors'] for r in rows):
            raise SystemExit(1)


if __name__=='__main__':
    main()
