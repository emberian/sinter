#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Fetch exact Lean inputs and compare a project function in two native executables."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile
from urllib.parse import quote
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent


def inputs(row):
    unit = row['unit']
    digest = dict(row['units'])[unit]
    if (not re.fullmatch('[0-9a-f]{64}', digest) or not re.fullmatch('[0-9a-f]{40}',row['rev'])
            or not re.fullmatch(r'[\w.-]+/[\w.-]+',row['repo'])
            or any(p in ('', '.', '..') for p in (row['repo']+'/'+unit).split('/'))):
        raise ValueError(f"invalid pin for {row['repo']}")
    url = f"https://raw.githubusercontent.com/{row['repo']}/{row['rev']}/{quote(unit)}"
    return digest, url


def materialize(row, path, fetch=False):
    digest, url = inputs(row)
    file = path / (digest+'.lean')
    if fetch and not file.exists():
        with urlopen(url, timeout=40) as response:
            data = response.read(500001)
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError('unexpected content at '+url)
        with file.open('xb') as dest:
            dest.write(data)
    if hashlib.sha256(file.read_bytes()).hexdigest() != digest:
        raise ValueError(f'changed source {file}')
    return file


def sandbox(prefix, compiler):
    # Restrict each job to its verified input, a toolchain and disposable
    # outputs. No network, local home, package builds or shared project cache.
    args = ['bwrap', '--unshare-all', '--die-with-parent',
            '--ro-bind', '/usr', '/usr', '--symlink', 'usr/bin', '/bin',
            '--symlink', 'usr/lib', '/lib', '--symlink', 'usr/lib64', '/lib64',
            '--ro-bind', prefix, '/lean', '--ro-bind', compiler, '/sinterc',
            '--ro-bind', HERE/'probe.py', '/probe.py', '--ro-bind', HERE/'probe.c', '/probe.c',
            '--ro-bind', HERE.parent/'real_apps_bench/Imports.lean', '/Imports.lean',
            '--proc', '/proc', '--dev', '/dev', '--tmpfs', '/tmp', '--clearenv']
    env = dict(PATH='/lean/bin:/usr/bin', LD_LIBRARY_PATH='/lean/lib/lean', HOME='/tmp',
               LEAN_SYSROOT='/lean', LEAN_PATH='/out', LEAN_NUM_THREADS='2', MIMALLOC_PURGE_DELAY='0')
    for k,v in env.items():
        args.extend(['--setenv',k,v])
    return args


def evaluate(row, args, wrapper):
    file = materialize(row, args.sources, args.fetch)
    if not args.run:
        return {'status':'verified'}
    with tempfile.TemporaryDirectory() as temp:
        cmd = [*wrapper,'--bind',temp,'/out','--ro-bind',file,'/out/Subject.lean',
               '--chdir','/out','prlimit','--cpu=40','--fsize=67108864','--core=0',
               '--','python3','-I','/probe.py']
        if guard := os.environ.get('SINTER_BUILD_GUARD'):
            cmd = [sys.executable, guard, args.output/(file.stem+'.rss.json'), *cmd]
        proc = sp.run(cmd,input=row['driver'].encode(),capture_output=True,timeout=115)
        if proc.returncode:
            raise RuntimeError(f"sandbox exit {proc.returncode} {proc.stderr[-300:]!r}")
        result = json.loads(proc.stdout.splitlines()[0])
    if result['status'] == 'compared':
        a,b = result['stock'],result['sinter']
        if a['status'] != 'ok':
            status = 'stock_'+a['status']
        elif a['answers'] != row['reference']:
            status = 'reference_difference'
        elif b['status'] != 'ok':
            status = 'sinter_'+b['status']
        else:
            status = 'pass' if a['answers'] == b['answers'] else 'difference'
        result.update(status=status)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--index', type=Path, default=HERE/'registry.jsonl')
    parser.add_argument('--repo', action='append', help='owner/repository, repeatable')
    parser.add_argument('--sources', type=Path)
    parser.add_argument('--fetch', action='store_true', help='download missing pinned files')
    parser.add_argument('--run', action='store_true', help='compare with native stock Lean')
    parser.add_argument('--sinterc', type=Path, default=HERE.parents[1]/'.lake/build/bin/sinterc')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--jobs', type=int, default=2, choices=range(1,9))
    args = parser.parse_args()
    rows = [r for r in map(json.loads,args.index.read_text().splitlines()) if 'driver' in r]
    if args.repo:
        rows = [r for r in rows if r['repo'] in args.repo]
        if set(args.repo) != {r['repo'] for r in rows}:
            parser.error('requested repository not in the executable collection')
    if not args.sources and not args.run and not args.fetch:
        for r in rows:
            print(r['repo'], r['target'], *inputs(r))
        return
    if not args.sources or not args.output:
        parser.error('supply --sources and --output')
    args.sources = args.sources.resolve()
    args.sources.mkdir(parents=True,exist_ok=True)
    args.output.mkdir(parents=True,exist_ok=True)
    wrapper = []
    if args.run:
        prefix = sp.check_output(['lean','--print-prefix'],text=True).strip()
        compiler = args.sinterc.resolve(strict=True)
        wrapper = sandbox(prefix,compiler)
        print('compiler',hashlib.sha256(compiler.read_bytes()).hexdigest(),flush=True)
    scores = Counter()
    with (args.output/'results.jsonl').open('w') as ledger, ThreadPoolExecutor(args.jobs) as pool:
        tasks = {pool.submit(evaluate,r,args,wrapper):r for r in rows}
        for task in as_completed(tasks):
            row = tasks[task]
            try:
                out = task.result()
            except Exception as exc:
                out = {'status':'error','error':str(exc)[:500]}
            scores[out['status']] += 1
            print(json.dumps(dict(out,repo=row['repo'],rev=row['rev'],target=row['target'],
                                  digest=inputs(row)[0],reference=row['reference'])),file=ledger,flush=True)
            if sum(scores.values()) % 25 == 0:
                print(dict(scores),flush=True)
    print(dict(scores))
    if scores.keys() - {'pass','verified'}:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
