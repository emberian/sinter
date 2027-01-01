#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Profile the largest measured wide-suite CPU deficits with Callgrind."""
import argparse
from bisect import bisect_right
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess as sp
import tempfile


def instruction_counts(path, n, expected, valgrind, timeout):
    # Attribute each instruction once. A cost following a calls= record
    # belongs to the callee and would count that execution a second time.
    with tempfile.TemporaryDirectory() as work:
        trace = Path(work) / 'trace'
        output = sp.check_output([
            valgrind, '--tool=callgrind', '--dump-instr=yes', '--compress-strings=no',
            '--compress-pos=no', '--callgrind-out-file='+str(trace), path, str(n)
        ], timeout=timeout, stderr=sp.PIPE)
        if output != expected:
            raise ValueError(f'profile output differs from stock at {n}')
        data = trace.read_text()
    total = int(data.rsplit('totals:',1)[1].strip())
    disasm = sp.check_output(['objdump','-dj','.text','--no-show-raw-insn',path],text=True)
    symbols = sorted((int(a,16),s) for a,s in
                     re.findall(r'^([0-9a-f]+) <(.+)>:',disasm,re.MULTILINE))
    addresses = [s[0] for s in symbols]
    counts = Counter()
    skip = False
    for line in data.splitlines():
        if line.startswith('calls='):
            skip = True
        elif line.startswith('0x'):
            parts = line.split()
            if not skip and len(parts) == 3:
                idx = bisect_right(addresses,int(parts[0],16))-1
                counts[symbols[idx][1] if idx >= 0 else 'unknown'] += int(parts[-1])
            skip = False
    if sum(counts.values()) != total:
        raise ValueError(f'attributed {sum(counts.values())} of {total} instructions')
    return total, counts


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('root', type=Path, help='output directory from run.py')
    ap.add_argument('--label', choices=['auto','ordinary'], default='auto')
    ap.add_argument('--limit', type=int, default=5)
    ap.add_argument('--divide', type=int, default=16,
                    help='divide the workload count by this amount for profiling')
    ap.add_argument('--case', action='append', help='select a particular workload, repeatable')
    ap.add_argument('--valgrind', default='valgrind')
    ap.add_argument('--timeout', type=int, default=120)
    args = ap.parse_args()
    if min(args.limit,args.divide,args.timeout) < 1:
        ap.error('limits and divider must be positive')
    rows = []
    for path in args.root.glob('*/*/result.json'):
        row = json.loads(path.read_text())
        cpu = row['cpu_ms']
        if not set([args.label,'stock']).issubset(cpu):
            continue
        if args.case and row['case'] not in args.case:
            continue
        rows.append((cpu[args.label]-cpu['stock'],path.parent,row))
    if not rows:
        ap.error('no matching measured pairs')
    failed = False
    with (args.root / ('hot-'+args.label+'.csv')).open('w',newline='') as file:
        writer = csv.writer(file)
        writer.writerow(['pack','case','cpu_gap_ms','n','sample_n','instructions','symbol','share','error'])
        for gap,work,row in sorted(rows,reverse=True)[:args.limit]:
            n = max(1,row['n']//args.divide)
            prefix = [row['pack'],row['case'],round(gap,4),row['n'],n]
            try:
                for label in ('stock',args.label):
                    if hashlib.sha256((work/label).read_bytes()).hexdigest() != row['images'][label]['sha']:
                        raise ValueError(f'{label} changed after timing')
                oracle = sp.check_output([work/'stock',str(n)],timeout=args.timeout)
                total,counts = instruction_counts(work/args.label,n,oracle,args.valgrind,args.timeout)
                for symbol,value in counts.most_common():
                    writer.writerow([*prefix,total,symbol,value/total,''])
                print(row['case'],n,total,counts.most_common(5),flush=True)
            except (ValueError,OSError,sp.SubprocessError) as error:
                writer.writerow([*prefix,'','','',str(error)])
                print(row['case'],error,flush=True)
                failed = True
    if failed:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
