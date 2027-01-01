#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Explain how much of a wide run's CPU change came from each program."""
import argparse
import csv
import json
from pathlib import Path


def identity(row):
    return row['pack'] + '/' + row['case']


def compare(rows, before, after, previous=None):
    for row in rows:
        key = identity(row)
        base = row if previous is None else previous.get(key)
        if after == 'auto_laws' and not (row.get('laws') or after in row['images']
                                         or after in row['errors']):
            continue
        info = dict(case=key, status='unpaired')
        if not base or before not in base['cpu_ms'] or after not in row['cpu_ms']:
            yield info
            continue
        if previous is not None:
            if any(base.get(k) != row.get(k) for k in ('n','source','imports','small')):
                yield dict(info, status='changed input')
                continue
            if base['images']['stock']['text'] != row['images']['stock']['text']:
                yield dict(info, status='changed stock code')
                continue
            if base['answers'] != row['answers'] or (
                    'diagnostics' in base and 'diagnostics' in row and base['diagnostics'] != row['diagnostics']):
                yield dict(info, status='changed reference checks')
                continue
        left, right = base['images'][before], row['images'][after]
        src, dst = base['cpu_ms'][before], row['cpu_ms'][after]
        if not src or not dst:
            yield dict(info, status='zero timing')
            continue
        paired = ''
        if previous is None:
            samples = list(zip(row['samples'][before], row['samples'][after], strict=True))
            faster = all(b[i] < a[i] for a,b in samples for i in (0,1))
            slower = all(b[i] > a[i] for a,b in samples for i in (0,1))
            paired = 'faster' if faster else 'slower' if slower else 'mixed'
        yield dict(case=key, status='measured', before_ms=src, after_ms=dst,
                   saved_ms=src-dst, speedup=src/dst, every_round=paired,
                   text_changed=left['text'] != right['text'], entry=right.get('entry',''),
                   cuts=len(right.get('cuts',[])), fallback=bool(right.get('fallback')))


def write_impact(rows, dest, previous=None):
    pairs = [('stock','auto'), ('ordinary','auto'), ('auto','auto_laws')]
    filename = 'impact.csv'
    if previous is not None:
        pairs = [('ordinary','ordinary'), ('auto','auto'), ('auto_laws','auto_laws')]
        filename = 'revision-impact.csv'
    columns = ['comparison','case','status','before_ms','after_ms','saved_ms','speedup',
               'every_round','text_changed','entry','cuts','fallback']
    with (dest/filename).open('w', newline='') as stream:
        writer = csv.DictWriter(stream, columns)
        writer.writeheader()
        for before,after in pairs:
            label = f'{before} to {after}' if previous is None else f'previous to current {after}'
            cases = sorted(compare(rows, before, after, previous),
                           key=lambda x: x.get('saved_ms',-float('inf')), reverse=True)
            writer.writerows(dict(comparison=label, **r) for r in cases)
            good = [r for r in cases if r['status']=='measured']
            if not good:
                continue
            # The ledger retains all observations. Never credit a timing
            # difference on unchanged machine code to a new optimization.
            changed = [r for r in good if r['text_changed']]
            gross = sum(max(r['saved_ms'], 0) for r in changed)
            loss = sum(max(-r['saved_ms'], 0) for r in changed)
            leaders = [r for r in changed[:2] if r['saved_ms'] > 0]
            line = (f"{label} · {len(good)}/{len(cases)} measured · {len(changed)} text changes"
                    f" · changed code saved {gross:.2f} ms and lost {loss:.2f} ms")
            if leaders:
                share = sum(r['saved_ms'] for r in leaders)/gross
                line += f" · {share:.1%} of savings from {', '.join(r['case'] for r in leaders)}"
            print(line)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--previous', type=Path)
    args = parser.parse_args()
    baseline = None
    if args.previous:
        baseline = {identity(r):r for r in json.loads((args.previous/'results.json').read_text())}
    write_impact(json.loads((args.directory/'results.json').read_text()), args.directory, baseline)
