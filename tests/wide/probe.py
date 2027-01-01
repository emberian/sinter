# SPDX-License-Identifier: AGPL-3.0-only
"""Single-project worker launched in a disposable sandbox by census.py."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

INPUTS = (0, 1, 3, 7, 17, 31)
EXPORT = """
@[export sinter_census_probe]
def sinterCensusProbe (x : Nat) : Nat := bench x
"""


def run(command, timeout=15, numeric=False):
    p = subprocess.run(command, capture_output=True, timeout=timeout)
    text = p.stdout.decode(errors='replace')
    errors = p.stderr.decode(errors='replace')
    if p.returncode or 'PANIC' in errors or 'PANIC' in text:
        raise ValueError(f'{p.returncode} {(errors + text)[:400]}')
    if numeric:
        if errors or not re.fullmatch('[0-9]+\n', text):
            raise ValueError(f'output {text[:100]!r} {errors[:100]!r}')
        return int(text)
    return text


def build_sinter():
    library = run(['lean', '--run', '/Imports.lean', 'Subject'])
    catalog = [s for s in library.splitlines() if s.startswith('/lean/lib/lean/') and s.endswith('.olean')]
    Path('imports').write_text(''.join(s+'\n' for s in catalog))
    run(['/sinterc', 'compile-olean', '--lib-list', 'imports', 'Subject.olean', 'Work.olean',
         '--entry', 'bench', '--exe', '--verify', '--no-catalog', '--allow-partial',
         '--jobs', '2', '-o', 'sinter'])


def build_stock():
    # Rename any application entry, including when the source has its own main.
    opts = ['leanc', '-O3', '-DNDEBUG']
    run([*opts, '-Dmain=upstream_main', '-c', 'Subject.c', '-o', 'Subject.o'], timeout=28)
    run([*opts, 'Subject.o', 'Work.c', '/probe.c', '-Wl,--threads=2,--no-as-needed', '-lleanshared', '-o', 'stock'])


def check(label, build):
    result = {'status':'build'}
    try:
        start = time.monotonic()
        build()
        result.update(status='run', build_ms=round((time.monotonic()-start)*1000, 2), answers=[])
        result['bytes'] = Path(label).stat().st_size
        result['sha'] = hashlib.sha256(Path(label).read_bytes()).hexdigest()
        for n in INPUTS:
            result['answers'].append(run(['./'+label, str(n)], timeout=2, numeric=True))
        result['status'] = 'ok'
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        result['error'] = str(exc)
    return result


def probe():
    row = {'status':'source'}
    try:
        source = sys.stdin.read()
        Path('Work.lean').write_text(source + EXPORT)
        for unit in ['Subject', 'Work']:
            run(['lean', '-Dcompiler.postponeCompile=false', '-o', unit+'.olean',
                 '-c', unit+'.c', unit+'.lean'])
        row['stock'] = check('stock', build_stock)
        row['sinter'] = check('sinter', build_sinter)
        row['status'] = 'compared'
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        row['error'] = str(exc)
    print(json.dumps(row))


if __name__ == '__main__':
    probe()
