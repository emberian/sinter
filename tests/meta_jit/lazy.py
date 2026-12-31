#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Test automatic provider discovery with the installed lean4-sinter ELF on Linux."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

exe = Path(sys.argv[1]).resolve()
provider = 'libsinter_meta_jit.so'
assert (exe.parent.parent / 'lib/lean' / provider).is_file()
env = {k: v for k, v in os.environ.items() if not k.startswith(('LEAN_', 'SINTER_'))}
env.update(SINTER_META_TRACE='1', LEAN_NUM_THREADS='1')


def probe(count, **extra):
    with tempfile.TemporaryDirectory() as tmp:
        term = '7'
        for _ in range(count):
            term = f'probe ({term})'
        src = f'@[noinline] def probe (n : UInt64) := n + 1\n#eval {term}\n'
        Path(tmp, 'Probe.lean').write_text(src)
        run = subprocess.run(['strace', '-qq', '-f', '-e', 'openat', '-o', 'log',
                              exe, '-j1', 'Probe.lean'], cwd=tmp, env={**env, **extra},
                             check=True, capture_output=True, text=True)
        assert run.stdout.strip() == str(7 + count), run
        opens = [line for line in Path(tmp, 'log').read_text().splitlines() if provider in line]
        return opens, run.stderr


for calls in (1, 3, 4, 5):
    opens, trace = probe(calls)
    assert len(opens) == int(calls >= 4), (calls, opens, trace)
    if calls >= 4:
        assert re.search(rf'\[sinter-meta\] probe native hits={calls - 3}\b', trace), trace
opens, trace = probe(5, LEAN_SINTER_DISABLE='1')
assert not opens and '[sinter-meta]' not in trace
opens, trace = probe(5, LEAN_SINTER_META_LIB='/nonexistent/' + provider)
assert len(opens) == 1 and 'ENOENT' in opens[0] and ' native hits=' not in trace

# A command from a transitive import should not start the JIT. The same
# command imported directly, or with an explicit provider, should.
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)
    (path / 'Command.lean').write_text('''import Lean.Elab.Command
open Lean Elab Command
@[noinline] def step (n : UInt64) := n + 1
elab "#four " n:num : command => do
  let x := step (step (step (step n.getNat.toUInt64)))
  logInfo m!"{x}"
''')
    (path / 'Bridge.lean').write_text('import Command\n')
    env['LEAN_PATH'] = '.'
    for name in ('Command', 'Bridge'):
        subprocess.run([exe, '-j1', '-o', name + '.olean', name + '.lean'], cwd=tmp,
                       env=dict(env, LEAN_SINTER_DISABLE='1'), check=True)
    for name, override in [('Bridge', False), ('Command', False), ('Bridge', True)]:
        (path / 'Use.lean').write_text(f'import {name}\n#four 7\n')
        opts = env.copy()
        if override:
            opts['LEAN_SINTER_META_LIB'] = str(exe.parent.parent / 'lib/lean' / provider)
        run = subprocess.run(['strace', '-qq', '-f', '-e', 'openat', '-o', 'log',
                              exe, '-j1', 'Use.lean'], cwd=tmp, env=opts,
                             check=True, capture_output=True, text=True)
        assert run.stdout.strip() == '11', run
        enabled = override or name == 'Command'
        assert (path / 'log').read_text().count(provider) == int(enabled), run
        assert ('step native hits=1' in run.stderr) == enabled, run
