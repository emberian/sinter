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

# Both externs omit the erased type argument. One consumes the array,
# the other borrows it and returns a tagged size.
with tempfile.TemporaryDirectory() as tmp:
    Path(tmp, 'ArrayProbe.lean').write_text('''
@[noinline] def pushedSize (xs : Array Nat) (n : Nat) := (xs.push n).size
#eval show IO Unit from do
  for i in [:10] do
    IO.println (pushedSize #[i, i] i)
''')
    run = subprocess.run([exe, '-j1', 'ArrayProbe.lean'], cwd=tmp, env=env,
                         check=True, capture_output=True, text=True)
    assert run.stdout.split() == ['3'] * 10, run
    assert 'pushedSize native hits=7' in run.stderr, run

# Cross the shared cache threshold with a counter already in use. In the
# default configuration the provider starts for the scalar worker, but
# objectStep waits until its 1,024th call, including tail calls.
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)
    functions = ''.join(f'@[noinline] def helper{i} (n : Nat) := n + {i}\n' for i in range(72))
    # A many-slot helper must still become native after sustained work.
    chain = ' + '.join(['n'] + [str(i) for i in range(1, 41)])
    functions += f'''@[noinline] partial def largeStep (n k : Nat) : Nat :=
  if k == 0 then n else largeStep ({chain}) (k-1)
'''
    (path / 'Wide.lean').write_text(functions + '''
@[noinline] def scalarStep (n : UInt64) := n + 1
@[noinline] partial def objectStep (n k : Nat) : Nat :=
  if k == 0 then n else objectStep (n+1) (k-1)
''')
    subprocess.run([exe, '-j1', '-o', 'Wide.olean', 'Wide.lean'], cwd=tmp,
                   env=dict(env, LEAN_PATH='.', LEAN_SINTER_DISABLE='1'), check=True)
    visits = ''.join(f'  n := helper{i} n\n' for i in range(72))
    (path / 'Use.lean').write_text('''import Wide
#eval show IO Unit from do
  let mut n := objectStep 0 0
''' + visits + '''  IO.println (scalarStep (scalarStep (scalarStep (scalarStep n.toUInt64))))
  IO.println (objectStep n 1021)
#eval objectStep 7 0
#eval objectStep 8 0
#eval largeStep 0 1023
#eval largeStep 0 65535
''')
    for override in [False, True]:
        opts = dict(env, LEAN_PATH='.')
        if override:
            opts['LEAN_SINTER_META_LIB'] = str(exe.parent.parent / 'lib/lean' / provider)
        run = subprocess.run([exe, '-j1', 'Use.lean'], cwd=tmp, env=opts,
                             check=True, capture_output=True, text=True)
        assert run.stdout.split() == ['2560', '3577', '7', '8',
                                      str(820 * 1023), str(820 * 65535)], run
        assert 'scalarStep native hits=1\n' in run.stderr, run
        counts = re.findall(r'\[sinter-meta\] objectStep native hits=(\d+)', run.stderr)
        assert counts == ['1'] * (3 if override else 2), run
        counts = re.findall(r'\[sinter-meta\] largeStep native hits=(\d+)', run.stderr)
        assert counts == ['1'] * (2 if override else 1), run

# Each command starts a fresh interpreter. Imported IR must keep both
# its call counter and its native target across those boundaries.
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
    for name, override, repeats in [('Bridge', False, 5), ('Bridge', False, 6),
                                    ('Bridge', False, 10), ('Command', False, 3),
                                    ('Bridge', True, 1)]:
        (path / 'Use.lean').write_text(f'import {name}\n' + '#four 7\n' * repeats)
        opts = env.copy()
        if override:
            opts['LEAN_SINTER_META_LIB'] = str(exe.parent.parent / 'lib/lean' / provider)
        run = subprocess.run(['strace', '-qq', '-f', '-e', 'openat', '-o', 'log',
                              exe, '-j1', 'Use.lean'], cwd=tmp, env=opts,
                             check=True, capture_output=True, text=True)
        assert run.stdout.split() == ['11'] * repeats, run
        threshold = 4 if override or name == 'Command' else 24
        hits = max(0, repeats * 4 - threshold + 1)
        assert (path / 'log').read_text().count(provider) == int(hits > 0), run
        counts = re.findall(r'\[sinter-meta\] step native hits=(\d+)', run.stderr)
        assert sum(map(int, counts)) == hits, run
        assert run.stderr.count('[sinter-meta] step published\n') == int(hits > 0), run

    # Free a separate import while the command environment is still live.
    # Reusing the original declaration address must start a fresh generation.
    (path / 'Reload.lean').write_text('''import Command
import Lean.Environment
unsafe def reload : IO Unit :=
  Lean.withImportModules #[{ module := `Init.Prelude }] {} fun _ => pure ()
#four 7
#four 7
#eval reload
#four 7
#four 7
''')
    run = subprocess.run([exe, '-j1', 'Reload.lean'], cwd=tmp, env=env,
                         check=True, capture_output=True, text=True)
    assert run.stdout.split() == ['11'] * 4, run
    assert run.stderr.count('[sinter-meta] step published\n') == 2, run
    assert re.findall(r'step native hits=(\d+)', run.stderr) == ['1', '4'] * 2, run

# Load new definitions under the same name, both at the original index
# and in a larger table. No declaration may escape its environment.
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)
    opts = dict(env, LEAN_PATH='.', LEAN_SINTER_DISABLE='1')
    for name, padding, result in [('First', 0, 37), ('Other', 0, 54), ('Next', 128, 91)]:
        defs = ''.join(f'def pad{i} : Nat := {i}\n' for i in range(padding))
        (path / f'{name}.lean').write_text(defs + f'def changed : Nat := {result}\n')
        subprocess.run([exe, '-j1', '-o', name + '.olean', name + '.lean'], cwd=tmp,
                       env=opts, check=True)
    (path / 'Switch.lean').write_text('''import Lean.Environment
open Lean
unsafe def readChanged (mod : Name) : IO Unit :=
  withImportModules #[{module := mod, isMeta := true}] {} fun env => do
    let n ← IO.ofExcept (env.evalConst Nat {} `changed)
    IO.println n
#eval do
  for m in [`First, `Other, `Next, `Next, `First] do readChanged m
''')
    run = subprocess.run([exe, '-j1', 'Switch.lean'], cwd=tmp, env=opts,
                         capture_output=True, text=True)
    assert run.returncode == 0 and run.stdout.split() == ['37', '54', '91', '91', '37'], run

# Exercise real closed quotations and initialized module state. The floating
# point conversions must honor the runtime's canonical NaN representation.
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)
    (path / 'Quoted.lean').write_text('''import Lean
open Lean Elab Tactic
initialize counter : IO.Ref Nat ← IO.mkRef 0
@[noinline] def tick : IO Unit := counter.modify (· + 1)
@[noinline] def fp (x : UInt64) := (Float.ofBits x + 1).toBits
@[noinline] def fp32 (x : UInt32) := (Float32.ofBits x * 2).toBits
syntax "next!" num : term
macro_rules | `(next! $n:num) => `(Nat.succ $n)
elab "checkNext" : tactic => do evalTactic (← `(tactic| rfl))
''')
    (path / 'Use.lean').write_text('''import Quoted
#eval show IO Unit from do
  for i in [:12] do
    tick
    unless fp (0x7ff0000000000001 + i.toUInt64) == 0x7ff8000000000000 do
      throw (IO.userError "Float")
    unless fp32 (0x7f800001 + i.toUInt32) == 0x7fc00000 do
      throw (IO.userError "Float32")
  IO.println (← counter.get)
''' + 'example : next! 7 = 8 := by checkNext\n' * 12)
    subprocess.run([exe, '-j1', '-o', 'Quoted.olean', 'Quoted.lean'], cwd=tmp,
                   env=dict(env, LEAN_SINTER_DISABLE='1'), check=True)
    run = subprocess.run([exe, '-j1', 'Use.lean'], cwd=tmp, env=env,
                         check=True, capture_output=True, text=True)
    assert run.stdout.strip() == '12', run
    for name in ['tick', 'fp', 'fp32', r'\S*macroRules_[^. ]+', r'\S*elabRules_[^. ]+']:
        assert re.search(rf'\[sinter-meta\] {name} native hits=[1-9]', run.stderr), run
