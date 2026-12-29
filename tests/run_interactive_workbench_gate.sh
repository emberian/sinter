#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# The byte reader is part of the *compiler*. The emitted library stands alone.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ "$(uname -sm)" != "Linux x86_64" ]]; then
  echo "This gate executes x86-64 Linux ELF." >&2
  exit 1
fi
out=build/interactive-workbench
mkdir -p "$out"
LEAN_NUM_THREADS=2 lake build +Trjitt.ByteBounds:dynlib Sinter.Elab.LiveBench >"$out/build.log" 2>&1 || {
  tail -80 "$out/build.log" >&2
  exit 1
}

elaborate() {
  LEAN_NUM_THREADS=2 lake env env LEAN_NUM_THREADS=2 lean -j2 -DwarningAsError=true "$@"
}
log="$out/demo.log"
elaborate tests/interactive_workbench_demo.lean 2>&1 | tee "$log"
if grep -Eq 'PANIC|uncaught exception|error:' "$log"; then exit 1; fi
for needle in 'Workbench.erased  .zero [0, 2]' 'Workbench.inc  .zero' \
  'csimp Workbench.sourceInc → Workbench.inc by Workbench.sourceInc_eq' \
  '2 transfers to fields' '.borrowed' '.owned' 'reuseCtor v' 'reset v' 'dup v' 'ctorBox tag=' 'mkPap fn=' \
  'spill slot' 'ObservePt' 'bb0 +0x' 'ANF boxes 1 → 0 | PAPs 1 → 0' \
  'reuses 0 → 1' 'spills 0/0' '[native] Workbench.dictionary 40 = 42' \
  '[native] Workbench.twice 21 = 42' '[native] Workbench.redirected 41 = 42' \
  'l_Workbench_dictionary'; do
  grep -Fq "$needle" "$log" || { echo "Missing $needle" >&2; exit 1; }
done

# The demo guards the precise error message. Also check the unguarded command
# fails on the assertion line, independently of #guard_msgs formatting.
cat >"$out/reject.lean" <<'LEAN'
/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Elab.Schedule
inductive Branch where
  | leaf
  | fork (l r : Branch)
def grow (t : Branch) := Branch.fork t t
#sinter_schedule grow do
  perceus_borrows
  assert_zero_alloc
  lower_ssa
  emit_certified
LEAN
if elaborate "$out/reject.lean" >"$out/reject.log" 2>&1; then
  echo "allocating function passed the ratchet" >&2
  exit 1
fi
line=$(grep -n '^  assert_zero_alloc' "$out/reject.lean" | cut -d: -f1)
grep -F "reject.lean:$line:2: error: Sinter assert_zero_alloc failed: observed 1 fresh ctorBox" "$out/reject.log"

# This Lean file imports neither the compiler nor the source function. The
# fallback is outside the range of every expected result.
cat >"$out/consumer.lean" <<'LEAN'
/- SPDX-License-Identifier: AGPL-3.0-only -/
@[extern "l_Workbench_dictionary"] def Workbench.dictionary (_ : Nat) : Nat := 0

#eval show IO Unit from do
  for n in (List.range 1024 ++ [2^32, 2^62, 2^63 - 3]) do
    let v := Workbench.dictionary n
    unless v == n + 2 do
      throw (IO.userError s!"expected {n+2} at {n}, got {v}")
  IO.println "[PASS] 1027 native results through --load-dynlib"
LEAN
plugin="$out/dictionary.so"
# Check every displayed instruction boundary against its reported offset.
# The scheduled x86 listing must be byte-for-byte the body after the
# unary argument adapter in the ELF, not a second, default compilation.
python3 - "$log" "$plugin" <<'PYTHON'
import re
import sys
from pathlib import Path

text = Path(sys.argv[1]).read_text()
image = Path(sys.argv[2]).read_bytes()
listing = text.split("Workbench.dictionary · explicit schedule\n", 1)[1]
for isa in ("x86-64", "ARM64"):
    section = listing.split(isa + "  ", 1)[1]
    size = int(section.split()[0])
    body = bytearray()
    for line in section.splitlines()[2:]:
        if line.startswith("  bb"):
            assert int(line.split("+0x")[1], 16) == len(body)
            continue
        insn = re.match(r"^  ([0-9a-f]{8})  ((?:[0-9a-f]{2} )+)", line)
        if not insn:
            break
        assert int(insn[1], 16) == len(body)
        bs = bytes.fromhex(insn[2])
        assert (len(bs) == 4 if isa == "ARM64" else 1 <= len(bs) <= 15)
        body.extend(bs)
    assert len(body) == size > 0
    if isa == "x86-64":
        assert image[4096:4099] == bytes.fromhex("48 89 fe")
        assert image[4099:4099 + size] == body
    print(f"[PASS] {isa} instruction boundaries cover {size} bytes")
PYTHON
readelf -dW "$plugin" >"$out/dynamic.txt"
grep -Fq '(SYMTAB)' "$out/dynamic.txt"
if grep -Fq '(NEEDED)' "$out/dynamic.txt"; then
  echo "plugin has dynamic dependencies" >&2
  exit 1
fi
LEAN_NUM_THREADS=2 lean -j2 -DwarningAsError=true --load-dynlib="$plugin" "$out/consumer.lean" | tee "$out/consumer.log"
grep -Fq '[PASS] 1027 native results' "$out/consumer.log"
echo '[PASS] interactive Sinter workbench'
