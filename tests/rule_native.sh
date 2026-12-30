#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
out=$(mktemp -d .lake/rules.XXXXXXXX)
trap 'rm -rf "$out"' EXIT
cli=.lake/build/bin/sinterc
cat > "$out/Rules.lean" <<'LEAN'
import Sinter.Elab.Rules
@[sinter_inline_phase 1] def passthrough (n : Nat) := n
@[sinter_rule 2] theorem cancelPair (x : Nat) :
    passthrough (passthrough x) = x := rfl
LEAN
cat > "$out/Main.lean" <<'LEAN'
import Rules
def entry (x : Nat) := passthrough (passthrough (passthrough x))
LEAN
lake env lean -R "$out" -o "$out/Rules.olean" "$out/Rules.lean"
LEAN_PATH="$out" lake env lean -R "$out" -o "$out/Main.olean" "$out/Main.lean"
echo "$(lean --print-libdir)/Init/Prelude.olean" > "$out/inputs.list"
"$cli" compile-olean --lib-list "$out/inputs.list" --catalog "$out/catalog" "$out/Rules.olean" "$out/Main.olean" --entry entry --exe \
  --fuel 2 --profile --verify -o "$out/run" 2>"$out/log" || { cat "$out/log"; exit 1; }
cat "$out/log"
grep -q 'UNITS closed=false erasedHits=0' "$out/log"
grep -q 'RULE cancelPair fired phase=2 in entry' "$out/log"
grep -q 'RULE passthrough fired phase=1 in entry' "$out/log"
[[ $("$out/run" 42) == 42 ]]
# With the same fuel, erasure can handle the rewritten variable but
# cannot descend through the three unannotated calls.
sed -E 's/@\[sinter_(inline_phase|rule) [0-9]+\] //' "$out/Rules.lean" > "$out/Plain.lean"
lake env lean -R "$out" -o "$out/Plain.olean" "$out/Plain.lean"
if "$cli" compile-olean "$(lean --print-libdir)/Init/Prelude.olean" "$out/Plain.olean" "$out/Main.olean" --entry entry --exe \
    --fuel 2 -o "$out/unrewritten" 2>"$out/log"; then exit 1; fi
grep -q fuelExhausted "$out/log"
test ! -e "$out/unrewritten"
sed 's/inline_phase 1/inline_phase 2/' "$out/Rules.lean" > "$out/Conflict.lean"
lake env lean -R "$out" -o "$out/Conflict.olean" "$out/Conflict.lean"
if "$cli" compile-olean "$(lean --print-libdir)/Init/Prelude.olean" "$out/Conflict.olean" "$out/Main.olean" --entry entry --exe \
    -o "$out/rejected" 2>"$out/log"; then exit 1; fi
grep -q prematureInline "$out/log"
test ! -e "$out/rejected"
echo 'PASS persistent theorem, inline phase, conflict refusal and native execution'
