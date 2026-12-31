#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
sinterc=${SINTERC:-$PWD/.lake/build/bin/sinterc}
fork=${LEAN_SINTER:-/tmp/lean4-sinter-v4.37.1/r3/bin/lean}
[[ $sinterc = /* ]] || sinterc=$PWD/$sinterc
[[ -x $sinterc && -x $fork ]] || { echo "Build sinterc and set LEAN_SINTER to the patched lean" >&2; exit 2; }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
p=$(lean --print-prefix)
export LEAN_PATH="$PWD/.lake/build/lib/lean:$p/lib/lean" LEAN_NUM_THREADS=4
unset LEAN_SINTER_TRACE LEAN_SINTER_WORKER LEAN_SINTER_FUEL
lean -DwarningAsError=true -o "$out/Inputs.olean" tests/decide/Inputs.lean
decide() { "$sinterc" decide "$out/Inputs.olean" --entry "Reflection.$1" --expected "$2"; }
for entry in yes nested throughLiar external usesExternal throughLet wide carry; do decide "$entry" true; done
for entry in no liar throughProof wrapped; do decide "$entry" false; done
# The result of the Bool eliminator in dite still takes a proof.
for entry in nested dependent; do
  "$sinterc" decide "$p/lib/lean/Init/Prelude.olean" "$out/Inputs.olean" --entry "Reflection.$entry" --expected true
done
# Supply the actual recursive definitions, with their code generation
# annotations, as well as the constructors used by Int.natAbs.
for entry in power absolute; do
  "$sinterc" decide "$p/lib/lean/Init/Prelude.olean" "$p/lib/lean/Init/Data/Int/Basic.olean" \
    "$out/Inputs.olean" --entry "Reflection.$entry" --expected true
done
# A fallback value for an opaque extern is never a logical body.
if "$sinterc" decide "$out/Inputs.olean" --entry Reflection.usesExternalOpaque >"$out/ext" 2>&1; then exit 1; fi
grep -q 'bodylessOpaque Reflection.externalOpaque' "$out/ext"
for entry in yes usesOpaque usesAxiom choice takesArg number missing; do
  if decide "$entry" false >"$out/log" 2>&1; then echo "unexpected success: $entry" >&2; exit 1; fi
  grep -Fq "sinterc decide:" "$out/log"
done
# Exercise the runner's independent instruction and stack discipline.
[[ $("$sinterc" --sinter-bool-leaf 6a0358c3) == 3 ]]
for bad in 6a0258c3 6a0358c390 6a0358595a83f8030f44d15258c3 6a035859c3; do
  if "$sinterc" --sinter-bool-leaf "$bad"; then exit 1; fi
done
# A malformed slab cannot authorize execution. A truncated frame is EOF.
{ printf '48\n'; head -c48 /dev/zero; } | "$sinterc" decide-worker > "$out/replies"
diff -u <(printf 'R2!\n') "$out/replies"
printf '48\nMACHKENV' | "$sinterc" decide-worker > "$out/replies"
[[ ! -s "$out/replies" ]]
check_kernel_errors() {
  local name
  for name in mustFail rejectDecideFalse rejectImpl rejectChoice rejectAxiom; do
    grep -Fq "(kernel) declaration type mismatch, '$name'" "$1"
  done
}
for engine in "$p/bin/lean" "$fork"; do
  export LEAN_SINTER_WORKER=$sinterc LEAN_SINTER_TRACE=1
  for file in BigNat Finite BoolTree Cache Primitives ProofRelevance; do
    "$engine" -DwarningAsError=true tests/decide/"$file".lean >"$out/$file" 2>&1 || { cat "$out/$file"; exit 1; }
  done
  if "$engine" tests/decide/Negative.lean >"$out/negative" 2>&1; then exit 1; fi
  for i in {7..12}; do grep -q "Negative.lean:$i:.*error:" "$out/negative"; done
  if "$engine" tests/decide/KernelNegative.lean >"$out/wrong" 2>&1; then exit 1; fi
  check_kernel_errors "$out/wrong"
  if "$engine" tests/decide/ProofBlocked.lean >"$out/proofbad" 2>&1; then exit 1; fi
  for name in rejectFalse rejectProofSorry rejectNatChoice rejectPanic rejectWordSize; do
    grep -Fq "(kernel) declaration type mismatch, 'ProofBlocked.$name'" "$out/proofbad"
  done
  if "$engine" tests/decide/GraphNegative.lean >"$out/graphbad" 2>&1; then exit 1; fi
  [[ $(grep -c 'error' "$out/graphbad") == 4 ]] || { cat "$out/graphbad"; exit 1; }
  for name in rejectHead rejectNegated rejectCached rejectMessage; do
    grep -Fq "(kernel) declaration type mismatch, 'GraphNegative.$name'" "$out/graphbad"
  done
  if "$engine" tests/decide/Blocked.lean >"$out/blocked" 2>&1; then exit 1; fi
  for name in rejectHidden rejectSorry rejectUnusedAxiom rejectWrongBody rejectWrap; do
    grep -Fq "(kernel) declaration type mismatch, '$name'" "$out/blocked"
  done
done
[[ $(grep -c 'sinter: graph compiled=' "$out/graphbad") == 2 ]]
[[ $(grep -c 'sinter: native .*bool=1' "$out/graphbad") == 1 ]]
[[ $(grep -c 'sinter: native .*bool=0' "$out/graphbad") == 1 ]]
grep -Fq 'sinter: rejected Classical.choice' "$out/graphbad"
grep -Fq 'sinter: rejected GraphNegative.invalidMessage' "$out/graphbad"
grep -Eq 'sinter: rejected sorry[[:alpha:]]+' "$out/proofbad"
for reason in ProofBlocked.myFalse Classical.choice; do
  grep -Fq "sinter: rejected $reason" "$out/proofbad"
done
[[ $(grep -c 'sinter: fallback' "$out/proofbad") == 5 ]]
if grep -q 'sinter: native' "$out/proofbad"; then exit 1; fi
grep -q 'sinter: width-dependent result' "$out/proofbad"
grep -Fq 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/ProofRelevance"
grep -Eq 'sinter: graph .*bits=1' "$out/ProofRelevance"
[[ $(grep -c 'sinter: fallback' "$out/ProofRelevance") == 2 ]]
[[ $(grep -c 'sinter: graph trap' "$out/ProofRelevance") == 2 ]]
[[ $(grep -c 'sinter: native .*bool=1' "$out/ProofRelevance") == 8 ]]
[[ $(grep -c 'sinter: native .*bool=0' "$out/ProofRelevance") == 3 ]]
[[ $(grep -c 'worker declined query, retained table' "$out/ProofRelevance") == 2 ]]
# The first request following both refusals reuses the prior lookup.
awk '/worker declined query/ {n++} n==2 && /sinter: send/ {ok=($0 ~ /decls=0 /); exit} END {exit !ok}' "$out/ProofRelevance"
for side in left right; do
  for bit in 0 1; do grep -q "budget side=$side want=$bit" "$out/BoolTree"; done
done
grep -q 'native .*bool=1' "$out/BoolTree"
grep -q 'native .*bool=0' "$out/BoolTree"
grep -q 'native .*bool=0' "$out/wrong"
[[ $(grep -c 'sinter: native .*bool=0' "$out/wrong") -ge 2 ]]
for reason in Classical.choice assumedBit; do grep -Fq "sinter: rejected $reason" "$out/wrong"; done
grep -Eq 'sinter: rejected sorry[[:alpha:]]+' "$out/blocked"
for reason in hiddenBit arbitraryBit; do grep -Fq "sinter: rejected $reason" "$out/blocked"; done
[[ $(grep -c 'sinter: native .*bool=0' "$out/blocked") == 2 ]]
for pair in BigNat:1 Finite:2 BoolTree:6 Cache:5 Primitives:5; do
  log="$out/${pair%:*}"
  [[ $(grep -c 'sinter: native' "$log") == "${pair#*:}" ]] || { cat "$log"; exit 1; }
  if grep -q 'sinter: fallback' "$log"; then exit 1; fi
done
[[ $(grep -c 'sinter: send decls=0 ' "$out/Cache") == 4 ]]
[[ $(grep -c 'sinter: cached entry=' "$out/Cache") == 4 ]]
grep -Eq 'CMX .*local=[1-9]' "$out/BoolTree"
# A legacy always-true worker does not speak the framed protocol.
# An R2-speaking worker is trusted and must be selected accordingly.
printf '%s\n' '#!/bin/sh' 'while read -r line; do echo 1; done' > "$out/liar"
chmod +x "$out/liar"
if LEAN_SINTER_WORKER="$out/liar" "$fork" tests/decide/KernelNegative.lean >"$out/lie" 2>&1; then exit 1; fi
grep -q 'worker refusal or malformed reply' "$out/lie"
check_kernel_errors "$out/lie"
printf 'example : 2 + 2 = 4 := by decide\n' > "$out/cheap.lean"
"$fork" "$out/cheap.lean" > "$out/cheap" 2>&1
if grep -q 'sinter:' "$out/cheap"; then exit 1; fi
echo 'PASS sinter_decide'
