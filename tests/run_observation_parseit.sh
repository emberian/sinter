#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# After lake build Sinter.Elab.ObservationAuto Sinter.Core.ObservationParser sinterc, pass the
# staged lean4-parseit directory containing Subject.olean, Driver.olean and imports.txt.
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
p=$(cd "${1:?expected the staged lean4-parseit directory}" && pwd)
cd "$(dirname "$0")/.."
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
lib=${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}
export LEAN_PATH="$out:$p:$lib${LEAN_PATH:+:$LEAN_PATH}"
mods=("$p"/ParseIt/{Prelude,Error,Basic,Combinators}.olean "$p"/{Subject,Driver}.olean
      "$lib"/Sinter/Core/Observation{Parser,Selector,Spine,Block,Reduce}.olean)
for m in ParseLaws Fusion Slice Workload AutoLaws AutoDynamic Dispatch AutoClient Dynamic Batch Ascii Sequence SequenceRules TestSequence; do
  lean -DwarningAsError=true -o "$out/$m.olean" "tests/observations/parseit/$m.lean"
  mods+=("$out/$m.olean")
done
for entry in zooBench autoBench autoRaw autoRawB ParseWork.{raw,one,two,three}{,B} ParseAscii.{raw,fast} SequenceTest.{score,fast}; do
  flags=()
  case "$entry" in
    autoBench|ParseAscii.fast) ;;
    *) flags+=(--allow-partial) ;;
  esac
  "$cli" compile-olean --lib-list "$p/imports.txt" "${mods[@]}" --entry "$entry" --no-catalog \
    --jobs 2 --exe --verify "${flags[@]}" -o "$out/$entry" |tee "$out/$entry.log"
  grep -Eq '(^|[^[:digit:]])0 csimps' "$out/$entry.log"
  if (( ${#flags[@]} == 0 )); then grep -q 'containsPartialDefs=false' "$out/$entry.log"; fi
done
lean -DwarningAsError=true --run tests/observations/parseit/Check.lean "$out"
