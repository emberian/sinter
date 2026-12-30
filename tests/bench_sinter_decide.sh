#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
fork=${LEAN_SINTER:-/tmp/lean4-sinter-v4.37.1/r3/bin/lean}
sinterc=${SINTERC:-$PWD/.lake/build/bin/sinterc}
p=$(lean --print-prefix)
export LEAN_NUM_THREADS=4 LEAN_PATH="$PWD/.lake/build/lib/lean:$p/lib/lean"
out=${OUT:-build/decide-bench}
mkdir -p "$out"
unset LEAN_SINTER_WORKER LEAN_SINTER_TRACE LEAN_SINTER_FUEL
samples=${SAMPLES:-3}
[[ $samples =~ ^[1-5]$ && $sinterc = /* && -x $sinterc && -x $fork ]] || exit 2
files=(Sinter/Runtime/FixedPrefix.lean tests/decide/{BigNat,Finite,IndexSweep,Paged,Negative,KernelNegative,Blocked,BoolTree,Cache,Primitives}.lean)
if (($#)); then files=("$@"); fi
printf 'file\tsample\tengine\twall_s\tmaxrss_KiB\tstatus\tprobes\thits\tfallbacks\n'
for file in "${files[@]}"; do
  name=$(basename "$file" .lean)
  sha256sum "$file" > "$out/$name.sha256"
  if [[ $file == Sinter/Runtime/FixedPrefix.lean ]]; then
    grep -q '^9e989652a793d9ebeea16699f7c429e5c4a30f90c59c09cfa1bd475bd2134aea ' "$out/$name.sha256"
  fi
  for ((sample=1; sample<=samples; sample++)); do
    engines=(stock patched)
    if ((sample % 2 == 0)); then engines=(patched stock); fi
    for engine in "${engines[@]}"; do
      log="$out/$name.$sample.$engine"
      cmd=("$p/bin/lean")
      if [[ $engine == patched ]]; then
        cmd=(env "LEAN_SINTER_WORKER=$sinterc" LEAN_SINTER_TRACE=1 "$fork")
      fi
      status=0
      /usr/bin/time -q -o "$log.time" -f $'%e\t%M' "${cmd[@]}" "$file" >"$log" 2>&1 || status=$?
      if [[ $name == Negative ]]; then
        [[ $status == 1 && $(grep -c 'Negative.lean:.*error:' "$log") == 6 ]] || exit 1
        for i in {7..12}; do grep -q "Negative.lean:$i:.*error:" "$log"; done
      elif [[ $name == KernelNegative || $name == Blocked || $name == ProofBlocked ]]; then
        [[ $status == 1 && $(grep -c 'error:' "$log") == 5 ]] || { cat "$log"; exit 1; }
        grep -F '(kernel) declaration type mismatch,' "$log" | sort > "$log.errors"
        [[ $(wc -l < "$log.errors") == 5 ]] || exit 1
        if grep -q 'sinter: native .*bool=1' "$log"; then exit 1; fi
      elif ((status != 0)); then cat "$log" >&2; exit "$status"
      fi
      probes=$(grep -c 'sinter: budget' "$log" || true)
      hits=$(grep -c 'sinter: native' "$log" || true)
      fallbacks=$(grep -c 'sinter: fallback' "$log" || true)
      printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$name" "$sample" "$engine" "$(cat "$log.time")" \
        "$status" "$probes" "$hits" "$fallbacks"
      if [[ $engine == patched && $name == FixedPrefix ]]; then
        [[ $probes == 97 && $hits == 97 && $fallbacks == 0 ]] || exit 1
        [[ $(grep -c 'sinter: native .*bool=1' "$log") == 97 ]] || exit 1
      fi
      sha256sum -c --status "$out/$name.sha256"
    done
    if [[ $name == Negative ]]; then
      diff -u "$out/$name.$sample.stock" "$out/$name.$sample.patched"
    elif [[ $name == KernelNegative || $name == Blocked || $name == ProofBlocked ]]; then
      diff -u "$out/$name.$sample.stock.errors" "$out/$name.$sample.patched.errors"
    fi
  done
done
