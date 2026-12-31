#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
ulimit -s 262144
cli=.lake/build/bin/sinterc
out=$(mktemp -d .lake/toolchain-cache-XXXXXXXX)
echo "Artifacts in $out"
lib=$(lean --print-prefix)/lib/lean
find "$lib"/{Init,Std,Lean,Lake}{,.olean} -name '*.olean' | LC_ALL=C sort > "$out/libs"
cat > "$out/Seed.lean" <<'LEAN'
import Lean
def main (args : List String) : IO Unit := do
  let names := args.map Lean.Name.mkSimple
  let set := names.foldl (fun s n => s.insert n) ({} : Std.HashSet Lean.Name)
  IO.println set.size
LEAN
cat > "$out/Client.lean" <<'LEAN'
import Lean
def main (args : List String) : IO Unit := do
  IO.println (args.filterMap String.toNat?).sum
  let names := args.map Lean.Name.mkSimple
  let set := names.foldl (fun s n => s.insert n) ({} : Std.HashSet Lean.Name)
  IO.println set.size
LEAN
for f in Seed Client; do
  lean -R "$out" -o "$out/$f.olean" "$out/$f.lean"
done
common=(compile-olean --lib-list "$out/libs" --entry main --exe --verify --no-csimp
    --allow-partial --fuel 2048 --profile)
catargs=(--catalog "$out/sinter-catalog.bin")
bank="$out/sinter-stdlib.cache"
"$cli" "${common[@]}" "$out/Seed.olean" --jobs 8 "${catargs[@]}" \
  --write-stdlib-cache "$bank" -o "$out/seed"
test -s "$bank"
cp "$bank" "$out/original"
"$cli" "${common[@]}" "$out/Client.olean" --jobs 1 --no-catalog -o "$out/raw" 2>"$out/raw.log"
! grep -q STDLIB "$out/raw.log"
client=("${common[@]}" "$out/Client.olean" --jobs 8 "${catargs[@]}")
"$cli" "${client[@]}" -o "$out/cached" 2>"$out/cached.log"
grep -E '^STDLIB hits=[1-9][0-9]* ' "$out/cached.log"
grep -E '^ERASURE prepared=[0-9]+ independent=[1-9][0-9]*$' "$out/cached.log"
cmp "$out/raw" "$out/cached"
cmp "$bank" "$out/original"
[[ $("$out/cached" 13 7 13) == $'33\n2' ]]
# Preserve a runnable ELF while changing the hash of the compiler.
cp "$cli" "$out/other"
printf x >> "$out/other"
"$out/other" "${client[@]}" -o "$out/version" 2>"$out/version.log"
grep -Fx 'STDLIB compiler mismatch' "$out/version.log"
cmp "$out/raw" "$out/version"
truncate -s 128 "$bank"
"$cli" "${client[@]}" -o "$out/truncated" 2>"$out/truncated.log"
grep -F 'STDLIB loaded=0 ' "$out/truncated.log"
cmp "$out/raw" "$out/truncated"
test "$(stat -c %s "$bank")" = 128
if "$cli" "${client[@]}" --fast --write-stdlib-cache "$out/rejected" -o "$out/fast"; then
  echo 'unexpected unchecked cache publication' >&2
  exit 1
fi
test ! -e "$out/rejected"
echo 'Verified cross-project toolchain cache and cold fallbacks'
