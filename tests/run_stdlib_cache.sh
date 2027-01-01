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
# Keep the text branch in both roots to exercise library call relocation.
cat > "$out/Seed.lean" <<'LEAN'
import Lean
def main (args : List String) : IO Unit := do
  let names := args.map Lean.Name.mkSimple
  let set := names.foldl (fun s n => s.insert n) ({} : Std.HashSet Lean.Name)
  IO.println set.size
  if args.contains "show" then IO.println (reprStr (args, args == args.reverse))
LEAN
cat > "$out/Client.lean" <<'LEAN'
import Lean
def main (args : List String) : IO Unit := do
  IO.println (args.filterMap String.toNat?).sum
  let names := args.map Lean.Name.mkSimple
  let set := names.foldl (fun s n => s.insert n) ({} : Std.HashSet Lean.Name)
  IO.println set.size
  if args.contains "show" then IO.println (reprStr (args, args == args.reverse))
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
grep -E '^ERASURE workers=[1-9][0-9]* exports=1$' "$out/raw.log" > "$out/erased"
grep -Fx -f "$out/erased" "$out/cached.log"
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
# The installer writes the native archive separately. A second project
# changes the final addresses and the order of the reachable procedures.
archive="$out/sinter-stdlib.x64.stencils"
"$cli" "${common[@]}" "$out/Seed.olean" --jobs 8 "${catargs[@]}" \
  --write-stdlib-cache "$archive" -o "$out/native-seed"
cmp "$out/seed" "$out/native-seed"
cp "$archive" "$out/archive-original"
"$cli" "${client[@]}" -o "$out/native" 2>"$out/native.log"
grep -E '^STDLIB hits=[1-9][0-9]* .*fixed=[1-9][0-9]* bytes=[1-9]' "$out/native.log"
# Distinct roots must reuse lifted library code. Runtime matches alone
# do not demonstrate that generated names and specializations rebind.
grep -E '^STDLIB manifest=[1-9][0-9]*/[0-9]+ lifted=[1-9][0-9]*/[0-9]+ specialized=[1-9].* relocated=[1-9]' "$out/native.log"
cmp "$out/raw" "$out/native"
"$out/raw" show 13 7 13 > "$out/raw.out"
"$out/native" show 13 7 13 > "$out/native.out"
cmp "$out/raw.out" "$out/native.out"
cmp "$archive" "$out/archive-original"
"$out/other" "${client[@]}" -o "$out/mismatch" 2>"$out/mismatch.log"
grep -Fx 'STDLIB compiler mismatch' "$out/mismatch.log"
cmp "$out/raw" "$out/mismatch"
# Mutate the first instruction of every stencil and recompute both
# checksums. A well-formed container cannot stand in for native replay.
cat > "$out/Mutate.lean" <<'LEAN'
def u32 (b : ByteArray) (pos : Nat) : Nat :=
  (List.range 4).foldr (fun i n => b[pos+i]!.toNat + 256*n) 0

def rechecksum (b : ByteArray) (start stop : Nat) : ByteArray := Id.run do
  let h := hash (b.extract start (stop-8))
  let mut b := b
  for j in [:8] do b := b.set! (stop-8+j) (h >>> (8*j).toUInt64).toUInt8
  return b

def main (args : List String) : IO Unit := do
  let path := args.head!
  let mut b ← IO.FS.readBinFile path
  let mut i := 16
  while i < b.size-8 do
    let base := i+20
    let stop := base + u32 b (i+16)
    let summary := base+12 + u32 b (base+8)
    let code := summary+8 + u32 b summary
    b := b.set! code (b[code]! ^^^ 1)
    b := rechecksum b base stop
    i := stop
  IO.FS.writeBinFile path (rechecksum b 0 b.size)
LEAN
lean --run "$out/Mutate.lean" "$archive"
if "$cli" "${client[@]}" -o "$out/forged" 2>"$out/forged.log"; then
  echo 'accepted modified machine text' >&2
  exit 1
fi
grep -F 'rejected process machine code' "$out/forged.log"
test ! -e "$out/forged"
truncate -s 64 "$archive"
"$cli" "${client[@]}" -o "$out/short" 2>"$out/short.log"
grep -F 'STDLIB loaded=0 ' "$out/short.log"
cmp "$out/raw" "$out/short"
echo 'Verified cross-project toolchain cache and cold fallbacks'
