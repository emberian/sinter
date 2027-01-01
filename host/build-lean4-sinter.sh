#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64 release relink. Run from the Sinter checkout.
# LEAN_SRC points to the matching Lean fork.
# Register the resulting directory with elan toolchain link sinter <dir>.
# Retain the stock release. Its headers, libraries and oleans are shared.
set -euo pipefail
[[ $(uname -sm) == "Linux x86_64" ]] || exit 2
: "${LEAN_SRC:?set LEAN_SRC to the Lean v4.37.1 source root}"
: "${LIBCXX_HEADERS:?set LIBCXX_HEADERS to the libc++ include/c++/v1 directory}"
: "${1:?pass a new toolchain directory}"
stock=$(lean --print-prefix)
revision=$("$stock/bin/lean" --githash)
[[ $revision == 6be762c4573d467cf3159beda61a8e74cc269a36 ]]
src=$(realpath "$LEAN_SRC")
hooks=$(realpath "${SINTER_HOOK_SRC:-$src}")
test -r "$hooks/src/kernel/sinter_bool.h"
grep -q sinter::before_region_free "$hooks/src/library/module.cpp"
grep -q lean_register_sinter_meta_v2 "$hooks/src/library/ir_interpreter.cpp"
providers="$PWD/.lake/build"
if [[ ! -x $providers/bin/sinterc || ! -x $providers/bin/sinter-ir-plugin ||
      ! -x $providers/bin/sinter-optimize || ! -r $providers/lib/lean/Sinter/Elab/ObservationDriver.olean ||
      ! -r $providers/bin/sinter_lean_abi.o || ! -r $providers/lib/libsinter_meta_jit.so ]]; then
    # Build from a private source tree. The compiler imports an ELF loader
    # and links the native library from the same Trjitt revision.
    work=$(mktemp -d)
    trap 'rm -rf -- "$work"' EXIT
    cp -R Sinter tools host lakefile.lean lean-toolchain "$work/"
    (
        if [[ -n ${SINTER_TRJITT_SRC:-} ]]; then
            SINTER_TRJITT_SRC=$(realpath "$SINTER_TRJITT_SRC")
            export SINTER_TRJITT_SRC
        fi
        cd "$work"
        bash host/prepare-source.sh
        "$stock/bin/lake" build sinterc sinter-optimize sinter-ir-plugin sinter_lean_abi.o libsinter_meta_jit
    )
    providers="$work/.lake/build"
fi
mkdir -p "$(dirname "$1")"
mkdir "$1"
root=$(realpath "$1")
mkdir "$root/bin" "$root/obj"
mkdir -p "$root/providers/bin"
cp "$providers/bin/sinterc" "$providers/bin/sinter-ir-plugin" "$providers/bin/sinter_lean_abi.o" \
   "$providers/bin/sinter-optimize" "$root/providers/bin/"
# The optimizer executes its Lean driver from module artifacts. Keep these
# private to the provider so ordinary projects never import them by accident.
planner="$root/providers/lib/lean"
mkdir -p "$planner"
LEAN_PATH= "$stock/bin/lean" --run host/PlannerModules.lean "$providers/lib/lean" > "$root/obj/planner-files"
grep -q '^./Sinter/Elab/ObservationDriver.olean$' "$root/obj/planner-files"
while IFS= read -r file; do
    mkdir -p "$planner/$(dirname "$file")"
    for ext in olean olean.server olean.private ir.sig ir; do
        part=${file%.olean}.$ext
        if [[ -f $providers/lib/lean/$part ]]; then
            cp "$providers/lib/lean/$part" "$planner/$part"
        fi
    done
done < "$root/obj/planner-files"
(cd "$planner"; find . -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum) > "$root/providers/planner.sha256"
# Give the executable a private lib/lean without writing through a symlink
# into the release. Install the matching plugin next to the release libraries.
mkdir -p "$root/lib/lean"
for item in "$stock"/lib/* "$stock"/lib/lean/*; do
    path=${item#"$stock/"}
    case $path in
        lib/lean|lib/lean/libsinter_meta_jit.so|lib/lean/libLake.a|lib/lean/libLake_shared.so) continue ;;
    esac
    ln -s "$item" "$root/$path"
done
cp "$providers/lib/libsinter_meta_jit.so" "$root/lib/lean/"
for item in include src share; do
    if [[ -d $stock/$item ]]; then ln -s "$stock/$item" "$root/$item"; fi
done
for item in "$stock"/bin/*; do
    case ${item##*/} in
        lean|leanchecker|lake) ;;
        *) ln -s "$item" "$root/bin/" ;;
    esac
done
# Build the inline Lean ABI helpers once. Plugin builds only link the used sections.
"$stock/bin/leanc" -O3 -DNDEBUG -ffunction-sections -fvisibility=hidden -fPIC \
    -c host/sinter_plugin.c -o "$root/providers/sinter_plugin.o"
# Replace the build runner and facets in a private copy of the release archive.
# Rebuild the shared library as well, since LakeMain loads it at startup.
lib="$root/lib/lean"
obj="$root/obj"
# Compile against the new facet types and module jobs. Shadow only these
# units, since the installed release owns the remaining Lake imports.
types="$obj/types/Lake/Build"
mkdir -p "$types"
for item in "$stock"/lib/lean/Lake/*; do
    [[ ${item##*/} == Build ]] || ln -s "$item" "$obj/types/Lake/"
done
for item in "$stock"/lib/lean/Lake/Build/*; do
    case ${item##*/} in Data.*|Module.*|Executable.*|Run.*) continue ;; esac
    ln -s "$item" "$types/"
done
lake_units=(Data Module Executable Run)
for facet in "${lake_units[@]}"; do
    LEAN_PATH="$obj/types" "$stock/bin/lean" -R "$hooks/src/lake" -o "$types/$facet.olean" \
        -c "$obj/$facet.c" "$hooks/src/lake/Lake/Build/$facet.lean"
    "$stock/bin/leanc" -O3 -DNDEBUG -DLEAN_EXPORTING -c "$obj/$facet.c" -o "$obj/$facet.c.o.export"
done
LEAN_PATH="$obj/types" "$stock/bin/lean" -R "$hooks/src/lake" -c "$obj/LakeMain.c" "$hooks/src/lake/LakeMain.lean"
"$stock/bin/leanc" -O3 -DNDEBUG -c "$obj/LakeMain.c" -o "$obj/LakeMain.o"
cp "$stock/lib/lean/libLake.a" "$lib/"
# Multiple Lake namespaces can have a Module.c.o.export. Select by initializer.
(
    cd "$obj"
    ar="$stock/bin/llvm-ar"
    archive="$lib/libLake.a"
    for facet in "${lake_units[@]}"; do
        member=$facet.c.o.export
        mkdir "$facet"
        count=$("$ar" t "$archive" | grep -Fxc "$member")
        for ((i=1; i<=count; ++i)); do
            (cd "$facet"; "$ar" xN "$i" "$archive" "$member")
            if nm --defined-only "$facet/$member" | grep -E " T initialize_Lake_Build_${facet}$" >/dev/null; then
                "$ar" dN "$i" "$archive" "$member"
                break
            fi
        done
        ((i <= count)) || exit 1
    done
    "$ar" qs "$archive" "${lake_units[@]/%/.c.o.export}"
)
shared=(-lInit_shared -lleanshared_3 -lleanshared_2 -lleanshared_1 -lleanshared)
"$stock/bin/leanc" -shared -o "$lib/libLake_shared.so" \
    -Wl,--whole-archive "$lib/libLake.a" -Wl,--no-whole-archive "$stock/lib/lean/libLeanExport.a" \
    -Wl,-z,defs -Wl,-soname=libLake_shared.so -Wl,-rpath,'$ORIGIN/..:$ORIGIN' "${shared[@]}"
"$stock/bin/leanc" -o "$root/bin/lake" "$obj/LakeMain.o" "$lib/libLake_shared.so" \
    "${shared[@]}" -Wl,-rpath,'$ORIGIN/../lib:$ORIGIN/../lib/lean'

# Index immutable release paths once. Project oleans stay outside this catalog.
find "$stock"/lib/lean/{Init,Std,Lean,Lake}{,.olean} -name '*.olean' | LC_ALL=C sort > "$lib/sinter-oleans.txt"
# Exercise the string, collection, name and JSON paths used by command
# line programs. Only procedures from the pinned manifest can enter the
# bank. Replay a second, read-only build before installing the worker.
cat > "$obj/Smoke.lean" <<'LEAN'
import Lean

def runSmoke (args : List String) : IO Unit := do
  if args.isEmpty then
    IO.println "sinter"
  else
    let mut counts : Std.HashMap String Nat := {}
    for s in args do
      counts := counts.insert s (counts.getD s 0 + 1)
    for (s,n) in counts.toList do
      IO.println s!"{s} {n}"
    let values := args.filterMap String.toNat?
    let names := values.map fun n => Lean.Name.num .anonymous n
    let set := names.foldl (fun s n => s.insert n) ({} : Std.HashSet Lean.Name)
    IO.println s!"{set.size} {values.sum} {names.length} {(values.toArray.qsort (· < ·)).toList}"
    let json := Lean.Json.mkObj (counts.toList.map fun (s,n) => (s,Lean.toJson n))
    IO.println json.compress

-- Keep the environment/olean boundary explicit. A standalone reader can
-- inspect the file with no loaded kernel environment.
def inspectImports (env : Option Lean.Environment) (names : List Lean.Name) : Nat :=
  match env with
  | none => names.length
  | some e =>
    names.foldl (fun n name => n + ((e.getModuleIdx? name).getD default).toNat)
      (e.imports.size + e.allImportedModuleNames.size)

-- Exercise concrete dictionary and iterator specializations. Keep this
-- driver outside the manifest, just like any other client of the bank.
def collectIndex (args : List String) : Nat := Id.run do
  let mut offsets : Std.HashMap Nat Nat := {}
  let mut tokens : Std.HashMap String Nat := {}
  let mut pairs : Std.HashMap (Nat × Nat) Nat := {}
  let mut seen : Std.HashSet Nat := {}
  let mut labels : Std.HashSet String := {}
  for (s,i) in args.zipIdx do
    let n := s.length
    offsets := offsets.insert i n
    tokens := tokens.insert s i
    pairs := pairs.insert (i,n) (i+n)
    seen := seen.insert n
    labels := labels.insert s
  let mut total := 0
  for (s,i) in tokens do
    if let some n := offsets[i]? then
      if labels.contains s && seen.contains n then
        total := total + pairs.getD (i,n) 0
    offsets := offsets.erase i
    labels := labels.erase s
  return total + offsets.size + labels.size + seen.toList.sum

def inspectLines (lines : List String) : Except String (Array String) := do
  let mut out := #[]
  for line in lines do
    for field in line.splitOn "." do
      if field.isEmpty then throw "empty component"
      out := out.push field
  return out

-- Cover both dictionary operations and formatting on the same small
-- input. These also reach the iterator, list and string implementations
-- used by clients that do not import the compiler.
def describeIndex (args : List String) : String := Id.run do
  let mut index : Std.HashMap String Nat := {}
  let mut ids : Std.HashMap Nat String := {}
  for (s,i) in args.zipIdx do
    index := index.insertIfNew s i
    ids := ids.insertIfNew i s
    index := index.alter s fun n => some (n.getD 0 + 1)
  let rows := index.filter fun s _ => s.all Lean.isIdRest
  let cols := rows.map fun k n => k.length + n
  let size := cols.fold (fun n _ i => n + i) 0
  let good := ids.all fun _ s => !s.isEmpty && Lean.isIdFirst s.front
  let large := index.any fun _ i => i > 8
  let chunks := args.flatMap fun s => s.splitOn "."
  let (small,rest) := chunks.partition fun s => s.length < 8
  let sizes := (small.map String.length).zip (rest.map String.length)
  let names := args.toArray.filter fun s => s.all Lean.isIdRest
  let values := names.filterMap String.toNat?
  let start := values.find? (· > 0)
  let pairs := names.zip (names.map String.length)
  let lengths := (pairs.map Prod.snd).toList
  let first := lengths.findSome? fun n => if n > 0 then some n else none
  let valid := lengths.all (· < 1024) && !rest.any String.isEmpty
  let data := args.map fun s => s.toUTF8.toList
  return reprStr (size,good,large,valid,sizes,start,first,data)

-- Parse a word index both as a list and an array. Use an error
-- continuation so the reader also needs the short-circuiting cases.
def wordValue (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s

def parseWord (s : String) : Except String (String × UInt64) := do
  let n ← wordValue s
  return (s,n.toUInt64)

def indexWords (args : List String) : Except String (Array String) := do
  let pairs ← args.mapM parseWord
  let mut names : Std.HashMap UInt64 String := {}
  let mut counts : Std.HashMap UInt32 UInt64 := {}
  for (name,key) in pairs do
    names := names.insert key name
    counts := counts.insert key.toUInt32 key
  let nums ← args.toArray.mapM wordValue
  let lookups := nums.map fun n => names[n.toUInt64]?
  let present := lookups.filter Option.isSome
  let hits := nums.filter fun n => counts.contains n.toUInt32
  let summary := hits.map fun n =>
    (counts[n.toUInt32]?).map (fun k => (names[k]?).map String.length)
  let missing := args.find? fun a => (wordValue a).toOption.isNone
  if missing.isSome then throw (missing.getD "")
  let lengths := summary.toList.filterMap fun v => v.bind id
  let total := lengths.foldl (fun i n => i + n) 0
  return (present.filterMap id).push (toString total)

-- Exercise optional lookups on boxed keys and short-circuiting parsers.
def inspectNames (args : List String) : List Nat := Id.run do
  let mut table : Std.HashMap Lean.Name String := {}
  let mut keys : Std.HashMap (Nat × String) Lean.Name := {}
  let mut entries : Std.HashMap String (List Nat) := {}
  for (s,i) in args.zipIdx do
    let n := Lean.Name.mkSimple s
    table := table.insert n s
    keys := keys.insert (i,s) n
    entries := entries.insert s (i :: entries.getD s [])
  let mut result := []
  for (s,i) in args.zipIdx do
    let key := keys[(i,s)]?
    let found := key.bind fun n => table[n]?
    let offset := found.bind fun t => entries[t]?
    if key == some (Lean.Name.mkSimple s) && offset.isSome then
      result := (offset.map List.length).getD 0 :: result
    if table.contains (Lean.Name.mkSimple s) then
      result := (found.map String.length).getD 0 :: result
  return result

def inspectText (args : List String) : String :=
  let texts := args.filter (fun s => s.all Lean.isIdRest)
  let head := texts.takeWhile (fun s => !s.isEmpty)
  let suffix := texts.drop head.length
  let a := head.toArray
  let b := suffix.toArray
  let filtered := a.filterMap (fun s => s.toNat?.map (· + 1))
  let sizes := a.map (fun s => s.toUTF8.size)
  let good := sizes.all (fun n => n > 0) && b.any String.isEmpty
  let found := (head.find? (fun s => s == "read")).map String.toUTF8
  let group := (a ++ b).toList.map fun s => (s.takeWhile Lean.isIdRest).toString
  let path := group.foldl (fun t s => t ++ "." ++ s) ""
  reprStr (good, path, found.map ByteArray.size, filtered.toList, head == suffix)

-- Both entry points use the lifted text workers in different call layouts.
def main (args : List String) : IO Unit := do
  runSmoke args
  if !args.isEmpty then IO.println (inspectText args)

def archiveMain (args : List String) : IO Unit := do
  runSmoke args
  IO.println (collectIndex args)
  IO.println (describeIndex args)
  IO.println (inspectNames args).sum
  IO.println (inspectText args)
  match Lean.Json.parse (String.intercalate " " args) with
  | .ok value => IO.println value.compress
  | .error e => IO.println e
  match indexWords (args.filter (fun s => s.toNat?.isSome)) with
  | .error e => IO.println e
  | .ok xs => IO.println xs.size
  match inspectLines args with
  | .error e => IO.println e
  | .ok xs => IO.println (String.intercalate "/" xs.toList)
  let mut buf := ByteArray.empty
  let mut tree : Std.TreeMap String Nat := {}
  for a in args do
    let bs := a.toUTF8
    buf := buf ++ bs.extract 0 bs.size
    tree := tree.insert a (tree.getD a 0 + bs.size)
    let path : System.FilePath := a
    IO.println (Lean.OLeanLevel.adjustFileName path .private)
    IO.println (Lean.OLeanLevel.adjustFileName path .server)
  IO.println (buf.data.foldl (fun n b => (n * 31 + b.toNat) % 1000003) 0)
  IO.println (tree.toList.map (·.2)).sum
  if let "read" :: path :: _ := args then
    let data ← IO.FS.readBinFile path
    let names := args.map Lean.Name.mkSimple
    let mut index : Std.HashMap Lean.Name Nat := {}
    for (name,i) in names.zipIdx do
      index := index.insert name (data[i]?.getD 0).toNat
    IO.println (index.toList.map (·.2)).sum
    IO.println (inspectImports none names)
LEAN
"$stock/bin/lean" -R "$obj" -o "$obj/Smoke.olean" "$obj/Smoke.lean"
smoke=("$root/providers/bin/sinterc" compile-olean --lib-list "$lib/sinter-oleans.txt" "$obj/Smoke.olean"
    --catalog "$lib/sinter-catalog.bin" --allow-partial --jobs "${LEAN_NUM_THREADS:-4}" --fuel 2048 --exe --verify)
"${smoke[@]}" --write-stdlib-cache "$lib/sinter-stdlib.cache" -o "$obj/smoke"
test "$("$obj/smoke")" = sinter
# Use a second entry point so the read-only pass must rebind calls
# to a different program layout. Keep the legacy bank for older clients.
"${smoke[@]}" --entry archiveMain --no-csimp --write-stdlib-cache "$lib/sinter-stdlib.x64.stencils" -o "$obj/reader"
"$obj/reader" read "$obj/Smoke.olean" 7 13 7 > "$obj/reader.out"
test "$(tail -n1 "$obj/reader.out")" = 5
"${smoke[@]}" --profile -o "$obj/smoke-replayed" 2> "$obj/replay.log" || {
    cat "$obj/replay.log" >&2
    exit 1
}
grep -Eq '^STDLIB manifest=[1-9][0-9]*/[0-9]+ lifted=[1-9].* specialized=[1-9].* relocated=[1-9]' "$obj/replay.log" || {
    cat "$obj/replay.log" >&2
    exit 1
}
cmp "$obj/smoke" "$obj/smoke-replayed"
"$obj/smoke" read 7 13 7 > "$obj/plain.out"
"$obj/smoke-replayed" read 7 13 7 > "$obj/replayed.out"
cmp "$obj/plain.out" "$obj/replayed.out"

printf '#define LEAN_GITHASH "%s"\n' "$revision" > "$root/obj/githash.h"
cxx=("${CXX:-clang++}" -std=c++20 -O3 -DNDEBUG -DLEAN_MULTI_THREAD -nostdinc++
     -isystem "$LIBCXX_HEADERS" -I"$stock/include" -I"$hooks/src" -I"$src/src"
     -I"$root/obj" -ffunction-sections -fdata-sections)
"${cxx[@]}" -c "$src/src/shell/lean.cpp" -o "$root/obj/main.o"
# The client forwards the job before loading any Lean libraries.
"${CXX:-clang++}" -std=c++20 -O2 -DLEAN_SINTER_CLIENT "$hooks/src/util/shell.cpp" -o "$root/bin/lean-sinter-client"
"${cxx[@]}" -DLEAN_SINTER_ZYGOTE -c "$hooks/src/util/shell.cpp" -o "$obj/shell.o"
# Compile the frontend against the matching import code. Keep the installed
# release oleans intact and link these two overrides only into the compiler.
(
    cd "$obj"
    "$stock/bin/lean" -R "$hooks/src" -o Environment.olean -c Environment.c "$hooks/src/Lean/Environment.lean"
    cat > Frontend.setup.json <<'EOF'
{"name":"Lean.Elab.Frontend","isModule":true,"dynlibs":[],"plugins":[],"options":{},
 "importArts":{"Lean.Environment":[["Environment.olean"],["Environment.ir.sig","Environment.ir"]]}}
EOF
    "$stock/bin/lean" --setup Frontend.setup.json -c Frontend.c "$hooks/src/Lean/Elab/Frontend.lean"
    for mod in Environment Frontend; do
        "$stock/bin/leanc" --sysroot=/ -O3 -DNDEBUG -DLEAN_EXPORTING -c "$mod.c" -o "$mod.o"
    done
)
"${cxx[@]}" -c "$hooks/src/kernel/type_checker.cpp" -o "$root/obj/checker.o"
"${cxx[@]}" -c "$hooks/src/kernel/environment.cpp" -o "$root/obj/environment.o"
"${cxx[@]}" -c "$hooks/src/kernel/instantiate.cpp" -o "$obj/instantiate.o"
"${cxx[@]}" -c "$hooks/src/kernel/abstract.cpp" -o "$obj/abstract.o"
"${cxx[@]}" -c "$hooks/src/library/instantiate_mvars.cpp" -o "$obj/instantiate_mvars.o"
"${cxx[@]}" -c "$hooks/src/library/dynlib.cpp" -o "$obj/dynlib.o"
# Keep Replay ahead of the release archive in both statically linked tools.
"$stock/bin/lean" -R "$hooks/src" -o "$obj/Replay.olean" -c "$obj/Replay.c" "$hooks/src/Lean/Replay.lean"
"$stock/bin/leanc" --sysroot=/ -O3 -DNDEBUG -DLEAN_EXPORTING -c "$obj/Replay.c" -o "$obj/Replay.o"
# ExprDefEq needs the new WHNF helpers at compile time. Override just this
# import for code generation, leaving the installed release oleans intact.
(
    cd "$obj"
    "$stock/bin/lean" -R "$hooks/src" -o WHNF.olean -c WHNF.c "$hooks/src/Lean/Meta/WHNF.lean"
    cat > ExprDefEq.setup.json <<'EOF'
{"name":"Lean.Meta.ExprDefEq","isModule":true,"dynlibs":[],"plugins":[],"options":{},
 "importArts":{"Lean.Meta.WHNF":[["WHNF.olean"],["WHNF.ir.sig","WHNF.ir"]]}}
EOF
    "$stock/bin/lean" --setup ExprDefEq.setup.json -c ExprDefEq.c "$hooks/src/Lean/Meta/ExprDefEq.lean"
    # These overrides use only stock imports, including the serialized trie and cache types.
    "$stock/bin/lean" -R "$hooks/src" -c DiscrTree.c "$hooks/src/Lean/Meta/DiscrTree/Main.lean"
    "$stock/bin/lean" -R "$hooks/src" -c SynthInstance.c "$hooks/src/Lean/Meta/SynthInstance.lean"
    "$stock/bin/lean" -R "$hooks/src" -c CompilerM.c "$hooks/src/Lean/Compiler/IR/CompilerM.lean"
    for mod in WHNF ExprDefEq DiscrTree SynthInstance CompilerM; do
        "$stock/bin/leanc" --sysroot=/ -O3 -DNDEBUG -DLEAN_EXPORTING -c "$mod.c" -o "$mod.o"
    done
)
# Match the Linux release's .olean flags, version check and mapping policy.
"${cxx[@]}" -DLEAN_USE_GMP -DLEAN_CHECK_OLEAN_VERSION -DLEAN_MMAP \
    -c "$hooks/src/library/module.cpp" -o "$root/obj/module.o"
"${cxx[@]}" -c "$hooks/src/library/ir_interpreter.cpp" -o "$root/obj/interpreter.o"
# Lean's release sysroot predates glibc's C23 symbol. The checker reads
# decimal configuration values, so base-2 prefix handling is immaterial.
objcopy --redefine-sym __isoc23_strtoull=strtoull "$root/obj/checker.o"
link_lean_tool() {
    "$stock/bin/leanc" --sysroot=/ "$@" "$obj/Replay.o" "$obj/checker.o" "$obj/environment.o" \
        "$obj/instantiate.o" "$obj/abstract.o" "$obj/instantiate_mvars.o" \
        "$obj/dynlib.o" "$obj/interpreter.o" "$obj/CompilerM.o" "$obj/module.o" \
        -Wl,--export-dynamic -Wl,--start-group -lLean "$lib/libLake.a" -lLeanExport -lStd -lInit -lleancpp -lleanrt -Wl,--end-group
}
# Resolve the elaborator overrides before searching libLean.a.
link_lean_tool -o "$root/bin/lean4-sinter" "$obj/main.o" "$obj/shell.o" "$obj/Frontend.o" "$obj/Environment.o" \
    -Wl,--wrap=initialize_libuv,--wrap=lean_compacted_region_read "$obj/WHNF.o" "$obj/ExprDefEq.o" \
    "$obj/DiscrTree.o" "$obj/SynthInstance.o"
# The release leanchecker loads the stock kernel from libleanshared.so.
# Compile its own main and provide the worker path before kernel initialization.
(
    cd "$obj"
    # LeanChecker is a non-module import, so supply all three olean parts.
    cat > LeanChecker.setup.json <<'EOF'
{"name":"LeanChecker","isModule":false,"dynlibs":[],"plugins":[],"options":{},
 "importArts":{"Lean.Replay":[["Replay.olean","Replay.olean.server","Replay.olean.private"],["Replay.ir.sig","Replay.ir"]]}}
EOF
    "$stock/bin/lean" --setup LeanChecker.setup.json -c LeanChecker.c "$hooks/src/LeanChecker.lean"
)
cat > "$root/obj/worker_path.cpp" <<'EOF'
#include <cstdlib>
__attribute__((constructor)) static void set_worker_path(void) {
    setenv("LEAN_SINTER_WORKER", DEFAULT_SINTER_WORKER, 0);
    // Full import replay includes many inexpensive Init reductions. Avoid
    // compiling these before reaching the target's larger computations.
    setenv("LEAN_SINTER_FUEL", "65536", 0);
}
EOF
"$stock/bin/leanc" --sysroot=/ -O3 -c "$root/obj/LeanChecker.c" -o "$root/obj/LeanChecker.o"
"${cxx[@]}" "-DDEFAULT_SINTER_WORKER=\"$root/providers/bin/sinterc\"" \
    -c "$root/obj/worker_path.cpp" -o "$root/obj/worker_path.o"
link_lean_tool -o "$root/bin/leanchecker" "$root/obj/LeanChecker.o" "$root/obj/worker_path.o"
cat > "$root/bin/lean" <<'EOF'
#!/bin/sh
set -eu
bin=${0%/*}
: "${LEAN_SINTER_WORKER:=$bin/../providers/bin/sinterc}"
export LEAN_SINTER_WORKER
exec "$bin/lean4-sinter" "$@"
EOF
chmod +x "$root/bin/lean"
test "$("$root/bin/lean" --githash)" = "$revision"
test "$("$root/bin/lean" --print-prefix)" = "$root"
"$root/bin/lean" --version
"$root/bin/lake" --version
"$root/bin/leanchecker" --verbose --fresh Init.Prelude
printf 'elan toolchain link sinter %q\nlake +sinter build\n' "$root"
