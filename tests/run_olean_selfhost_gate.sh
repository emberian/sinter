#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux builds both formats. On Apple Silicon, pass the copied artifact directory
# to exercise those same libraries without invoking Lean or Lake.
set -euo pipefail

out="${1:-build/olean-selfhost}"
stem=libreal_lean_prog
plugin=libl_real__scalar__bench

case "$(uname -sm)" in
  "Linux x86_64")
    mkdir -p "$out"
    lake build sinterc
    prefix="$(lake env lean --print-prefix)"
    prelude="$prefix/lib/lean/Init/Prelude.olean"
    program="$out/real_lean_prog.olean"
    cli=.lake/build/bin/sinterc
    "$prefix/bin/lean" -DwarningAsError=true -o "$program" tests/real_lean_prog.lean
    "$cli" inspect-olean "$program"
    "$cli" inspect-olean "$prelude"
    head -c 104 "$program" > "$out/truncated.olean"
    if "$cli" inspect-olean "$out/truncated.olean" > "$out/truncated.log" 2>&1; then
      echo "accepted truncated payload" >&2
      exit 1
    fi
    grep -q 'truncatedPayload' "$out/truncated.log"

    "$cli" compile-olean "$prelude" "$program" \
      --entry real_scalar_bench --entry real_tree_bench --entry real_branch_bench \
      --target all --name real_lean_prog --out-dir "$out"
    "$cli" compile-olean "$prelude" "$program" \
      --entry real_scalar_bench --plugin --target all --out-dir "$out"

    for lib in "$stem" "$plugin"; do
      dyn="$(readelf -dW "$out/$lib.so")"
      if [[ "$dyn" != *"(SYMTAB)"* || "$dyn" == *"(NEEDED)"* ]]; then
        echo "bad dynamic section in $lib.so" >&2
        exit 1
      fi
      echo "[PASS] $lib.so has no DT_NEEDED"
    done
    "$prefix/bin/lean" -DwarningAsError=true --load-dynlib="$out/$plugin.so" tests/real_lean_plugin.lean
    suffix=so
    libs=(-ldl)
    ;;
  "Darwin arm64")
    for lib in "$stem" "$plugin"; do
      file="$out/$lib.dylib"
      codesign -s - -f "$file"
      codesign --verify --strict "$file"
      deps="$(otool -L "$file")"
      # otool lists the filename and LC_ID_DYLIB even for a standalone image.
      [[ "$(printf '%s\n' "$deps" | wc -l)" -eq 2 && "$deps" == *"@rpath/$lib.dylib "* ]] || {
        echo "unexpected dependencies in $deps" >&2
        exit 1
      }
      echo "[PASS] $lib.dylib has no external LC_LOAD_DYLIB"
    done
    suffix=dylib
    libs=(-arch arm64)
    ;;
  *) echo "requires Linux x86-64 or macOS arm64" >&2; exit 2 ;;
esac

cc -O2 -Wall -Wextra -Werror tests/real_lean_prog_host.c \
  -o "$out/real_lean_prog_host" "${libs[@]}"
"$out/real_lean_prog_host" "$out/$stem.$suffix" "$out/$plugin.$suffix"
