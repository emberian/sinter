#!/usr/bin/env bash
# Run in a scratch checkout of Lean v4.37.1 with the release toolchain on PATH.
set -euo pipefail
p=$(lean --print-prefix)
test "$(lean --githash)" = 6be762c4573d467cf3159beda61a8e74cc269a36
: "${LIBCXX_HEADERS:?set LIBCXX_HEADERS to the libc++ include/c++/v1 directory}"
mkdir -p bin
for dir in include lib; do test -e "$dir" || ln -s "$p/$dir" "$dir"; done
printf '#define LEAN_GITHASH "%s"\n' "$(lean --githash)" > githash.h
flags=(-std=c++20 -O3 -DNDEBUG -DLEAN_MULTI_THREAD -nostdinc++
       -isystem "$LIBCXX_HEADERS" -I"$p/include" -Isrc -I. -ffunction-sections -fdata-sections)
clang++ "${flags[@]}" -c src/util/shell.cpp -o shell.o
clang++ "${flags[@]}" -c src/shell/lean.cpp -o main.o
clang++ "${flags[@]}" -c src/library/ir_interpreter.cpp -o interp.o
"$p/bin/leanc" --sysroot=/ -o "bin/${1:-lean}" main.o shell.o interp.o \
  -Wl,--export-dynamic -Wl,--start-group -lLean -lLake -lLeanExport -lStd -lInit -lleancpp -lleanrt -Wl,--end-group
"bin/${1:-lean}" --version
