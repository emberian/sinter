#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Build the kernel and shell against the pinned release's other archives.
# $1 contains the patched src tree. $2 is a separate output prefix.
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
source_root=$(realpath "${1:?patched Lean source root required}")
target=${2:-"$source_root/sinter"}
revision=6be762c4573d467cf3159beda61a8e74cc269a36
p=$(lean --print-prefix)
[[ $("$p/bin/lean" --githash) == "$revision" ]] || { echo "expected Lean v4.37.1" >&2; exit 1; }
[[ -f $source_root/src/kernel/sinter_bool.h ]]
mkdir -p "$target/bin"
target=$(realpath "$target")
[[ $target != "$(realpath "$p")" ]]
cd "$target"
for name in include lib; do
  if [[ ! -e $name ]]; then ln -s "$p/$name" "$name"; fi
  [[ $(realpath "$name") == "$(realpath "$p/$name")" ]]
done
if [[ -z ${LIBCXX_INCLUDE:-} ]]; then
  LIBCXX_INCLUDE="$source_root/headers/usr/lib/llvm-19/include/c++/v1"
fi
if [[ ! -f $LIBCXX_INCLUDE/string ]]; then
  # Extract locally. Do not change installed packages.
  apt-get download libc++-19-dev
  dpkg-deb -x libc++-19-dev_*.deb headers
  LIBCXX_INCLUDE="$PWD/headers/usr/lib/llvm-19/include/c++/v1"
fi
printf '#define LEAN_GITHASH "%s"\n' "$revision" >githash.h
cxx=(clang++ -std=c++20 -O3 -DNDEBUG -DLEAN_MULTI_THREAD -nostdinc++ -isystem "$LIBCXX_INCLUDE"
     -I"$p/include" -I"$source_root/src" -I. -ffunction-sections -fdata-sections)
"${cxx[@]}" -c "$source_root/src/util/shell.cpp" -o shell.o
"${cxx[@]}" -c "$source_root/src/shell/lean.cpp" -o main.o
"${cxx[@]}" -c "$source_root/src/kernel/type_checker.cpp" -o tc.o
# Debian's headers refer to the C23 symbol. The release sysroot provides
# strtoull, which agrees for the base-10 configuration values used here.
objcopy --redefine-sym __isoc23_strtoull=strtoull tc.o
"$p/bin/leanc" --sysroot=/ -o bin/lean main.o shell.o tc.o -Wl,--export-dynamic \
  -Wl,--start-group -lLean -lLake -lLeanExport -lStd -lInit -lleancpp -lleanrt -Wl,--end-group
bin/lean --version
