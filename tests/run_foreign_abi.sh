#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run on Linux x86-64 after building sinterc.
set -euo pipefail
out=$(mktemp -d "$PWD/.lake/foreign-XXXXXXXX")
trap 'rm -rf "$out"' EXIT
cli=$PWD/.lake/build/bin/sinterc
src=$out/ForeignAbi.olean
lean -o "$src" tests/ForeignAbi.lean
# Build the input library before restricting the compiler's PATH.
cc -std=c11 -fPIC -shared -x c -o "$out/libmyffi.so" - <<'C'
#include <stdbool.h>
#include <stdint.h>
static uint64_t calls;
uint64_t my_add(uint64_t x, uint64_t y) { ++calls; return x + y; }
uint64_t my_count(void) { return calls; }
bool my_flip(bool x) { return !x; }
static uint32_t word;
void save_word(uint32_t x) { word = x; }
uint32_t load_word(void) { return word; }
uint8_t narrow8(uint64_t x) { return x; }
uint16_t narrow16(uint64_t x) { return x; }
__attribute__((naked)) uint64_t stack_mod(void) {
    __asm__("mov %rsp, %rax\n\tand $15, %eax\n\tret");
}
float my_mix(uint8_t a, float x, uint16_t b, const uint8_t *p, uint64_t n,
             double y, const char *s, uint64_t size) {
    return a == 3 && x == 4 && b == 1000 && y == 6 && n == 5 && size == 5 &&
           p[4] == 0xbb && s[2] == 'c' && s[5] == 0 ? 25.0f : 99.0f;
}
double my_many(double a, double b, double c, double d, double e, double f,
               double g, double h) {
    return a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g + 8*h;
}
C
mkdir "$out/empty"
compile() {
  PATH="$out/empty" "$cli" compile-olean "$src" --exe --verify "$@"
}
if compile --entry main -o "$out/refused" 2>"$out/reason"; then exit 1; fi
grep -q unregisteredExtern "$out/reason"
if compile --entry unsupported --allow-ffi -o "$out/refused" 2>"$out/reason"; then exit 1; fi
grep -q unregisteredExtern "$out/reason"
compile --entry pureEntry --allow-ffi --link-lib m -o "$out/static"
test "$("$out/static" 41)" = 42
compile --entry pureIO --allow-ffi --link-lib m -o "$out/pureIO"
test "$("$out/pureIO")" = 42
for file in static pureIO; do
  readelf -hldW "$out/$file" > "$out/headers"
  grep -Eq 'Type: +EXEC' "$out/headers"
  if grep -Eq 'INTERP|DYNAMIC|NEEDED' "$out/headers"; then exit 1; fi
done
args=(--allow-ffi --link-lib m --link-lib "$out/libmyffi.so")
compile --entry numeric "${args[@]}" -o "$out/num"
test "$("$out/num" 40)" = 42
compile --entry widths "${args[@]}" -o "$out/widths"
test "$("$out/widths")" = "$(printf '%d\n255\n65535\n0\n8' 0xf1234567)"
compile --entry main "${args[@]}" -o "$out/main"
compile --entry main "${args[@]}" --profile-heap -o "$out/profile"
compile --entry refill "${args[@]}" --profile-heap -o "$out/refill"
readelf -lWdrS "$out/main" > "$out/headers"
grep -q 'Requesting program interpreter: /lib64/ld-linux-x86-64.so.2' "$out/headers"
grep -q 'GNU_RELRO' "$out/headers"
grep -q 'GNU_STACK.* RW ' "$out/headers"
if grep -Eq 'RWE|TEXTREL' "$out/headers"; then exit 1; fi
for lib in libc.so.6 libm.so.6 libmyffi.so; do grep -q "NEEDED.*$lib" "$out/headers"; done
test "$(grep -c 'R_X86_64_JUMP_SLOT' "$out/headers")" = 9
for sym in sin cos hypot getpid strlen my_add my_mix my_flip my_many; do
  grep -Eq "JUMP_SLOT +[0-9a-f]+ +$sym " "$out/headers"
done
python3 - "$out" <<'PY'
import os, struct, subprocess, sys
for name in ("main", "profile", "refill"):
    p = subprocess.Popen([os.path.join(sys.argv[1], name)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    out, err = p.communicate(timeout=20)
    print(name, p.pid, p.returncode, out, flush=True)
    assert p.returncode == 0
    expected = f"0\n1\n5\n{p.pid}\n8\n42\n1\n25\nabcλ\n1\n204\n".encode()
    assert out == (b"10000\n10000\n" if name == "refill" else expected)
    if name == "main":
        assert not err
    else:
        assert err[:8] == b"SINTFR1\0" and len(err) == 896
        live, cells, peak, _, total, allocated, freed, released = struct.unpack_from("<8Q", err, 832)
        print("peak live bytes", peak, "allocated bytes", total, "residual bytes", live)
        assert 0 < peak <= 2048 and live == cells == 0 and allocated == freed and released == total
        if name == "refill":
            assert allocated >= 10000 and total > 2048
PY

# Exercise the companion Lake change when its toolchain is installed.
if [[ ${SINTER_TEST_LAKE:-0} = 1 ]]; then
  export LEAN_SINTER_WORKER="$cli"
  cd "$out"
  cat >lakefile.lean <<'LEAN'
import Lake
open System Lake DSL
package demo
extern_lib libmyffi pkg := inputBinFile (pkg.dir / "libmyffi.so")
@[default_target] lean_exe demo where
  root := `Main
  moreLinkArgs := #["-lm"]
LEAN
  cat >Main.lean <<'LEAN'
@[extern "my_add"] opaque myAdd (a b : UInt64) : UInt64
@[extern "hypot"] opaque cHypot (x y : Float) : Float
def main : IO Unit := do
  IO.println (myAdd 19 23).toNat
  IO.println (cHypot 3 4).toUInt64.toNat
LEAN
  lake +sinter -v build >trace 2>&1 || { cat trace; exit 1; }
  if grep -q 'falling back to leanc' trace; then exit 1; fi
  test -z "$(find .lake/build -name '*.c.o*' -print)"
  readelf -dW .lake/build/bin/demo >links
  grep -q 'NEEDED.*libmyffi.so' links
  grep -q 'NEEDED.*libm.so.6' links
  test "$(.lake/build/bin/demo)" = "$(printf '42\n5')"
  lake +sinter --no-build build
fi
