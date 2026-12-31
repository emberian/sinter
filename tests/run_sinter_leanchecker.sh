#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run from a stock Lean 4.37.1 environment, passing the relinked toolchain root.
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
root=$(realpath "${1:?pass the lean4-sinter toolchain directory}")
stock=$(lean --print-prefix)
checker="$root/bin/leanchecker"
[[ -x $checker && ! -L $checker && ! $checker -ef $stock/bin/leanchecker ]]
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
unset LEAN_SINTER_WORKER LEAN_SINTER_TRACE
export LEAN_SYSROOT="$stock" LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
# Force a worker query even on this small prelude-only fixture.
export LEAN_SINTER_FUEL=512
nm -C "$checker" > symbols
grep -F 'lean::sinter::worker::query(' symbols
grep -F ' T lean_register_sinter_meta_v2' symbols
grep -E ' T lean_add_decl$' symbols
ldd "$checker" > libs
if grep -q 'libleanshared' libs; then cat libs; exit 1; fi

cat > Count.lean <<'EOF'
prelude
import Init.Prelude
noncomputable def countDown : Nat → Bool := Nat.rec true (fun _ prev => prev)
noncomputable def countFalse : Nat → Bool := Nat.rec false (fun _ prev => prev)
EOF
cat > Valid.lean <<'EOF'
prelude
import Count
theorem countOk : Eq (countDown 1100) true := Eq.refl true
theorem countNo : Eq (countFalse 1100) false := Eq.refl false
EOF
cat > Forge.lean <<'EOF'
import Lean
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Count}] {}
  let env := base.setMainModule `Forged
  let b := mkConst ``Bool
  let f := mkConst ``Bool.false
  let call := mkApp (mkConst `countDown) (mkRawNatLit 1100)
  let t := mkApp3 (mkConst ``Eq [Level.one]) b call f
  let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) b f
  let bad := Declaration.thmDecl { name := `badReflection, levelParams := [], type := t, value := pf }
  let .ok env' := env.addDeclCore 0 0 bad none (doCheck := false) | throw (IO.userError "fixture")
  writeModule env' "Forged.olean"
EOF
"$stock/bin/lean" -o Count.olean Count.lean
"$stock/bin/lean" -o Valid.olean Valid.lean
"$stock/bin/lean" --run Forge.lean
"$stock/bin/leanchecker" --fresh Valid
LEAN_SINTER_TRACE=1 "$checker" --fresh -v Valid > good 2>&1
grep -Fx 'replaying Valid with --fresh' good
grep -E '^sinter: native worker_us=[0-9]+ bool=1$' good
grep -E '^sinter: native worker_us=[0-9]+ bool=0$' good

reject() {
    local label=$1 status=0
    shift
    "$@" --fresh -v Forged > "$label.out" 2>&1 || status=$?
    test "$status" = 1
    grep -Fq "(kernel) declaration type mismatch, 'badReflection'" "$label.out"
    sed -e '/^sinter:/d' -e '/^CMX hits=/d' -e '/^PROFILE cmx\./d' "$label.out" > "$label.err"
    diff -u stock.err "$label.err"
}
reject stock "$stock/bin/leanchecker"
cat stock.err
reject bundled env LEAN_SINTER_TRACE=1 "$checker"
grep -E '^sinter: native worker_us=[0-9]+ bool=1$' bundled.out
reject disabled env LEAN_SINTER_WORKER=off LEAN_SINTER_TRACE=1 "$checker"
if grep -q '^sinter:' disabled.out; then exit 1; fi
cat > stub <<'EOF'
#!/usr/bin/env python3
import os, sys
assert sys.argv[1:] == ['decide-worker']
for size in sys.stdin.buffer:
    assert len(sys.stdin.buffer.read(int(size))) == int(size)
    print(os.environ['TEST_REPLY'], flush=True)
EOF
chmod +x stub
# A substitute executable cannot settle even a well-formed Boolean response.
reject wrong env LEAN_SINTER_WORKER="$PWD/stub" TEST_REPLY=R20 LEAN_SINTER_TRACE=1 "$checker"
grep -Fx 'sinter: refusing unbundled worker' wrong.out
reject missing env LEAN_SINTER_WORKER="$PWD/missing" "$checker"

# Exercise the trusted transport too. Use a private installation for the stub.
mkdir -p tool/bin tool/providers/bin
cp "$checker" tool/bin/leanchecker
cp stub tool/providers/bin/sinterc
for reply in 'R2?' 'R2!' 'R2=' 'R2x' 'R20extra' $'R20\nR21'; do
    reject malformed env LEAN_SINTER_WORKER="$PWD/tool/providers/bin/sinterc" TEST_REPLY="$reply" LEAN_SINTER_TRACE=1 "$PWD/tool/bin/leanchecker"
    grep -Fx 'sinter: fallback' malformed.out
done
echo 'PASS fresh replay, both Boolean values, forged declaration, substitution and malformed replies'
