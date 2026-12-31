#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run on Linux from the project root after building sinterc.
set -euo pipefail
compiler=$(realpath "${1:-.lake/build/bin/sinterc}")
toolchain=$(lean --print-prefix)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH="$tmp"
cat > Base.lean <<'EOF'
namespace Base
def scale (x : Nat) := Nat.add (Nat.mul x 3) 7
def fixed : Nat := 9
def unused (x : Nat) := Nat.mul x 31
end Base
EOF
cat > Middle.lean <<'EOF'
import Base
namespace Middle
def shift (x : Nat) := Nat.add (Base.scale x) Base.fixed
end Middle
EOF
cat > Driver.lean <<'EOF'
import Middle
namespace Driver
def run (x : Nat) := Middle.shift x
end Driver
EOF
for m in Base Middle Driver; do
  "$toolchain/bin/lean" -o "$m.olean" "$m.lean"
done
sed -e 's/x 3/x 5/' -e 's/:= 9/:= 11/' Base.lean > Edit.lean
sed 's/scale (x : Nat)/scale (x _y : Nat)/' Base.lean > Other.lean
for m in Edit Other; do
  "$toolchain/bin/lean" -o "$m.olean" "$m.lean"
done
"$compiler" compile-mod Base.olean -o Base.sinter.o
"$compiler" compile-mod Base.olean --target arm64 -o Arm.sinter.o
"$compiler" compile-mod Other.olean -o Other.sinter.o
"$compiler" compile-mod Edit.olean -o Edit.sinter.o
mv Base.olean saved.olean
mv Base.sinter.o saved.o
"$compiler" compile-mod Middle.olean --deps Base.sinter.rmeta -o Middle.sinter.o
"$compiler" compile-mod Middle.olean --thinlto --deps Base.sinter.rmeta -o Thin.sinter.o
mv saved.o Base.sinter.o
mv Middle.sinter.rmeta saved.rmeta
"$compiler" compile-mod Driver.olean --deps Middle.sinter.o -o Driver.sinter.o
mv saved.rmeta Middle.sinter.rmeta
mv saved.olean Base.olean
link() {
  "$compiler" link-mods "$1.sinter.o" "$2.sinter.o" Driver.sinter.o --entry Driver.run -o "$3"
}
link Base Middle app
link Base Thin thin
link Edit Middle edited
readelf -h app | grep -q 'EXEC'
if readelf -l app | grep -E 'INTERP|DYNAMIC'; then exit 1; fi
"$compiler" link-mods Driver.sinter.o Middle.sinter.o Base.sinter.o --entry Driver.run -o reversed
cmp app reversed
for m in Base Edit; do
  "$compiler" compile-olean "$m.olean" Middle.olean Driver.olean --entry Driver.run --exe -o "whole$m"
done
python3 - <<'PY'
import pathlib, subprocess
def result(p,x):
    return subprocess.check_output(["./"+p,str(x)]).strip()
for x in [0,1,2,9,127,65535,10**9,2**62,2**65+1]:
    a,b = result("wholeBase",x),result("wholeEdit",x)
    assert a == str(3*x+16).encode() and b == str(5*x+18).encode(),(x,a,b)
    assert result("app",x) == a == result("thin",x)
    assert result("edited",x) == b
data = pathlib.Path("Base.sinter.o").read_bytes()
header = pathlib.Path("Base.sinter.rmeta").read_bytes()
assert data.startswith(header) and header.startswith(b"SINTMOD1")
for k,b in dict(short=data[:-1],suffix=data+b"x",badheader=data[:8]+bytes([data[8]^1])+data[9:],
                badcode=data[:-1]+bytes([data[-1]^1])).items():
    pathlib.Path(k+".sinter.o").write_bytes(b)
PY
refuse() {
  if "$@" >out.log 2>&1; then echo "unexpected success: $*" >&2; exit 1; fi
  test ! -e invalid
}
for bad in short suffix badheader badcode Other Arm; do refuse link "$bad" Middle invalid; done
refuse link Edit Thin invalid
refuse "$compiler" link-mods Middle.sinter.o Driver.sinter.o --entry Driver.run -o invalid
refuse "$compiler" link-mods Base.sinter.o Base.sinter.o --entry Base.scale -o invalid
refuse "$compiler" link-mods Base.sinter.o --entry Missing -o invalid
echo "module objects: parity and negative checks passed"
if [[ ${BENCH:-0} == 1 ]]; then
  python3 - "$compiler" <<'PY'
import time,statistics,subprocess,sys,json
worker = None
def run(*args):
    t = time.perf_counter_ns()
    if worker:
        worker.stdin.write(json.dumps(args)+"\n")
        worker.stdin.flush()
        reply=worker.stdout.readline()
        assert reply.startswith("OK "),(reply,args)
    else:
        subprocess.run([sys.argv[1],*args],stdout=subprocess.DEVNULL,check=True)
    return (time.perf_counter_ns()-t)/1e6
def whole(m):
    return run("compile-olean",m+".olean","Middle.olean","Driver.olean","--entry","Driver.run","--exe","-o","all")
for mode in ["cold","resident"]:
  if mode=="resident":
    worker=subprocess.Popen([sys.argv[1],"batch","--stdin"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
  samples = {k:[] for k in ["compile","link","rebuild","whole"]}
  for i in range(24):
    m = "Edit" if i%2 else "Base"
    if i%4 in (0,3): w = whole(m)
    c = run("compile-mod",m+".olean","-o","changed.sinter.o")
    l = run("link-mods","changed.sinter.o","Middle.sinter.o","Driver.sinter.o","--entry","Driver.run","-o","linked")
    if i%4 in (1,2): w = whole(m)
    if i>=4:
        for k,v in zip(samples,[c,l,c+l,w]): samples[k].append(v)
    for x in [0,123,2**63]:
        assert subprocess.check_output(["./linked",str(x)]) == subprocess.check_output(["./all",str(x)])
  for k,xs in samples.items():
    print(f"{mode} {k} ms n={len(xs)} min={min(xs):.3f} median={statistics.median(xs):.3f} p95={sorted(xs)[18]:.3f}")
  if worker:
    worker.stdin.close()
    assert worker.wait()==0
PY
fi
