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
cat > Choice.lean <<'EOF'
import Base
def choose (x : Nat) : Nat :=
  if Nat.beq x 0 then Base.fixed else Base.scale x
EOF
for m in Base Middle Driver Choice; do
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
"$compiler" compile-mod Middle.olean --target arm64 --deps Arm.sinter.rmeta -o ArmMiddle.sinter.o
"$compiler" compile-mod Middle.olean --thinlto --deps Base.sinter.rmeta -o Thin.sinter.o
"$compiler" compile-mod Choice.olean --deps Base.sinter.rmeta -o Choice.sinter.o
"$compiler" compile-mod Choice.olean --target arm64 --deps Arm.sinter.rmeta -o ArmChoice.sinter.o
mv saved.o Base.sinter.o
mv Middle.sinter.rmeta saved.rmeta
"$compiler" compile-mod Driver.olean --deps Middle.sinter.o -o Driver.sinter.o
# The compiler must stop at the header even if the text section is missing.
cp saved.rmeta header.sinter.o
"$compiler" compile-mod Driver.olean --deps header.sinter.o -o fromPrefix.sinter.o
cmp Driver.sinter.o fromPrefix.sinter.o
mv saved.rmeta Middle.sinter.rmeta
mv saved.olean Base.olean
link() {
  "$compiler" link-mods "$1.sinter.o" "$2.sinter.o" Driver.sinter.o --entry Driver.run -o "$3"
}
link Base Middle app
link Base Thin thin
link Edit Middle edited
"$compiler" link-mods Choice.sinter.o Base.sinter.o --entry choose -o branch
test "$(./branch 0)" = 9
test "$(./branch 17)" = 58
readelf -h app | grep -q 'EXEC'
if readelf -l app | grep -E 'INTERP|DYNAMIC'; then exit 1; fi
"$compiler" link-mods Driver.sinter.o Middle.sinter.o Base.sinter.o --entry Driver.run -o reversed
cmp app reversed
for m in Base Edit; do
  "$compiler" compile-olean "$m.olean" Middle.olean Driver.olean --entry Driver.run --exe -o "whole$m"
done
cat > Main.lean <<'EOF'
namespace Main
def main : IO UInt32 := pure 42
end Main
EOF
"$toolchain/bin/lean" -o Main.olean Main.lean
"$compiler" compile-mod Main.olean -o Main.sinter.o
python3 - <<'PY'
import hashlib, pathlib, subprocess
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

# Also exercise process replay. Reseal each corrupted object so its body
# checksum passes, and require independent rejection of text and evidence.
def corrupt(name):
    raw = bytearray(pathlib.Path(name+".sinter.o").read_bytes())
    header = pathlib.Path(name+".sinter.rmeta").read_bytes()
    tag = hashlib.sha256(header).digest()
    assert raw[len(header):len(header)+32] == tag
    pos = len(header)+32
    def nat():
        nonlocal pos
        low, shift = 0, 0
        while raw[pos] == 255:
            low |= raw[pos+1] << shift
            pos += 2
            shift += 8
        pos += 1
        return low | raw[pos-1] << shift
    length = nat()
    digest = pos
    pos += 32
    assert pos+length == len(raw)
    def checksum(data):
        return hashlib.sha256(tag+data[digest+32:]).digest()
    assert raw[digest:digest+32] == checksum(raw)
    assert nat() == 0  # no symbolic imports
    evidence = raw.copy()
    for _ in range(nat()):
        n = nat()
        assert n > 0
        start = pos
        pos += n
        fields = set()
        for _ in range(nat()):
            off, kind, target = nat(), nat(), nat()
            fields.update(range(off-1,off+4))  # keep opcode and rel32 valid
        raw[start+next(i for i in range(n) if i not in fields)] ^= 1
        n = nat()
        end = pos+n
        size = nat()
        pos += size+2  # name, arity, return type
        # Claim an empty instruction slab while retaining all its bytes.
        assert pos < end and raw[pos] != 0
        evidence[pos] = 0
        pos = end
    assert pos == len(raw)
    for suffix, obj in [("Mismatch",raw),("Slab",evidence)]:
        obj[digest:digest+32] = checksum(obj)
        pathlib.Path(name+suffix+".sinter.o").write_bytes(obj)
corrupt("Base")
corrupt("Main")
PY
refuse() {
  if "$@" >out.log 2>&1; then echo "unexpected success: $*" >&2; exit 1; fi
  test ! -e invalid
}
# A signature and code for the logical body cannot implement the runtime
# override. Lake otherwise accepts this object and never gets to the
# operational whole-program route.
cat > Override.lean <<'EOF'
def real (x : Nat) := x + 42
@[implemented_by real] def logical (x : Nat) := x + 1
def client (x : Nat) := logical x
def independent (x : Nat) := x + 99
EOF
"$toolchain/bin/lean" -o Override.olean Override.lean
: > empty-imports
refuse_override() {
  refuse "$compiler" compile-mod Override.olean "$@" -o refused.sinter.o
  grep -q 'implemented_by logical' out.log
  test ! -e refused.sinter.o
  test ! -e refused.sinter.rmeta
}
refuse_override
refuse_override --thinlto
for entry in logical client; do
  refuse_override --bundle empty-imports --entry "$entry"
  "$compiler" compile-mod Override.olean --bundle empty-imports --entry "$entry" \
    --allow-partial -o "override-$entry.sinter.o"
  "$compiler" link-mods "override-$entry.sinter.o" --entry "$entry" -o "override-$entry"
  test "$("./override-$entry" 1)" = 43
done
# A closed bundle takes the chosen cone only, even in the same file.
"$compiler" compile-mod Override.olean --bundle empty-imports --entry independent -o independent.sinter.o
"$compiler" link-mods independent.sinter.o --entry independent -o independent
test "$(./independent 1)" = 100
# An ordinary recursive companion is not an explicit override.
cat > Recursive.lean <<'EOF'
def loop : Nat → Nat → Nat
  | 0, s => s
  | n+1, s => loop n (s+1)
def run (n : Nat) := loop n 4
EOF
"$toolchain/bin/lean" -o Recursive.olean Recursive.lean
echo "$toolchain/lib/lean/Init/Prelude.olean" > prelude-imports
"$compiler" compile-mod Recursive.olean --bundle prelude-imports --entry run -o recursive.sinter.o
"$compiler" link-mods recursive.sinter.o --entry run -o recursive
test "$(./recursive 17)" = 21
for bad in short suffix badheader badcode BaseMismatch BaseSlab Other Arm; do
  refuse link "$bad" Middle invalid
  grep -q "link failed" out.log
done
refuse link Edit Thin invalid
refuse "$compiler" link-mods Middle.sinter.o Driver.sinter.o --entry Driver.run -o invalid
refuse "$compiler" link-mods Base.sinter.o Base.sinter.o --entry Base.scale -o invalid
refuse "$compiler" link-mods Base.sinter.o --entry Missing -o invalid
# Bundle upstream definitions into one checked library, then compile a
# consumer from its interface alone. Replacing the library must change
# the result even when the consumer stays byte-identical.
for m in Base Edit; do
  echo "$m.olean" > imports
  "$compiler" compile-mod Middle.olean --bundle imports --entry Middle.shift -o "$m-lib.sinter.o"
done
"$compiler" compile-mod Driver.olean --deps Base-lib.sinter.rmeta -o client.sinter.o
for m in Base Edit; do
  "$compiler" link-mods "$m-lib.sinter.o" client.sinter.o --entry Driver.run -o bundled
  test "$(./bundled 17)" = "$(./whole"$m" 17)"
done
bundle=("$compiler" compile-mod Middle.olean --bundle imports -o invalid.sinter.o)
refuse "${bundle[@]}"
refuse "${bundle[@]}" --entry Base.scale
refuse "${bundle[@]}" --entry Middle.shift --deps Base.sinter.o
refuse "${bundle[@]}" --entry Middle.shift --thinlto
cp imports invalid.sinter.rmeta
refuse "$compiler" compile-mod Middle.olean --entry Middle.shift --bundle invalid.sinter.rmeta -o invalid.sinter.o
cmp imports invalid.sinter.rmeta
test ! -e invalid.sinter.o
"$compiler" link-mods Main.sinter.o --entry Main.main -o ioapp
status=0
./ioapp || status=$?
test "$status" = 42
for bad in MainMismatch MainSlab; do
  refuse "$compiler" link-mods "$bad.sinter.o" --entry Main.main -o invalid
  grep -q "link failed" out.log
done
sed 's/pure 42/pure 43/' Main.lean > Updated.lean
"$toolchain/bin/lean" -o Updated.olean Updated.lean
"$compiler" compile-mod Updated.olean -o Updated.sinter.o
"$compiler" link-mods Updated.sinter.o --entry Main.main -o updated
# Both sides of an import can change size independently. Keep the same
# export signature and helper set while moving the entry procedure.
sed 's/Nat.add (Nat.mul x 3) 7/Nat.add (Nat.add (Nat.mul x 3) 7) 3/' Base.lean > Grew.lean
"$toolchain/bin/lean" -o Grew.olean Grew.lean
"$compiler" compile-mod Grew.olean -o Grew.sinter.o
cat > Tiny.lean <<'EOF'
import Base
def main : IO UInt32 := pure (UInt32.ofNat (Base.scale 5))
EOF
sed 's/(Base.scale 5)/(Nat.add (Base.scale 5) 17)/' Tiny.lean > Long.lean
cat > Via.lean <<'EOF'
import Base
def forwardCall (x : Nat) := Base.scale x
def main : IO UInt32 := pure (UInt32.ofNat (forwardCall 5))
EOF
for caller in Tiny Long Via; do
  "$toolchain/bin/lean" -o "$caller.olean" "$caller.lean"
  "$compiler" compile-mod "$caller.olean" --deps Base.sinter.o -o "$caller.sinter.o"
  for provider in Base Grew; do
    "$compiler" link-mods "$provider.sinter.o" "$caller.sinter.o" --entry main -o "$provider$caller"
  done
done
# Replace bytes under the same name and timestamp. In MainMismatch even
# the decoded certificate and every relocation input are unchanged.
python3 - "$compiler" <<'PY'
import json, os, subprocess, sys
from pathlib import Path
worker = subprocess.Popen([sys.argv[1],"batch","--stdin"],stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE,text=True)
def check(objects,entry,expected=None):
    path = Path("resident"+str(check.index))
    check.index += 1
    args = ["link-mods",*(x+".sinter.o" for x in objects),"--entry",entry,"-o",str(path)]
    worker.stdin.write(json.dumps(args)+"\n")
    worker.stdin.flush()
    reply = worker.stdout.readline()
    if expected is None:
        assert reply.startswith("ERR 1") and not path.exists(), (args,reply)
    else:
        assert reply.startswith("OK ") and path.read_bytes()==Path(expected).read_bytes(), (args,reply)
    return path
check.index = 0
def replace(name):
    path = Path("Current.sinter.o")
    path.write_bytes(Path(name+".sinter.o").read_bytes())
    os.utime(path, (1,1))
for name,expected,code in [("Main","ioapp",42),("MainMismatch",None,None),
                           ("MainSlab",None,None),("Updated","updated",43),("Main","ioapp",42)]:
    replace(name)
    out = check(["Current"],"Main.main",expected)
    if expected:
        assert subprocess.run(["./"+str(out)]).returncode == code
replace("Base")
check(["Current","Middle","Driver"],"Driver.run","app")
check(["Driver","Middle","Current"],"Driver.run","app")
check(["Driver","Thin","Current"],"Driver.run","thin")
replace("Edit")
check(["Driver","Thin","Current"],"Driver.run")
check(["Driver","Middle","Current"],"Driver.run","edited")
replace("BaseMismatch")
check(["Current","Middle","Driver"],"Driver.run")
replace("Base")
check(["Current","Middle","Driver"],"Driver.run","app")
# Skip the launch page. Growing just the caller leaves every provider
# byte in place. A provider change is visible before either entry body.
def first_change(a,b):
    x,y = Path(a).read_bytes(),Path(b).read_bytes()
    assert len(x) != len(y)
    return next(i for i in range(4096,min(len(x),len(y))) if x[i]!=y[i])
provider = first_change("BaseTiny","GrewTiny")
assert provider == first_change("BaseLong","GrewLong")
assert provider < first_change("BaseTiny","BaseLong")
for p,c,code in [("Base","Tiny",22),("Base","Long",39),("Grew","Long",42),
                 ("Grew","Tiny",25),("Grew","Via",25),("Base","Via",22),
                 ("Base","Tiny",22)]:
    replace(p)
    out = check([c,"Current"],"main",p+c)
    assert subprocess.run(["./"+str(out)]).returncode == code
worker.stdin.close()
assert worker.wait()==1  # the batch reports all refusals on exit
PY
echo "module objects: parity and negative checks passed"
if [[ ${BENCH:-0} == 1 ]]; then
  python3 - "$compiler" "$toolchain/bin/lean" <<'PY'
import json, pathlib, statistics, subprocess, sys, time
compiler, lean = sys.argv[1:]

def bench(providers, consumers, entry, expected):
    print(f"{len(consumers)+1} modules, entry {entry}")
    oleans = [m+".olean" for m in consumers]
    objects = [m+".sinter.o" for m in consumers]
    def run(*args):
        t = time.perf_counter_ns()
        if worker:
            worker.stdin.write(json.dumps(args)+"\n")
            worker.stdin.flush()
            reply = worker.stdout.readline()
            assert reply.startswith("OK "),(reply,args)
        else:
            subprocess.run([compiler,*args],stdout=subprocess.DEVNULL,check=True)
        return (time.perf_counter_ns()-t)/1e6
    for mode in ["cold","resident"]:
        worker = None
        if mode == "resident":
            worker = subprocess.Popen([compiler,"batch","--stdin"],stdin=subprocess.PIPE,
                                      stdout=subprocess.PIPE,text=True)
        rows = []
        for i in range(24):
            src = providers[i%2]+".olean"
            whole = ["compile-olean",src,*oleans,"--entry",entry,"--exe","-o","all"]
            if i%4 in (0,3):
                w = run(*whole)
            c = run("compile-mod",src,"-o","changed.sinter.o")
            l = run("link-mods","changed.sinter.o",*objects,"--entry",entry,"-o","linked")
            if i%4 in (1,2):
                w = run(*whole)
            if i >= 4:
                rows.append((c,l,c+l,w))
            for x in [0,123,2**65+1]:
                result = subprocess.check_output(["./linked",str(x)])
                assert result == subprocess.check_output(["./all",str(x)])
                assert int(result) == expected(x,i%2)
        for k,xs in zip(["compile","link","rebuild","whole"],zip(*rows)):
            print(f"{mode} {k} ms n={len(xs)} min={min(xs):.3f} median={statistics.median(xs):.3f} p95={sorted(xs)[18]:.3f}")
        if worker:
            worker.stdin.close()
            assert worker.wait() == 0

bench(["Base","Edit"],["Middle","Driver"],"Driver.run",lambda x,i: (3+2*i)*x+16+2*i)

def build(name, src, dep=None):
    pathlib.Path(name+".lean").write_text(src)
    subprocess.run([lean,"-o",name+".olean",name+".lean"],check=True)
    args = ["--deps",dep+".sinter.rmeta"] if dep else []
    subprocess.run([compiler,"compile-mod",name+".olean",*args,"-o",name+".sinter.o"],check=True)

build("Seed","def seed (x : Nat) := Nat.add x 2\n")
build("SeedEdit","def seed (x : Nat) := Nat.add x 4\n")
modules, prev, offset = ["Seed"], "seed", 0
for m in range(1,8):
    src = "import "+modules[-1]+"\n"
    for k in range(10):
        name = f"layer{m}_{k}"
        src += f"def {name} (x : Nat) := Nat.add ({prev} x) {m+k}\n"
        prev = name
        offset += m+k
    build(f"Group{m}",src,modules[-1])
    modules.append(f"Group{m}")
bench(["Seed","SeedEdit"],modules[1:],prev,lambda x,i: x+offset+2+2*i)
PY
fi
