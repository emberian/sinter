# SPDX-License-Identifier: AGPL-3.0-only
"""Compare independent Linux builds of unmodified community Lean modules.

Use --list to print JSON lines with upstream URLs, tested revisions and
the exact files needed. Place checkouts in DIR or DIR/community-zoo.
Pass --sources DIR to benchmark them on Linux. Use --pack DIR to print a
shell script that extracts just the selected inputs and Git revisions under
--sources. Pipe it to a shell on the benchmark host. The script can exceed
the size limit for a single argument.

Run with --output DIR --builds 3 --runs 7 --profile-heap to keep paired
samples, doctor, inspect, cone-xray and separate allocator profiles. Each
case measures one imported operation plus its driver, including startup.
"""

import argparse
import base64
from collections import Counter
import functools
import hashlib
import io
import json
import os
from pathlib import Path
import re
import select
import shlex
import statistics
import subprocess as sp
import sys
import tarfile
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
# Each body consumes a changing input. Only the outer checksum loop is shared.
# Select some alternatives with higher bits to avoid locking the checksum
# recurrence into a single branch when successive low bits are identical.
CASES = {
    "lasm": ("verification/cli/Lasm/Cli/Model/HandleTable.lean", 30000, """
  let t : Lasm.Cli.HandleTable := ⟨[(1,"a"), (2,"b"), (3,"c")], 1, 32, 4⟩
  let u := (t.set (x % 8) "x").delete (x % 3)
  u.entries.length + (if u.has 2 then 7 else 0)"""),
    "beamc": ("proofs/BeamcProofs/RouteB/CutRank.lean", 30000, """
  BeamcProofs.RouteB.CutRank.rkFrom (fun i => (i + x) % 17 == 0) 15 (x % 5) 0"""),
    "talos": ("codelib/CodeLib/RustStd/HashMap/Basic.lean", 12000, """
  let m := Wasm.RustStd.HashMap.ofEntries [(1,x), (2,x+1), (3,x+2), (x % 5,17)]
  (Wasm.RustStd.HashMap.get m (x % 4)).getD 13"""),
    "theseus": ("Theseus/Framework/Tree.lean", 20000, """
  let leaf := Theseus.Framework.Tree.Shape.fork .empty .empty
  let tree := leaf.fork (leaf.fork (if x % 2 == 0 then leaf else .empty))
  (tree.addresses (x % 10)).foldl (· + ·) 0"""),
    "vrai": ("formal/Pipeline/Pipeline/Scc.lean", 1500, """
  (Pipeline.Scc.components 8 (fun i => [(i + x) % 8]) (fun _ => true) 8).2"""),
    "invargent": ("lean/JCA/Unary/Arithmetic.lean", 10000, """
  JCA.Unary.Binary.number 8 (JCA.Unary.Binary.digits x)"""),
    "mojo-grimoire": ("lean/MojoGrimoire/Parse/Decimal.lean", 30000, """
  (MojoGrimoire.Parse.decimalDigits (x % 100) 0 ['3','_','5','4','.']).1"""),
    "ship-your-interpreter": ("Vsa/Sim/TextImage.lean", 50000, """
  if Vsa.Sim.inRangesB [(3,12),(17,31),(45,63),(90,111)] (x % 128) then 11 else 3"""),
    "bald": ("verification/IndexedList.lean", 20000, """
  (([x,1,2,3,4,5] : List Nat).indexedFrom (x % 11)).foldl (fun n p => n + p.1 * p.2) 0"""),
    "anneal": ("tests/contracts_test/AssumeStubVectors.lean", 30000, """
  let sorted := ContractsTest.AssumeStub.sortUnique [[3,4],[x % 5,4],[1,7],[2],[x % 3]]
  (ContractsTest.AssumeStub.joinComma sorted).length"""),
    "lean-web": ("lean/Ecma/Notation/Utf16.lean", 50000, """
  Ecma.Utf16.packBits (Ecma.Utf16.unitsOfCodePoint (x % 1114112))"""),
    "LeanCIL": ("CIL/Extraction/SearchTree.lean", 15000, """
  let t := CIL.Extraction.SearchTree.ofSorted [(1,x),(2,x+2),(4,x+4),(7,x+7),(9,x+9)]
  (t.find? (x % 10)).getD 19"""),
    "lean-bench": ("benchmarks/interpreter/Interpreter.lean", 2800, """
  (BinaryTrees.check (BinaryTrees.make (3 + x % 4).toUInt32)).toNat"""),
    "EthLib": ("EthLib/Base/Base64.lean", 8000, """
  let bytes := [x.toUInt8, 0, 255, (x / 256).toUInt8, 13]
  (EthLib.Base.Base64.encodeList bytes).foldl (fun n c => n * 3 + c.toNat) 0"""),
    "eth-xmss-vrf": ("formal/EthXmss/Proofs/Elf/Binary/CliArgs.lean", 5000, """
  let s := if x / 17 % 3 == 0 then "0xABCde" else if x / 17 % 2 == 0 then "0xDEAD" else "1249"
  (EthXmss.Proofs.Elf.Binary.CliArgs.parseHexOrDec s).getD 0"""),
    "SPHINCS-": ("legacy/verity/SphincsMinusVerifierSpec/Spec.lean", 8000, """
  let bytes := SphincsMinusVerifierSpec.bytesOfNatBE (2 + x % 4) (x * 73)
  SphincsMinusVerifierSpec.bytesToNatBE bytes"""),
    "shrincsplus-ring-golf": ("src/RetainBatch2752.lean", 2000, """
  let entries := RetainBatch2752.collect id [(x % 5, 2), (3, 5), (1, 7), (2, 1), (3, 4)]
  RetainBatch2752.value (fun i => i * i) entries + entries.length"""),
    "seLe4n": ("SeLe4n/PackedString.lean", 12000, """
  SeLe4n.packCodes [97, x % 128, 32] % 999983"""),
    "lean-solana-client": ("Lsc/Elf.lean", 100, """
  let image := Lsc.Elf.mkExec ⟨#[x.toUInt8, (x / 256).toUInt8]⟩
  image.foldl (fun n b => n + b.toNat) 0"""),
    "lean-regex": ("regex/Regex/Data/Classes.lean", 120000, """
  let cls : Regex.Data.Classes := .difference (.atom (.perl ⟨false, .word⟩)) (.atom (.range 'a' 'f'))
  if cls.mem (Char.ofNat (x % 128)) then 11 else 7"""),
    "regex": ("Regex/Data/Array/Basic.lean", 10000, """
  let k := x / 17 % 4
  let a := Array.unique #[0, 0, k, k, 3, 3, 4, 5, 5]
  a.foldl (fun n y => n * 3 + y) 0"""),
    "ELFSage": ("ELFSage/Util/Flags.lean", 7000, """
  (Flags.getFlagBits x 16).foldl (· + ·) 0"""),
    "m-bus-parser": ("verification/application/OmsCiProfile.lean", 9000, """
  let mode := if x / 17 % 3 == 0 then OmsCiTable.Profile.wired else .wirelessModeC
  if OmsCiTable.applicable mode (80 + x % 128) then 19 else 3"""),
    "http": ("Http/CaseInsString.lean", 15000, """
  let accept : CaseInsString := ⟨"accept", "Accept", by decide +kernel⟩
  let host : CaseInsString := ⟨"host", "Host", by decide +kernel⟩
  let date : CaseInsString := ⟨"date", "Date", by decide +kernel⟩
  let headers := [(host, 1), (date, 2), (accept, 3)]
  let key := if x / 17 % 2 == 0 then accept else date
  let h := headers.find? (fun p => decide (p.1 = key))
  (h.map (fun p => p.1.length + p.2)).getD 0"""),
    "LeanSerde": ("LeanSerde/Core.lean", 15000, """
  let obj := LeanSerde.SerialValue.compound "pair" #[.nat x, .bool (x % 2 == 0), .ref (x % 13)]
  (LeanSerde.SerialValue.hashSerialValue obj).toNat % 999983"""),
    "lean4-json-schema": ("JsonSchema/Schema.lean", 20000, """
  let item := JsonSchema.anySchema (if x / 17 % 2 == 0 then some "child" else none)
  let schema := JsonSchema.objectSchema [("items", JsonSchema.arraySchema item)] ["items"]
  (JsonSchema.collectAllRefNames schema).length"""),
    "noperts": ("proof/MinimalityExtra/FamilyCube.lean", 25000, """
  NearSept.Cube.intLenBound (x % 317 : Nat) (x % 41 : Nat) (-33)"""),
    "advent-of-code-2024": ("Aoc2024/Lib/Utils.lean", 9000, """
  let line := if x / 17 % 3 == 0 then "2x14 17,5" else "X+13, Y+42"
  (extractNumbers line).foldl (· + ·) 0"""),
    "flapjack": ("Flapjack/NumSet.lean", 3000, """
  let keys := Flapjack.NumSet.fromList [7, 11, x % 32, 0, 9, 1, 7]
  keys.foldl (fun n k => n * 5 + k) 0"""),
    "yuami": ("lean/Yulang/FastqRecords.lean", 18000, """
  match Yulang.FastqRecords.scores (3 + x % 5) [[41,42],[43,44],[45,46]] with
  | some (qs, rest) => qs.foldl (· + ·) rest.length
  | none => 3"""),
    "noctium": ("Noctium/Verification/ImpactBindingNumber.lean", 15000, """
  let bytes := Noctium.Verification.ImpactBindingNumber.u64CompactBytes (x * (x % 4096))
  bytes.foldl (fun n b => n * 3 + b.toNat) 0"""),
    "YUP": ("correctness/YUP/Syntax.lean", 40000, """
  let ty := YUP.Ty.arrow (.list (.param (x % 2))) (.param 1)
  match ty.subst (.tcons .bool (.tcons (.tvar x) .tnil)) with
  | .arrow (.list .bool) (.tvar k) => k
  | _ => 7"""),
    "percolator-lean": ("Percolator/Proofs/KeepersGreedy.lean", 9000, """
  Percolator.Proofs.Keepers.below (fun i => (i + x) % 7) (fun i => i * i) [0,1,2,3,4,5,6] 4"""),
    "nyxis": ("Nyxis/Internal/Json.lean", 2500, """
  let cs := if x / 17 % 2 == 0 then "1.234e-12," else "-79.5e2]"
  match Nyxis.Internal.Json.number cs.toList with
  | some (v, _) => (Nyxis.Internal.Json.numText v).length
  | none => 0"""),
    "austrian-law-lean": ("AustrianLawLean/TRDG/Kosten.lean", 50000, """
  let g : AustrianLawLean.TRDG.Kosten.Gemeinde := ⟨x % 10000, x, x % 4 == 0⟩
  (g.beitragAufnahmeTag (x % 370)).getD 0"""),
    "svgolf": ("SvGolf/RoundRobin.lean", 9000, """
  let req := BitVec.ofNat 16 x
  let mask := SvGolf.RoundRobin.next req (BitVec.ofNat 16 0xfff0)
  (SvGolf.RoundRobin.pick req mask).toNat"""),
    "firelang": ("proofs/LoopPromises.lean", 15000, """
  let body : Nat → Fire.LoopPromises.Body Nat Nat := fun i =>
    if i == 0 then .ret 1 else .call (i-1) (fun r => .ret (r+i))
  (Fire.LoopPromises.run body 9 (body (x % 12))).getD 0"""),
    "slean": ("proofs/RunsOfAnEnvironment.lean", 5000, """
  let t := RunsOfAnEnvironment.Table.ofUnits
  let e := t.push (x % 8) [(), (), ()]
  if (t.look e (x % 11)).isSome then e else 19"""),
    "seedbed": ("lean/Spec/Rust/Input.lean", 30000, """
  let src := [65, 13, 10, x % 128, 13, 11, 10]
  match Spec.Rust.normalizedByte src (x % 8) with
  | some b => b.value + b.next
  | none => 1"""),
    "lean-dutch-law": ("NlLaw/Basic.lean", 7000, """
  let art : NlLaw.Node := ⟨"artikel", "2", 1, true, "1 2"⟩
  let ch : NlLaw.Node := ⟨"hoofdstuk", "1", 0, true, ""⟩
  let t := NlLaw.T.node (.node .leaf art .leaf) ch .leaf
  if (NlLaw.hits t "artikel" "2" [("hoofdstuk","1")] (1 + x % 3)).isSome then 9 else 4"""),
    "cedar-spec": ("cedar-lean/Cedar/Spec/Wildcard.lean", 400, """
  let s := if x / 17 % 3 == 0 then "ababac" else "abaabc"
  if Cedar.Spec.wildcardMatch s [.star, .justChar 'a', .star, .justChar 'b', .justChar 'c']
  then 11 else 5"""),
    "duper": ("Duper/Util/LazyList.lean", 4000, """
  let stream := (Duper.LazyList.nats (x % 9)).map (fun n => n * n)
  (stream.approx 7).foldl (· + ·) 0"""),
    "leanprof": ("Leanprof/Workload.lean", 800, """
  let s := if x / 17 % 2 == 0 then "lean_lib Core /- a /- b -/ -/" else "@[test_driver] lean_exe cli"
  let t := Leanprof.Workload.parseLean s
  2 * t.libs.size + 3 * t.exes.size + (if t.testDriver.isSome then 5 else 0)"""),
    "lean-us-law": ("UsLaw/Kernel/Basic.lean", 12000, """
  let s : UsLaw.Sec := ⟨"7", .inForce, [("a", .reserved), ("b", .inForce), ("b/1", .repealed)]⟩
  let path := if x / 17 % 3 == 0 then "b/1" else if x / 17 % 2 == 0 then "b" else "a"
  if s.live path then 13 else s.count path"""),
    "lean4-parseit": ("ParseIt/Input.lean", 6000, """
  let key : ParseIt.Parser ParseIt.Error.Trivial ParseIt.CharIterator Char Char :=
    (ParseIt.token 'a' *> ParseIt.token 'b') <|> (ParseIt.token 'a' *> ParseIt.token 'c')
  let text := if x / 17 % 3 == 0 then "ab" else if x / 17 % 2 == 0 then "ac" else "ad"
  match key.parseString text with
  | .ok c => c.toNat
  | .error _ => 1"""),
    "L4YAML": ("L4YAML/Spec/CharPredicates.lean", 12000, """
  let s := if x / 17 % 3 == 0 then "- item" else if x / 17 % 2 == 0 then "a: b" else "name"
  if L4YAML.CharPredicates.validPlainFirstBool s (x % 2 == 0) &&
     L4YAML.CharPredicates.noColonSpaceBool s then 17 else 5"""),
}

# GitHub owner and reference commit for each project. Newer checkouts can
# also be measured. Record their actual revisions and input digests below.
REFERENCES = {
    "lasm": ("Millillion", "99fff73546b9526f6840b1c2b16f65d25247395d"),
    "beamc": ("AFK-surf", "23eccf7185f6b3d657d0ed0668ef5c4d87b4d61f"),
    "talos": ("cajal-technologies", "33d92eb2ce0c90786dfc58ee9e590e3c74079024"),
    "theseus": ("akdemironur", "a08da0be922ce3ef7ff5a74c4943711aae636f8b"),
    "vrai": ("vrai-lang", "b5cbb2b894bc7fb5ba507705219640c3b4fefadb"),
    "invargent": ("lukstafi", "b47a407ec3f26b0e14b89227d3a8e205bc671263"),
    "mojo-grimoire": ("pmatos", "db6bc8078b4b2bcd05864d2a99d3a496634b1bd6"),
    "ship-your-interpreter": ("BasisResearch", "fb07094cff916318c34b07494a7d739f1e53989b"),
    "bald": ("kevinheavey", "23d39b4355499ca91aa07b635ee7997167dfb110"),
    "anneal": ("google", "67c96c46aa870c93d8bb0d4df4c82c163db879af"),
    "lean-web": ("vjeux", "97c0f889276eaaf9e4176ffe3cc54476d573bcaf"),
    "LeanCIL": ("NethermindEth", "5e8c281a7cf46d9fd88dacfc1d135761b4fda2ef"),
    "lean-bench": ("vjeux", "aa9d37e5962666409cda44f9622795fe030e7563"),
    "EthLib": ("ethereum", "3da45df03d678c7a2aa24da61cf295170aecd87b"),
    "eth-xmss-vrf": ("ethereum", "8ebd6fa682e75a3e3b5799a13a34cbc1cb057382"),
    "SPHINCS-": ("nconsigny", "e9cfae55c03ef42b95b660d2ded1a625c5ea577f"),
    "shrincsplus-ring-golf": ("bramcohen", "7f00f2bf98c518e49acb8ebeef4006aa19f655f0"),
    "seLe4n": ("swva-technologies", "d6c74a3ce03b3f5d4b4f9e9883d10695d8429b1e"),
    "lean-solana-client": ("Solizardking", "fa618ede3ca91e4a87e8528d044cb9dae398d539"),
    "lean-regex": ("pandaman64", "edec009dd92a38f9f305a671b4b76139f8648294"),
    "regex": ("bergmannjg", "9600e47fd8ecdf26a16cc73396dbf626267393e3"),
    "ELFSage": ("draperlaboratory", "8f3d6e753febf602a07a4495504738b968719520"),
    "m-bus-parser": ("maebli", "d0d1bcf584bbeb1852ee035e648c67b99a8f4ddc"),
    "http": ("JamesGallicchio", "6f0ad6723d3b1cc1ee9903d4a877f9be480dfab3"),
    "LeanSerde": ("oOo0oOo", "45811b4b086b063fb3821383ce8ab4e484a53e83"),
    "lean4-json-schema": ("predictable-machines", "731341725391922d94ffa3717415c8dd755697c7"),
    "noperts": ("tom7", "e7be906042af6e80b414596a9c310b99bc875236"),
    "advent-of-code-2024": ("mfornet", "ecc7c93cd337b9e8f4831b315c5783b3cc16ce1c"),
    "flapjack": ("flamingoponderado", "20997c36100e531682745e0e68d774dce1441084"),
    "yuami": ("momota1029", "5e2ab3dc0315f733a91de15d8d9a6735b7b90921"),
    "noctium": ("awjreynolds", "a509d53cf8aaa78f153ae66fb49e0a28687e9a8e"),
    "YUP": ("LaifsV1", "ad2ad51a172e3147cb2e68f5745a3386125e8271"),
    "percolator-lean": ("aeyakovenko", "521fd3c22984bb6dfc2274e93d0501729fb761ca"),
    "nyxis": ("NyxFoundation", "21284f9cd4fa76e85eb98d13fedc08897961e677"),
    "austrian-law-lean": ("haraldschilly", "9b6d75ac02b70fceae5f1aad413fede36ba15ef2"),
    "svgolf": ("thomasnormal", "aaf1c4408ca2bb8ead41ba784576d2e5256a22b0"),
    "firelang": ("justrach", "d7b69150a859ee80786604b7543468ee8126bff5"),
    "slean": ("vjeux", "d227852138d67737b63c9033c6c976d43d42c494"),
    "seedbed": ("vtemian", "db86a09e68b0f79e6b487afc9f343ed20557bd25"),
    "lean-dutch-law": ("degrootruben", "360f911f125b5b69e41bba22f7f97ab6a09e9ec8"),
    "cedar-spec": ("cedar-policy", "f8c2169e4d38f42de811fe0f11c701e9007e4c35"),
    "duper": ("leanprover-community", "abc6eddb881d0bf3d5616a9908c26462923a495b"),
    "leanprof": ("lambdaclass", "fbf425d6e9f98c67f00ee66433c519f54ca333ec"),
    "lean-us-law": ("lexifina", "07d1dc154aefdea4e156a0fdb794ed8ac71d43cc"),
    "lean4-parseit": ("fgdorais", "2a82a7870d698043364dfaa83c5ccc0fdee7505a"),
    "L4YAML": ("nasa-jpl", "d5cf364dd623863b4c4ccae06bb6753e2c12df72"),
}

# Upstream prerequisites in build order. Preserve their original module names
# so the selected source can import them without rewriting its imports.
SUPPORT = {
    "lean4-parseit": ("ParseIt.Prelude", "ParseIt.Error", "ParseIt.Basic", "ParseIt.Combinators"),
    "L4YAML": ("L4YAML.CapstoneAttr", "L4YAML.Init", "L4YAML.Spec.YamlSpec"),
}

DRIVER = """import Subject

def zooStep (x : Nat) : Nat :=
%s

def zooLoop : Nat → Nat → Nat
  | 0, s => s
  | i+1, s => zooLoop i ((s + zooStep (s + i) + 13) %% 1000003)

def zooBench (n : Nat) := zooLoop n 17
"""
MAIN = """import Driver

def main (args : List String) : IO Unit := do
  IO.println (zooBench ((args.headD "0").toNat!))
"""


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def checkout(root, name):
    nested = root / "community-zoo" / name
    return nested if nested.is_dir() else root / name


def sources(name):
    files = {module.replace(".", "/"): module.replace(".", "/") + ".lean"
             for module in SUPPORT.get(name, ())}
    return {**files, "Subject": CASES[name][0]}


def revision(root):
    if (root / "revision").is_file():
        return (root / "revision").read_text().strip()
    if (root / ".git").exists():
        return sp.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
    return None


def pack(args):
    data = io.BytesIO()
    with tarfile.open(fileobj=data, mode="w:gz") as archive:
        for name in args.projects:
            root = checkout(args.pack, name)
            for relative in sources(name).values():
                path = root / relative
                archive.add(path.resolve(), arcname=f"{name}/{relative}", recursive=False)
            rev = (revision(root) + "\n").encode()
            info = tarfile.TarInfo(f"{name}/revision")
            info.size = len(rev)
            archive.addfile(info, io.BytesIO(rev))
    target = shlex.quote(str(args.sources))
    payload = base64.b64encode(data.getvalue()).decode()
    print(f"mkdir -p {target} && echo {payload} | base64 -d | tar -xz -C {target}")


def run(argv, directory, timeout=150):
    start = time.perf_counter_ns()
    p = sp.run(argv, cwd=directory, env=dict(os.environ, LEAN_PATH=str(directory)),
               capture_output=True, text=True, timeout=timeout)
    elapsed = (time.perf_counter_ns() - start) / 1e6
    if p.returncode or "PANIC" in p.stderr:
        raise RuntimeError(f"{Path(argv[0]).name} exited {p.returncode}\n{(p.stdout+p.stderr)[-3000:]}")
    return p.stdout, elapsed


@functools.lru_cache(None)
def imports(roots):
    output, _ = run(["lean", "--run", ROOT / "tests/real_apps_bench/Imports.lean", *roots], ROOT)
    paths = output.splitlines()
    if not paths or not all(Path(p).is_file() for p in paths):
        raise RuntimeError("invalid toolchain import closure")
    return paths


def execute(path, n):
    # wait4 gives CPU usage for this child alone. Read the kernel's peak RSS
    # while the image is live, avoiding fork-time RSS inherited from Python.
    with (path.parent / "stdout").open("wb") as output:
        start = time.perf_counter_ns()
        pid = os.posix_spawn(str(path), [str(path), str(n)], os.environ,
                             file_actions=[(os.POSIX_SPAWN_DUP2, output.fileno(), 1)])
        status = Path(f"/proc/{pid}/status")
        fd = os.pidfd_open(pid) if hasattr(os, "pidfd_open") else None
        peak = None
        try:
            while True:
                try:
                    data = status.read_text()
                    match = re.search(r"^VmHWM:\s*(\d+) kB", data, re.M)
                    if match and data.startswith(f"Name:\t{path.name}\n"):
                        peak = max(peak or 0, int(match[1]))
                except (FileNotFoundError, ProcessLookupError):
                    pass
                done, code, usage = os.wait4(pid, os.WNOHANG)
                if done:
                    break
                if time.perf_counter_ns() - start > 30_000_000_000:
                    raise TimeoutError(str(path))
                # pidfd becomes readable immediately on exit.
                if fd is None:
                    time.sleep(0.0002)
                else:
                    select.select([fd], [], [], 0.00025)
        except BaseException:
            os.kill(pid, 9)
            os.waitpid(pid, 0)
            raise
        finally:
            if fd is not None:
                os.close(fd)
        wall_ms = (time.perf_counter_ns() - start) / 1e6
    if code:
        raise RuntimeError(f"{path.name} exited {os.waitstatus_to_exitcode(code)}")
    raw = Path(output.name).read_bytes()
    if not re.fullmatch(rb"(0|[1-9][0-9]*)\n", raw):
        raise ValueError(f"{path.name} produced invalid checksum {raw[:100]!r}")
    return dict(wall_ms=wall_ms, cpu_ms=(usage.ru_utime + usage.ru_stime) * 1000,
                vmhwm_kib=peak, value=int(raw))


def compile_one(args, directory, backend, modules):
    sinter = backend == "sinter"
    units = modules + ([] if sinter else ["Main"])
    elapsed = 0
    for unit in units:
        (directory / (unit+".olean")).unlink(missing_ok=True)
        cmd = ["lean", "-o", unit+".olean"]
        if not sinter:
            cmd += ["-c", unit+".c", "-Dcompiler.postponeCompile=false"]
        elapsed += run([*cmd, unit+".lean"], directory)[1]
    exe = directory / backend
    exe.unlink(missing_ok=True)
    if sinter:
        cmd = [args.sinterc, "compile-olean", *common(modules), "--no-catalog",
               "--jobs", "1", "--exe", "--verify", "-o", exe]
    else:
        cmd = ["leanc", "-O3", "-DNDEBUG", "-o", exe, *(u+".c" for u in units)]
    log, link = run(cmd, directory)
    (directory / (backend+".log")).write_text(log)
    # Measure stripping on a disposable copy. GNU strip can move .text in
    # the static executable. Hash and run the exact image the compiler wrote.
    size = exe.stat().st_size
    stripped = size
    if ".symtab" in run(["readelf", "-SW", exe], directory)[0]:
        with tempfile.TemporaryDirectory(dir=directory) as tmp:
            copy = Path(tmp).resolve() / "stripped"
            run(["strip", "--strip-all", "-o", copy, exe], directory)
            stripped = copy.stat().st_size
    return dict(frontend_ms=elapsed, backend_ms=link, total_ms=elapsed+link,
                executable_bytes=size, stripped_bytes=stripped, sha256=digest(exe))


def common(modules):
    return ["--lib-list", "imports.txt", *(u+".olean" for u in modules),
            "--entry", "zooBench", "--allow-partial"]


def heap_profile(args, directory, modules, n, expected):
    # Use a separate executable. Never mix its overhead into the runtime samples.
    cmd = [args.sinterc, "profile-run", *common(modules), "--no-catalog", "--json", "--", str(n)]
    p = sp.run(cmd, cwd=directory, capture_output=True, text=True, timeout=150,
               env=dict(os.environ, LEAN_PATH=str(directory), TMPDIR=str(directory)))
    (directory / "profile-run.json").write_text(p.stderr)
    if p.returncode or p.stdout != f"{expected}\n":
        raise RuntimeError(f"profile-run exited {p.returncode}, output {p.stdout}, {p.stderr[-600:]}")
    try:
        data = json.loads(p.stderr)
    except json.JSONDecodeError as exc:
        raise RuntimeError(f"invalid profile-run output: {p.stderr[-600:]}") from exc
    if data["schema"] != "sinter.profile.v1" or data["exitCode"]:
        raise ValueError("invalid heap profile")
    return data


def measure(args, name):
    relative, n, body = CASES[name]
    n *= args.scale
    root = checkout(args.sources, name)
    directory = args.output / name
    directory.mkdir(parents=True, exist_ok=True)
    files = sources(name)
    modules = [*files, "Driver"]
    roots = set()
    hashes = {}
    for unit, path in files.items():
        target = directory / (unit + ".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((root / path).read_bytes())
        hashes[path] = digest(target)
        roots.update(re.findall(r"^(?:(?:public|meta|private) )*import (\S+)", target.read_text(), re.M))
    (directory / "Driver.lean").write_text(DRIVER % body.strip("\n"))
    (directory / "Main.lean").write_text(MAIN)
    deps = imports(tuple(sorted(roots.difference(SUPPORT.get(name, ())))))
    (directory / "imports.txt").write_text("\n".join(deps)+"\n")
    row = dict(project=name, source=relative, sha256=hashes[relative], inputs=hashes, iterations=n,
               revision=revision(root), imports=len(deps),
               errors={}, builds={"lean": [], "sinter": []}, runs={"lean": [], "sinter": []})
    order = ["lean", "sinter"]
    row["build_checks"] = []
    for i in range(args.builds):
        for engine in order[::1 if i % 2 == 0 else -1]:
            try:
                row["builds"][engine].append(compile_one(args, directory, engine, modules))
            except (RuntimeError, sp.TimeoutExpired) as exc:
                row["errors"][engine] = str(exc)
        if row["errors"]:
            return row
        # Exercise each fresh pair before the next build replaces the executables.
        try:
            values = [execute(directory / b, n)["value"] for b in order]
            row["build_checks"].append(values)
            if values[0] != values[1] or values != row["build_checks"][0]:
                raise RuntimeError(f"build {i+1} checksum mismatch: {row['build_checks']}")
        except (RuntimeError, OSError, ValueError) as exc:
            row["errors"]["execution"] = str(exc)
            return row
    for mode in ["inspect", "cone-xray", "doctor"]:
        try:
            flags = {"inspect": ["--no-catalog"], "cone-xray": [], "doctor": ["--top", "10000"]}[mode]
            out, _ = run([args.sinterc, mode, *common(modules), *flags, "--json"], directory)
            report = json.loads(out)
            (directory / (mode+".json")).write_text(out)
            if mode == "doctor":
                if report["schema"] != "sinter.doctor.v1":
                    raise ValueError("invalid doctor report")
                if len(report["findings"]) != report["totalFindings"]:
                    raise ValueError("truncated doctor findings")
                row["doctor"] = report
            elif mode == "inspect":
                functions = report["functions"]
                by_index = {f["index"]: f for f in functions + report["support"]}
                row["inspect"] = dict(functions=len(functions),
                    grades=dict(Counter(f["grade"] for f in functions)),
                    sites=[(f["name"], len(f["allocations"])) for f in functions if f["allocations"]],
                    spills=sum(f["x86_64"]["spillCount"] for f in functions),
                    allocations=[s["kind"] for f in functions for s in f["allocations"]],
                    closures=sum(len(f["closures"]) for f in functions),
                    x64=report["x86_64Bytes"], arm64=report["arm64Bytes"])
            else:
                row["xray"] = report
        except (RuntimeError, sp.TimeoutExpired, ValueError, KeyError) as exc:
            row["errors"][mode] = str(exc)
    if "inspect" in row and "xray" in row:
        for key, target in [("x64", "x86_64Bytes"), ("arm64", "arm64Bytes")]:
            if row["inspect"][key] != row["xray"][target]:
                row["errors"][target] = "different linked code sizes from inspect and cone-xray"
        for proc in row["xray"]["largest"] + row["xray"]["slowest"]:
            ref = by_index.get(proc["index"])
            if not ref or proc["name"] != ref["name"] or any(
                    proc[t+"Bytes"] != ref[t]["bytes"] for t in ("x86_64", "arm64")):
                row["errors"]["procedures"] = f"different procedure layout for {proc['name']}"
                break
    try:
        row["checks"] = []
        for i, size in enumerate([0, 37, n, *([n]*args.runs)]):
            samples = {b: execute(directory / b, size) for b in order[::1 if i % 2 == 0 else -1]}
            values = [samples[b]["value"] for b in order]
            row["checks"].append([size, *values])
            if values[0] != values[1] or (size == n and values != row["build_checks"][0]):
                raise RuntimeError(f"output mismatch for {size}: {values}")
            if i >= 3:
                for b in order:
                    if samples[b]["vmhwm_kib"] is None:
                        raise RuntimeError(f"missed VmHWM for {b} sample {i-2}")
                    row["runs"][b].append(samples[b])
        row["medians"] = {}
        for b in order:
            med = {}
            for group in ("builds", "runs"):
                for key in row[group][b][0]:
                    if key.endswith(("_ms", "_bytes", "_kib")):
                        xs = [r[key] for r in row[group][b] if r[key] is not None]
                        med[key] = statistics.median(xs) if xs else None
            row["medians"][b] = med
    except (RuntimeError, OSError, ValueError) as exc:
        row["errors"]["execution"] = str(exc)
    if args.profile_heap and "medians" in row:
        try:
            row["profile"] = heap_profile(args, directory, modules, n, row["checks"][2][1])
        except (RuntimeError, sp.TimeoutExpired, ValueError, KeyError) as exc:
            row["errors"]["profile-run"] = str(exc)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, default=Path("/tmp/sinter-zoo"))
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--pack", type=Path)
    action.add_argument("--list", action="store_true", help="list source repositories and files")
    parser.add_argument("--output", type=Path, default=ROOT / ".lake/community-zoo")
    parser.add_argument("--sinterc", type=Path, default=ROOT / ".lake/build/bin/sinterc")
    parser.add_argument("--scale", type=int, default=10)
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--builds", type=int, default=1)
    parser.add_argument("--profile-heap", action="store_true",
                        help="also collect a separate instrumented Sinter heap profile")
    parser.add_argument("projects", nargs="*")
    args = parser.parse_args()
    args.projects = args.projects or list(CASES)
    if not set(args.projects) <= CASES.keys() or min(args.runs, args.builds, args.scale) < 1:
        parser.error("use known projects and positive sample counts")
    if args.list:
        for name in args.projects:
            owner, commit = REFERENCES[name]
            print(json.dumps(dict(project=name, url=f"https://github.com/{owner}/{name}",
                                  revision=commit, files=list(sources(name).values()))))
        return 0
    if args.pack:
        return pack(args)
    if not sys.platform.startswith("linux"):
        parser.error("measurements require Linux")
    args.sinterc = args.sinterc.resolve()
    args.output = args.output.resolve()
    args.output.mkdir(parents=True, exist_ok=True)
    print("TOOLCHAIN", run(["lean", "--version"], ROOT)[0].strip(), digest(args.sinterc), flush=True)
    failed = False
    for name in args.projects:
        try:
            row = measure(args, name)
        except Exception as exc:
            row = dict(project=name, errors={"prepare": str(exc)})
        failed |= bool(row["errors"])
        data = json.dumps(row, separators=(",", ":"))
        (args.output / (name+".json")).write_text(data+"\n")
        print("ZOO", data, flush=True)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
