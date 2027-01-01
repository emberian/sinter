# SPDX-License-Identifier: AGPL-3.0-only
"""Materialize adapted Lean 4.37.1 examples using a local Git checkout.

Run LEAN4_SOURCE=/path/to/lean4 python3 tests/wide/upstream.py > /tmp/upstream.json
on the source host. Keep the JSON outside the repository. The borrowed source
fragments are Apache-2.0 (leanprover/lean4, see LICENSE in the pinned checkout).
This file contains only our adapters. Excerpts stop before IO mains or interactive
commands. We remove module/export annotations for the single-unit runner.
"""
import json
import os
from pathlib import Path
import subprocess

REVISION = "6be762c4573d467cf3159beda61a8e74cc269a36"
ROOT = Path(os.environ.get("LEAN4_SOURCE", "~/src/lean4")).expanduser()
CASES = {}


def case(tag, family, n, description, path, adapter, *, start=None, stop="\ndef main", expected):
    raw = subprocess.check_output(["git", "-C", ROOT, "show", f"{REVISION}:{path}.lean"], text=True)
    begin = raw.index(start) if start else 0
    body = raw[begin:raw.index(stop, begin)]
    if body.startswith("module\n"):
        body = body.removeprefix("module\n").replace("public import ", "import ")
        body = body.replace("public section\n", "").replace(", expose]", "]")
    if tag == "trees":
        # The upstream playground predates the unqualified Add typeclass.
        body = body.replace("| Add l r", "| Expr.Add l r")
    source = f"-- Excerpt from leanprover/lean4 {REVISION} {path}.lean (Apache-2.0)\n{body}\n{adapter}\n"
    row = dict(source=source, n=n, small=17, family=family, description=description)
    row["expected"] = expected
    CASES["up_" + tag] = row


case("sigma", "iterators", 18_000_000, "Traversal through a dependent Sigma iterator",
     "tests/compile_bench/sigmaIterator", """
def bench (n : Nat) : Nat := g n
""", expected=136)

case("rbmap", "containers", 120_000, "Library red-black insertion plus a key-sensitive fold",
     "tests/compile_bench/rbmap_library", """
def bench (n : Nat) : Nat :=
  (mkMap n).fold (fun s k v => if v then s + k + 1 else s) 0
""", expected=12)

case("hamt", "containers", 160_000, "Persistent hash-map deletions with queries on all versions",
     "tests/compile/phashmap", """
def bench (n : Nat) : Nat := Id.run do
  let a := mkMap n
  let b := delOdd n a
  let c := delLess (n/3) b
  let mut sum := 0
  for k in [:n] do
    sum := sum + (a.find? k).getD 1 + 3*(b.find? k).getD 2 + 7*(c.find? k).getD 3
  return sum
""", expected=8419)

case("matrix", "arrays", 1_620, "Map, indexed map and Fin-indexed map on nested rows",
     "tests/compile/arrayMapIdxInPlace", """
def bench (n : Nat) : Nat := viaMap n + 3 * viaMapIdx n + 7 * viaMapFinIdx n
""", expected=187)

case("vector", "arrays", 700_000, "Nested dependent vector updates with a read of every row",
     "tests/compile/vector_modify", """
def bench (n : Nat) : Nat :=
  (modifyRows n 24).toArray.foldl (fun s row => s + row[0] + 5 * row[23]) 0
""", stop="\npublic def main", expected=986)

case("lazy", "streams", 65_000, "Interleaved lazy streams with delayed filtering and finite demand",
     "tests/compile/lazylist", """
def bench (n : Nat) : Nat :=
  let evens := (iota 1).filter (fun i => i % 2 == 0)
  let odds := (iota 0).map (fun i => i * 2 + 1)
  ((evens.interleave odds).approx n).foldl (fun s x => (s*17+x)%1000003) 0
""", stop="\ndef tst :", expected=378862)

case("utf8push", "text", 100_000, "Mixed-width Unicode construction and UTF-8 round trips",
     "tests/compile/string_push", """
def bench (n : Nat) : Nat :=
  let xs := mkChars n
  let s := xs.foldl String.push ""
  let t := s.push '界'
  if check xs s && check (xs.push '界') t then s.utf8ByteSize + t.utf8ByteSize else 0
""", expected=87)

case("utf8loss", "text", 42_000, "Lossy decoding with generated malformed byte sequences",
     "tests/compile/string_fromUTF8Lossy", """
def bench (n : Nat) : Nat :=
  (randomInputs n 17).foldl (fun s b =>
    let t := String.fromUTF8Lossy b
    s + 11*t.length + t.utf8ByteSize) 0
""", start="def boundaryBytes", expected=3219)

case("byteorder", "bytes", 40_000, "All comparison operations on pairs with long common prefixes",
     "tests/compile/bytearray_order", """
def bench (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [:n] do
    let len := 7 + i % 61
    let xs := ByteArray.mk (Array.replicate len i.toUInt8)
    let ys := xs.set! (len-1) (i*19).toUInt8
    let r := viaRuntime xs ys
    s := s + (if r.lt then 1 else if r.beq then 2 else 3) +
      (r.min.getLast?.getD 0).toNat + 7*(r.max.getLast?.getD 0).toNat
  return s
""", stop="\n/-- Goes through instance", expected=12892)

case("trie", "text", 3_700, "Build paired Unicode prefix indexes and test longest matches",
     "tests/compile/trie", """
def bench (n : Nat) : Nat := Id.run do
  let mut t := T.empty
  for i in [:n] do t := t.insert (keys[i%keys.size]! ++ toString i)
  let (tr, a) := t
  let mut s := 0
  for w in a do
    let p := ((tr.matchPrefix (w ++ "!") 0).getD "").utf8ByteSize
    s := s + p + (if tr.find? w == some w then 1 else 0)
  return s
""", stop="\n/-- A convenience function", expected=112)

case("wordio", "bytes", 1_800_000, "Generate and serialize 64-bit words, then read them backwards",
     "tests/compile_bench/io_compute", """
def bench (n : Nat) : Nat := Id.run do
  let mut b := ByteArray.emptyWithCapacity (n*8)
  let mut s := 42
  for _ in [:n] do
    let (u, v) := xorshift64 s
    s := u
    b := pushLE b v
  let mut w : UInt64 := 0
  for i in [:n] do w := 31*w + readLE b ((n-1-i)*8)
  return w.toNat % 1000000007
""", start="-- xorshift64", stop="\ndef timeS", expected=478628943)

case("trees", "interpreters", 2_100, "Build and evaluate a forest of natural expression trees",
     "tests/playground/arith_eval_nat", """
def bench (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [:n] do s := s + eval (mkExpr (8+i%4) (i%17))
  return s
""", expected=134115)

case("transform", "interpreters", 42_000, "Fold and denote typed de Bruijn terms",
     "doc/examples/deBruijn", """
def buildTerm (x : Nat) : Nat → Term [] Ty.nat
  | 0 => Term.const x
  | k+1 => Term.plus (buildTerm x k) (Term.plus (Term.const k) (Term.const x))
def bench (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [:n] do
    let t := Term.app (Term.app add (buildTerm (i%31) 32)) (Term.const i)
    s := s + t.constFold.denote HList.nil
  return s
""", stop="\n/-!\nThe correctness", expected=13056)

case("interpreter", "interpreters", 650_000, "Evaluate dependent closures with a signed argument",
     "doc/examples/interp", """
def bench (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [:n] do
    let e : Expr Vec.nil Ty.int := app (app add (val (Int.ofNat i))) (val (-13))
    s := s + (e.interp Env.nil).natAbs
  return s
""", stop="\n#eval add.interp", expected=97)

case("ordered", "containers", 130_000, "Persistent BST updates, seeks and ordered traversal",
     "doc/examples/bintree", """
def bench (n : Nat) : Nat := Id.run do
  let mut t : Tree Nat := .leaf
  for i in [:n] do
    t := t.insert ((i*6180339)%10000019) (7*i)
  let mut s := 0
  for i in [:n] do
    s := s + (t.find? ((i*6180339)%10000019)).getD 1
  return t.toList.foldl (fun z kv => (z*19 + kv.1 + kv.2)%1000000007) s
""", stop="\n#eval", expected=341039396)

case("sort", "sorting", 550_000, "Quicksort seeded UInt32 data with an order-sensitive fold",
     "tests/bench/qsort/Main", """
def bench (n : Nat) : Nat :=
  let a := mkRandomArray n n.toUInt32 (Array.mkEmpty n)
  (a.qsort (· < ·)).foldl (fun x y => (31*x+y.toNat)%1000000007) 0
""", expected=433895528)

if __name__ == "__main__":
    print(json.dumps(CASES, ensure_ascii=False))
