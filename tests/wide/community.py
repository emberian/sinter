# SPDX-License-Identifier: AGPL-3.0-only
"""Second set of clients for the unmodified community modules.

Each application owns its data generator, loop structure and terminal
observation. An integer argument bounds the amount of work. In particular,
there is no universal repetition or state-update loop around these clients.
The expected value is the stock Lean response at 17 on the corresponding
community_zoo.py revision, recorded before Sinter measurements.
"""


def _case(project, family, description, n, expected, body):
    return dict(project=project, family=family, description=description, n=n,
                small=17, expected=expected,
                source='import Subject\nset_option autoImplicit false\n' + body)


CASES = {
    'handle-churn': _case(
        'lasm', 'mutable-state', 'Allocate, recycle and probe handles in a bounded arena.',
        28000, 788105105, r"""
open Lasm.Cli

def churn : Nat → HandleTable → Nat → Nat
  | 0, t, failures =>
    t.entries.foldl (fun h (k,v) => (h*97 + k*13 + v.length) % 1000000007) failures
  | n+1, t, failures =>
    let t := if n % 3 == 0 then t.delete ((t.next + 11*n) % 48 + 1) else t
    match t.allocate (if n % 7 == 0 then "long-lived" else "slot") with
    | .ok (_, t') => churn n t' failures
    | .error _ => churn n (t.delete ((n + failures) % 48 + 1)) (failures+1)

def bench (n : Nat) := churn n ⟨[],1,48,1⟩ 0
"""),
    'sparse-counts': _case(
        'talos', 'maps', 'Increment or retire counters, charging displaced values.',
        150000, 3414, r"""
open Wasm.RustStd.HashMap

def updateCounts : Nat → Map Nat Nat → Nat → Nat
  | 0, m, retired => m.foldl (fun a (k,v) => a + (k+1)*v) retired
  | n+1, m, retired =>
    let k := (n*29 + n/11 + retired%13) % 96
    let x := (get m k).getD 0 + n%7 + 1
    if x > 30 then
      let (old,m') := remove m k
      updateCounts n m' (retired + (old.getD 0)*17)
    else
      let (old,m') := insert m k x
      updateCounts n m' (retired + (old.getD 0))

def bench (n : Nat) := updateCounts n [] 0
"""),
    'successor-index': _case(
        'LeanCIL', 'search', 'Build an ordered index and interleave exact and successor searches.',
        640000, 361272027, r"""
open CIL.Extraction

def queries (t : SearchTree Nat) (slots : Nat) : Nat → Nat → Nat
  | 0,h => h
  | n+1,h =>
    let k := (n*37 + h) % (slots*3+5)
    let result := match t.find? k with
      | some v => v*3
      | none =>
        match t.above? k with
        | some (next,v) => v + 71*(next-k)
        | none => 99
    queries t slots n ((h*31 + result)%1000000007)

def bench (n : Nat) :=
  let count := 511 + n%257
  let t := SearchTree.ofSorted ((List.range count).map fun i => (3*i, (i+1)*(i+7)))
  queries t count n 1
"""),
    'tree-layout': _case(
        'theseus', 'trees', 'Construct asymmetrical trees and consume the serialized child layout.',
        6000, 646844655, r"""
open Theseus.Framework.Tree

def shapeAt : Nat → Nat → Shape
  | 0,_ => .empty
  | d+1,s =>
    let branch := shapeAt d (s*5+7)
    let other := if s%4 == 0 then Shape.empty else shapeAt d (s*3+11)
    if s%3 == 0 then .fork other branch else .fork branch other

def layouts : Nat → Nat → Nat
  | 0,h => h
  | n+1,h =>
    let tree := shapeAt (6 + n%4) (n+h%113)
    let score := (entry tree).foldl (fun a i => (33*a+i.natAbs)%1000000007) h
    layouts n (score+tree.count)

def bench (n : Nat) := layouts n 5
"""),
    'graph-components': _case(
        'vrai', 'graphs', 'Run SCC decomposition over generated rings with changing cross links.',
        10000, 133858916, r"""
open Pipeline.Scc

def analyzeGraph (seed : Nat) :=
  let size := 31 + seed%47
  let succ := fun v =>
    let next := if v%7 == 6 then v-6 else (v+1)%size
    if (v+seed)%5 == 0 then [next,(v*19+seed/2)%size] else [next]
  let (ids,count) := components size succ (fun _ => true) (2*size)
  ids.foldl (fun h v => (h*17+v)%1000000007) count

def bench (n : Nat) :=
  (List.range n).foldl (fun h i => (h + analyzeGraph (i+h%1009))%1000000007) 0
"""),
    'decimal-fields': _case(
        'mojo-grimoire', 'parsing', 'Scan decimal magnitudes, malformed exponents and unconsumed delimiters.',
        240000, 479647971, r"""
open MojoGrimoire.Parse

def scanFields : Nat → Nat → Nat
  | 0,h => h
  | n+1,h =>
    let x := h + 97*n
    let tail := if x%11 == 0 then "e-" else if x%3 == 0 then "E+02;" else ","
    let cs := ("." ++ toString (x%100000) ++ tail).toList
    let answer := match scanDecimal (some (x%97)) cs with
      | .ok (some (d,rest)) => d.coefficient + d.exponent.natAbs*11 + rest.length
      | .ok none => 31
      | .error e => e.length + 17
    scanFields n ((h*19 + answer)%1000000007)

def bench (n : Nat) := scanFields n 41
"""),
    'fair-streams': _case(
        'duper', 'lazy', 'Zip, interleave and consume finite windows of delayed streams.',
        13000, 548941151, r"""
open Duper.LazyList

def chunks : Nat → Nat → Nat
  | 0,h => h
  | n+1,h =>
    let a := (nats (h%301)).map (fun i => i*3+1)
    let b := (nats n).map (fun j => j*j%1777)
    let mixed := (a.interleave b).zip (nats 5)
    let xs := mixed.approx (5 + (h+n)%23)
    chunks n (xs.foldl (fun s (v,w) => (s*11+v*w)%1000000007) h)

def bench (n : Nat) := chunks n 43
"""),
    'composed-classes': _case(
        'lean-regex', 'predicates', 'Compose a changing character class, classify a mixed Unicode buffer and count transitions.',
        17500, 476446, r"""
open Regex.Data

def classify (k : Nat) :=
  let c := Char.ofNat (97+k%19)
  let d := Char.ofNat (c.toNat+5)
  let ascii := Classes.difference (.atom (.perl ⟨false,.word⟩)) (.atom (.range c d))
  let extra := Classes.atom (.range 'α' 'ω')
  let cls := if k%3 == 0 then ascii.union extra else ascii.symDiff extra
  let input := (List.range 128).map fun j =>
    if (j+k)%11 == 0 then Char.ofNat (935+j%64) else Char.ofNat (32+(j*19+k)%95)
  let (transitions,h,_) := input.foldl (fun (t,a,last) ch =>
    let hit := cls.mem ch
    (if hit != last then t+1 else t, if hit then a+ch.toNat else a, hit)) (0,0,false)
  transitions*257 + h

def bench (n : Nat) := (List.range n).foldl (fun s i => s + classify i) 0
"""),
    'run-dedup': _case(
        'regex', 'arrays', 'Reduce runs of adjacent duplicates and retain run order in a digest.',
        18500, 8701813, r"""
def squeeze (n : Nat) : Nat :=
  let xs := (Array.range (76+n%147)).map fun i =>
    let k := i/(2+n%5)
    (k*k + 41*k + n) % 23
  let unique := xs.unique
  unique.foldl (fun h v => (h*31+v)%1000003) unique.size

def bench (n : Nat) := (List.range n).foldl (fun s i => s + squeeze i) 0
"""),
    'json-array': _case(
        'nyxis', 'parsing', 'Parse arrays of objects with escapes and digest their canonical JSON text.',
        22000, 783867089, r"""
open Nyxis.Internal.Json

def documents : Nat → Nat → Nat
  | 0,s => s
  | n+1,s =>
    let number := toString ((s + 7919*n)%100000)
    let suffix := if n%11 == 0 then ",]" else "]"
    let doc := "[{\"name\":\"α\\nβ\",\"count\":" ++ number ++ "},false,null" ++ suffix
    let next := match parse doc with
      | .ok json => (text json).foldl (fun a ch => (a*37+ch.toNat)%1000000007) s
      | .error e => (s+e.length)%1000000007
    documents n next

def bench (n : Nat) := documents n 13
"""),
    'utf16-slices': _case(
        'lean-web', 'unicode', 'Encode mixed-width strings and consume all UTF-16 code units in order.',
        210000, 797935422, r"""
def encodeSlice (n h : Nat) :=
  let s := ("aβ😺".push (Char.ofNat (97+n%25))).push (Char.ofNat (65536+(n+h)%50000))
  let units := Ecma.Utf16.unitsOfString s
  units.foldl (fun a u => (a*257+u)%1000000007) (h + s.length)

def bench (n : Nat) := (List.range n).foldl (fun h i => encodeSlice i h) 31
"""),
    'reconciliation': _case(
        'anneal', 'sorting', 'Canonicalize batches of colliding text keys and re-read the flattened payload.',
        22000, 14055457, r"""
open ContractsTest.AssumeStub

def mergeBatch (i h : Nat) :=
  let keys := (List.range (21+i%19)).map fun j =>
    let x := (j*j + j*3 + h + i) % 19
    [65 + x/5, 97 + x%5, 48 + x%10]
  let ys := sortUnique keys
  (joinComma ys).foldl (fun a b => (a*7+b)%1000000007) (h + ys.length)

def bench (n : Nat) := (List.range n).foldl (fun h i => mergeBatch i h) 1
"""),
    'type-substitution': _case(
        'YUP', 'types', 'Construct a nested type, specialize its parameters, and traverse the result.',
        57000, 238922, r"""
open YUP

def exprTy : Nat → Nat → Ty
  | 0,s => .param (s%3)
  | d+1,s =>
    if s%5 == 0 then .list (exprTy d (s+1))
    else .arrow (exprTy d (s*2+1)) (.pair (.param (s%3)) (exprTy d (s*3+7)))

def sizeTy : Ty → Nat
  | .arrow x y => 3 + 2*sizeTy x + sizeTy y
  | .pair x y => 7 + sizeTy x + 2*sizeTy y
  | .list x => 5 + sizeTy x
  | .tvar i => i + 1
  | .bool => 13
  | .nat => 17
  | _ => 19

def bench (n : Nat) :=
  (List.range n).foldl (fun h i =>
    let sub := Ty.tcons .bool (.tcons (.list .nat) (.tcons (.tvar (h%101)) .tnil))
    let ty := exprTy (3+i%4) i
    (h + sizeTy (ty.subst sub))%1000000007) 0
"""),
    'schema-refs': _case(
        'lean4-json-schema', 'traversal', 'Collect ordered references from nested arrays, tuples and object properties.',
        19000, 654431856, r"""
open JsonSchema

def schemas (i h : Nat) :=
  let fields := (List.range (7 + i%13)).map fun j =>
    let ref := anySchema (some ("Node" ++ toString ((h+j*j)%23)))
    let item := if j%2 == 0 then arraySchema ref else tupleSchema [ref,booleanSchema]
    ("property" ++ toString j,item)
  let s := objectSchema fields ["property0"]
  (collectAllRefNames s).foldl (fun a name =>
    name.toList.foldl (fun b c => (b*17 + c.toNat)%1000000007) a) h

def bench (n : Nat) := (List.range n).foldl (fun h i => schemas i h) 9
"""),
    'fastq-wrap': _case(
        'yuami', 'sequence', 'Decode wrapped score records with variable widths, unconsumed tail and malformed rows.',
        55000, 615299089, r"""
open Yulang.FastqRecords

def record (i h : Nat) :=
  let widths := (List.range (3+i%6)).map fun j => 3 + (h+23*j)%11
  let pieces := widths.map fun width =>
    (List.range width).map fun k => 33 + (i+k+h)%79
  let need := widths.sum - (if i%7 == 0 then 1 else 0)
  match scores need (pieces ++ [[64,73,68]]) with
  | some (xs,rest) => xs.foldl (fun a v => (a*31+v)%1000000007) (h + rest.length)
  | none => (h*3+1)%1000000007

def bench (n : Nat) := (List.range n).foldl (fun h i => record i h) 17
"""),
    'nested-queries': _case(
        'lean-dutch-law', 'lookup', 'Traverse ordered parent references and test address, kind, number and liveness.',
        1250003, 648678, r"""
open NlLaw

def chapter (code : Nat) (id : String) (live : Bool) : T Node :=
  let a := T.node T.leaf (Node.mk "article" "A" code live "paragraph-one") T.leaf
  let b := T.node T.leaf (Node.mk "article" "B" code (!live) "second") T.leaf
  .node a ⟨"chapter",id,1,true,""⟩ b

def readRefs (t : T Node) : Nat → Nat → Nat
  | 0,a => a
  | i+1,a =>
    let k := (i+a)%7 + 1
    let kind := if (i/7)%2 == 0 then "A" else "B"
    let w := if (i/11)%2 == 0 then "one" else "two"
    let v := match hits t "article" kind [("chapter", w),("book", "I")] k with
      | none => k
      | some z => z.subs.length + (if z.live then 100 else 7)
    readRefs t i ((a*5+v)%1000003)

def bench (n : Nat) :=
  let t := T.node (chapter 2 "one" (n%3==0)) (Node.mk "book" "I" 0 true "")
    (chapter 3 "two" (n%5==0))
  readRefs t n 11
"""),
    'token-sequence': _case(
        'lean4-parseit', 'parsing', 'Run a variable-length token sequence, recover at the original input, observe the parsed payload.',
        72000, 235619047, r"""
open ParseIt

def readSeq (i h : Nat) :=
  let body := (List.range (3+h%13)).map fun j => Char.ofNat (97+(j+i)%26)
  let p : Parser Error.Trivial CharIterator Char (List Char) :=
    tokenList (body ++ ['!']) <|> tokenList (body ++ ['?'])
  let term := if i%5 == 0 then 'λ' else if i%2 == 0 then '?' else '!'
  match p.parseString (String.ofList (body ++ [term,'π'])) with
  | .ok xs => xs.foldl (fun a c => (a*37+Char.toNat c)%1000000007) h
  | .error _ => (h+13)%1000000007

def bench (n : Nat) := (List.range n).foldl (fun h i => readSeq i h) 2
"""),
    'yaml-keys': _case(
        'L4YAML', 'unicode', 'Validate dynamic plain keys with context-dependent delimiters and trailing punctuation.',
        150000, 599695409, r"""
open L4YAML.CharPredicates

def countKeys : Nat → Nat → Nat
  | 0,a => a
  | n+1,a =>
    let start := if n%5 == 0 then "#bad" else if n%3 == 0 then "?" else "δ"
    let k := start ++ toString (a+n) ++ (if a%7 == 0 then ": suffix" else ":suffix")
    let good := validPlainFirstBool k (n%2 == 0) && noColonSpaceBool k
    countKeys n ((a*7 + if good then k.length else k.utf8ByteSize+1)%1000000007)

def bench (n : Nat) := countKeys n 3
"""),
    'sparse-sets': _case(
        'flapjack', 'sets', 'Build sparse number sets with repeated keys, then traverse in tree order.',
        24000, 272425376, r"""
open Flapjack.NumSet

def sparse (h i : Nat) :=
  let xs := (List.range (11+i%31)).map fun j =>
    ((j*j + h%807 + 13*i)%23) * (5+i%29)
  (fromList xs).foldl (fun a k => (a*11+k)%1000000007) h

def bench (n : Nat) := (List.range n).foldl sparse 3
"""),
    'manifest-scan': _case(
        'leanprof', 'parsing', 'Parse complete generated target manifests with nested comments and target attributes.',
        10600, 812548232, r"""
open Leanprof.Workload

def checkManifest (i h : Nat) :=
  let start := "lean_lib Core" ++ toString i ++ "\n/- hide /- sub -/ lean_exe miss -/\n"
  let middle := if (i+h)%3 == 0 then "lean_lib More\n" else "-- lean_lib More\n"
  let endText := "@[test_driver] lean_exe runner" ++ toString h ++ "\n"
  let t := parseLean (start ++ middle ++ endText)
  let names := t.libs.toList ++ t.exes.toList ++ t.testDriver.toList
  names.foldl (fun a s => s.toList.foldl (fun b c => (b*37+c.toNat)%1000000007) a) h

def bench (n : Nat) := (List.range n).foldl (fun h i => checkManifest i h) 15
"""),
}
