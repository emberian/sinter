/- SPDX-License-Identifier: AGPL-3.0-only -/

/-!
# Reference Lean 4 (`leanc + clang -O3 + libleanshared/mimalloc`) Benchmark (`tests/perceus_leanc_ref.lean`)

Runs the same four functional workloads and bounded tree drain as `tests/perceus_bench.c`
(`RBTree` 1,024-key 20,000-update persistent RBMap, `SymAst` depth-10 200-round algebraic AST
rewriter, `CicTerm` 5,000-derivation β-WHNF + `DefEq` typechecker, and `MiniAnf` 100-arm 1,000-round
`ANF-Perceus` pass) compiled via upstream `leanc + clang -O3` for head-to-head runtime comparison
against `Mach`'s standalone zero-C, zero-LLVM, zero-`mimalloc` native binary (`libsinter_perceus.so`).
-/

set_option autoImplicit false

inductive RBTree where
  | leaf
  | node (color : UInt64) (left : RBTree) (key val : UInt64) (right : RBTree)
  deriving Inhabited

partial def rbInsert (t : RBTree) (ik iv : UInt64) : RBTree :=
  match t with
  | .leaf => .node 1 .leaf ik iv .leaf
  | .node c l k v r =>
    if ik == k then .node c l k iv r
    else if ik < k then .node c (rbInsert l ik iv) k v r
    else .node c l k v (rbInsert r ik iv)

@[inline] def mixKey (i : UInt64) : UInt64 :=
  (i * 40503 + 12345) % 65521

partial def rbBuildLoop (rem : UInt64) (acc : RBTree) : RBTree :=
  if rem == 0 then acc
  else rbBuildLoop (rem - 1) (rbInsert acc (mixKey rem) rem)

partial def rbUpdateLoop (t : RBTree) (nk rem : UInt64) : RBTree :=
  if rem == 0 then t
  else
    let idx := (rem % nk) + 1
    rbUpdateLoop (rbInsert t (mixKey idx) (idx + 7)) nk (rem - 1)

partial def rbSum (t : RBTree) : UInt64 :=
  match t with
  | .leaf => 0
  | .node _ l _ v r => v + rbSum l + rbSum r

inductive SymAst where
  | const (n : UInt64)
  | var   (id : UInt64)
  | add   (l r : SymAst)
  | mul   (l r : SymAst)
  deriving Inhabited

partial def buildSymAst (d s : UInt64) : SymAst :=
  if d == 0 then
    if s % 2 == 0 then .var ((s % 5) + 1) else .const ((s % 7) + 1)
  else
    let dm1 := d - 1
    let l := buildSymAst dm1 (s * 2 + 1)
    let r := buildSymAst dm1 (s * 2 + 2)
    if d % 2 == 0 then .add l r else .mul l r

partial def rewriteSymAst (e : SymAst) : SymAst :=
  match e with
  | .const n => .const (n + 1)
  | .var id  => .var id
  | .add l r => .add (rewriteSymAst r) (rewriteSymAst l)
  | .mul l r => .mul (rewriteSymAst r) (rewriteSymAst l)

partial def rewriteRounds (e : SymAst) (rem : UInt64) : SymAst :=
  if rem == 0 then e else rewriteRounds (rewriteSymAst e) (rem - 1)

partial def evalSymAst (e : SymAst) (xv : UInt64) : UInt64 :=
  match e with
  | .const n => n
  | .var id  => id * xv
  | .add l r => (evalSymAst l xv + evalSymAst r xv) % 1000000007
  | .mul l r => (evalSymAst l xv * evalSymAst r xv) % 1000000007

inductive CicTerm where
  | sort (u : UInt64)
  | bvar (i : UInt64)
  | pi   (d c : CicTerm)
  | lam  (d b : CicTerm)
  | app  (f a : CicTerm)
  deriving Inhabited

partial def cicClone (t : CicTerm) : CicTerm :=
  match t with
  | .sort u  => .sort u
  | .bvar i  => .bvar i
  | .pi d c  => .pi (cicClone d) (cicClone c)
  | .lam d b => .lam (cicClone d) (cicClone b)
  | .app f a => .app (cicClone f) (cicClone a)

partial def cicSubst (dep : UInt64) (arg term : CicTerm) : CicTerm :=
  match term with
  | .sort u  => .sort u
  | .bvar i  => if i == dep then cicClone arg else if dep < i then .bvar (i - 1) else .bvar i
  | .pi d c  => .pi (cicSubst dep arg d) (cicSubst (dep + 1) arg c)
  | .lam d b => .lam (cicSubst dep arg d) (cicSubst (dep + 1) arg b)
  | .app f a => .app (cicSubst dep arg f) (cicSubst dep arg a)

partial def cicWhnf (fuel : UInt64) (t : CicTerm) : CicTerm :=
  if fuel == 0 then t
  else match t with
  | .app fn ar =>
    let f1 := fuel - 1
    match cicWhnf f1 fn with
    | .lam _ lb => cicWhnf f1 (cicSubst 0 ar lb)
    | fnW       => .app fnW ar
  | other => other

partial def cicLoop (rem acc : UInt64) : UInt64 :=
  if rem == 0 then acc
  else
    let u := rem % 16
    let idU := CicTerm.lam (.sort (u + 2)) (.lam (.bvar 0) (.bvar 0))
    let term := CicTerm.app (.app idU (.sort (u + 1))) (.sort u)
    let ok : UInt64 := match cicWhnf 12 term with | .sort u' => if u' == u then 1 else 0 | _ => 0
    cicLoop (rem - 1) (acc + ok)

inductive MiniAnf where
  | ret        (v : UInt64)
  | mkCtor     (d ar : UInt64) (b : MiniAnf)
  | reuseCtor  (t ar : UInt64) (b : MiniAnf)
  | matchReset (s ar : UInt64) (b : MiniAnf)
  | rcOp       (kv : UInt64) (b : MiniAnf)
  deriving Inhabited

partial def buildMiniAnf (n : UInt64) : MiniAnf :=
  if n == 0 then .ret 1
  else
    let ar := (n % 3) + 2
    .matchReset n ar (.mkCtor (n + 100) ar (buildMiniAnf (n - 1)))

partial def selfTryReuse (tok ar : UInt64) (e : MiniAnf) : MiniAnf :=
  match e with
  | .ret v => .ret v
  | .mkCtor d ca b => if ca == ar then .reuseCtor tok ca b else .mkCtor d ca (selfTryReuse tok ar b)
  | .reuseCtor t ra rb => .reuseCtor t ra rb
  | .matchReset s ma mb => .matchReset s ma mb
  | .rcOp kv ob => .rcOp kv (selfTryReuse tok ar ob)

partial def selfPerceusElab (e : MiniAnf) : MiniAnf :=
  match e with
  | .ret v => .ret v
  | .mkCtor d ca b => .mkCtor d ca (selfPerceusElab b)
  | .reuseCtor t ra rb => .reuseCtor t ra (selfPerceusElab rb)
  | .matchReset s ma mb =>
    let mb1 := selfPerceusElab mb
    let mb2 := selfTryReuse (s + 500) ma mb1
    .rcOp s (.matchReset s ma mb2)
  | .rcOp kv ob => .rcOp kv (selfPerceusElab ob)

partial def countSelfPerceus (e : MiniAnf) : UInt64 :=
  match e with
  | .ret _ => 0
  | .mkCtor _ _ b => countSelfPerceus b
  | .reuseCtor _ _ rb => 10 + countSelfPerceus rb
  | .matchReset _ _ mb => countSelfPerceus mb
  | .rcOp _ ob => 1 + countSelfPerceus ob

partial def selfPerceusLoop (pl rem acc : UInt64) : UInt64 :=
  if rem == 0 then acc
  else
    let sc := countSelfPerceus (selfPerceusElab (buildMiniAnf pl))
    selfPerceusLoop pl (rem - 1) (acc + sc)

@[never_extract, noinline] def blackboxU64 (x : UInt64) : IO UInt64 :=
  pure x

/- The same complete binary tree (indices 1..100000) and explicit LIFO
   schedule as the slab drain. Consuming a node releases it to Lean RC.
   Build and enqueue before timing. Each tick consumes at most 64 cells. -/
inductive DropTree where
  | leaf
  | node (l r : DropTree)
  deriving Inhabited

@[noinline] partial def buildDrops (i limit : UInt64) : DropTree :=
  if i > limit then .leaf
  else .node (buildDrops (i*2) limit) (buildDrops (i*2+1) limit)

private def pushDrop (t : DropTree) (work : List DropTree) : List DropTree :=
  match t with
  | .leaf => work
  | .node .. => t :: work

@[noinline] partial def drainTick (work : List DropTree) (left : UInt64) :
    List DropTree × UInt64 :=
  if left == 0 then (work, left) else
  match work with
  | [] => ([], left)
  | .node l r :: rest => drainTick (pushDrop r (pushDrop l rest)) (left - 1)
  | .leaf :: rest => drainTick rest left

def main (args : List String) : IO Unit := do
  let rbKeys ← blackboxU64 (args.head?.bind String.toNat? |>.getD 1024).toUInt64
  let rbUpds ← blackboxU64 20000
  let astDep ← blackboxU64 10
  let astRds ← blackboxU64 200
  let cicCnt ← blackboxU64 5000
  let prcLen ← blackboxU64 100
  let prcRds ← blackboxU64 1000

  let t0 ← IO.monoNanosNow
  let tInit := rbBuildLoop rbKeys .leaf
  let tu0 ← IO.monoNanosNow
  let tUpd := rbUpdateLoop tInit rbKeys rbUpds
  let rSum ← blackboxU64 (rbSum tUpd)
  let tu1 ← IO.monoNanosNow
  IO.println s!"[leanc -O3 RBMap] sum={rSum} update+sum_ms={(tu1 - tu0).toFloat / 1e6} total_ms={(tu1 - t0).toFloat / 1e6}"

  let a0 ← IO.monoNanosNow
  let aVal ← blackboxU64 (evalSymAst (rewriteRounds (buildSymAst astDep 1) astRds) 3)
  let a1 ← IO.monoNanosNow
  IO.println s!"[leanc -O3 SymAst] eval={aVal} ms={(a1 - a0).toFloat / 1e6}"

  let c0 ← IO.monoNanosNow
  let cVal ← blackboxU64 (cicLoop cicCnt 0)
  let c1 ← IO.monoNanosNow
  IO.println s!"[leanc -O3 MiniCIC] verified={cVal} ms={(c1 - c0).toFloat / 1e6}"

  let p0 ← IO.monoNanosNow
  let pVal ← blackboxU64 (selfPerceusLoop prcLen prcRds 0)
  let p1 ← IO.monoNanosNow
  IO.println s!"[leanc -O3 SelfPerceus] score={pVal} ms={(p1 - p0).toFloat / 1e6}"

  let count ← blackboxU64 100000
  let mut work := [buildDrops 1 count]
  let mut ticks := 0
  let mut drained : UInt64 := 0
  let d0 ← IO.monoNanosNow
  while !work.isEmpty do
    let _ ← IO.monoNanosNow
    let (rest, left) := drainTick work 64
    let _ ← IO.monoNanosNow
    if left >= 64 then throw (IO.userError "empty drain tick")
    drained := drained + (64 - left)
    ticks := ticks + 1
    work := rest
  let d1 ← IO.monoNanosNow
  if drained != count || ticks != 1563 then throw (IO.userError "wrong drain count")
  IO.println s!"[leanc -O3 DrainDrops] drained={drained} ticks={ticks} ms={(d1 - d0).toFloat / 1e6}"
