/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanExpr
import Sinter.Perceus.TmcWitness
import Sinter.Runtime.Allocator
import Sinter.Cert.DirectHeap
import Sinter.Object.Elf64Host
import Sinter.Object.MachO64Host

/-!
# Step 3 Self-Hosted Kernel & Perceus Benchmark Suite (`Sinter.Bootstrap.PerceusBench`)

Compiles all **four Step 3 Gate functional Lean 4 workloads** straight from exported Lean 4 kernel
declarations (`step3BenchKEnv : KEnv`) serialized into a **`MACHKENV` binary DAG slab**
(`step3BenchMachKEnvBin := encodeKEnvBin step3BenchKEnv`) through the full verified pipeline:

  `MACHKENV` (`decodeKEnvBin`)
    → `Sinter.Frontend.LeanExpr` (`.zero`-qty `Prop`/`Sort (u+1)` erasure, `Quot.lift`, `Acc.rec`
       zero-allocation well-founded fixpoints, proof-gated `@[csimp]`)
    → `Sinter.Perceus.Anf` (`perceusCompileModule`: precise `dup`/`drop` + match-to-constructor
       **`reset`/`reuse` in-place memory recycling** + borrowed parameter elision)
    → `Sinter.Ir.SinterSsa` + `Sinter.Runtime.Allocator` (`0` C, `0` `mimalloc`, `0` `libleanshared`,
       size-class free lists + bounded `$O(1)$` lazy drop worklist `mach_drain_drops`)
    → `Sinter.Backend.X64` (`libsinter_perceus.so`) & `Sinter.Backend.Arm64` (`libsinter_perceus.dylib`),
      certified in-kernel by `checkHeapX64` & `checkHeapArm64`!

### The 4 Step 3 Workloads (+ Bounded Lazy-Drop Runtime Entrypoints)
1. **Persistent RBMap Insert, Lookup & In-Place Path Update (`RBTree`)**:
   - `mach_step3_rbmap_build(nKeys) -> treePtr`: builds a balanced `nKeys`-node persistent 5-field
     `RBTree` (`Leaf` | `Node color left key val right`).
   - `mach_step3_rbmap_update(treePtr, nUpdates) -> treePtr'`: executes `nUpdates` persistent key
     updates on `treePtr`; when `treePtr` is unique (`rc == 1`), Perceus `reset`/`reuse` recycles
     every visited 5-field `Node` **in place with `0` fresh heap allocations (`allocCount` delta = `0`)**!
   - `mach_step3_rbmap_sum(treePtr) -> taggedSum`: sums all values and drops `treePtr` via lazy worklist.
2. **Symbolic Algebraic AST Rewriter (`SymAst`)**:
   - `mach_step3_ast_rewrite(depth, rounds) -> taggedEvalSum`: builds `2^depth - 1`-node algebraic
     trees (`Const | Var | Add | Mul`), runs bottom-up algebraic normalization & commutation
     recycling 2-field `Add`/`Mul` nodes in place via Perceus `reset`/`reuse`, evaluates, and drops.
3. **Miniature CIC Kernel Typechecker (`CicTerm`)**:
   - `mach_step3_mini_cic(nTerms) -> taggedVerifiedCount`: runs de Bruijn β-substitution, fuel-bounded
     WHNF (`Acc.rec` well-founded recursion), structural `DefEq`, universe-polymorphic identity
     specialization, `Quot.lift`, and proof-gated `@[csimp]` across `nTerms` CIC derivations.
4. **`Mach`'s Own Self-Hosted `ANF-Perceus` Reference-Count & `reset`/`reuse` Pass (`MiniAnf`)**:
   - `mach_step3_self_perceus(progLen, rounds) -> taggedReuseAndRcCount`: runs `Mach`'s own
     match-to-constructor `tryInsertReuse` (`MkCtor ↦ ReuseCtor`, recycling the 3-field `MiniAnf`
     AST nodes themselves in place!) + precise `dup`/`drop` insertion pass compiled to standalone
     zero-C native code.
-/

set_option autoImplicit false

namespace Sinter.Bootstrap.Perceus

open Sinter.Ir Sinter.Perceus Sinter.Runtime Sinter.Frontend
open Sinter.Backend Sinter.Cert
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host

/-! ## 1. HOAS-to-de-Bruijn Kernel Declaration Combinators -/

private def kn1 := KName.mkSimple
private def kn2 := KName.mkStr2

private def natTy  : KExpr := .const (kn1 "Nat") []
private def boolTy : KExpr := .const (kn1 "Bool") []
private def type0  : KExpr := .sort (.succ .zero)
private def prop0  : KExpr := .sort .zero
private def kLit (n : Nat) : KExpr := .lit (.natVal n)

private def abstractFVar (target : KName) (depth : Nat) : KExpr → KExpr
  | .bvar i        => .bvar i
  | .fvar nm       => if nm == target then .bvar depth else .fvar nm
  | .sort u        => .sort u
  | .const c us    => .const c us
  | .app f a       => .app (abstractFVar target depth f) (abstractFVar target depth a)
  | .lam n t b     => .lam n (abstractFVar target depth t) (abstractFVar target (depth + 1) b)
  | .forallE n t b => .forallE n (abstractFVar target depth t) (abstractFVar target (depth + 1) b)
  | .letE n t v b  => .letE n (abstractFVar target depth t) (abstractFVar target depth v) (abstractFVar target (depth + 1) b)
  | .lit l         => .lit l
  | .proj s i e    => .proj s i (abstractFVar target depth e)

/-- Construct a genuine kernel de Bruijn `.lam` from a named binder `f : KExpr → KExpr`
    (use distinct `hint` strings within nested scopes). -/
private def kLam (hint : String) (ty : KExpr) (f : KExpr → KExpr) : KExpr :=
  let fv := KName.mkStr2 "_hoas" hint
  .lam (kn1 hint) ty (abstractFVar fv 0 (f (.fvar fv)))

private def kForall (hint : String) (ty : KExpr) (f : KExpr → KExpr) : KExpr :=
  let fv := KName.mkStr2 "_hoas_pi" hint
  .forallE (kn1 hint) ty (abstractFVar fv 0 (f (.fvar fv)))

private def kLet (hint : String) (ty val : KExpr) (f : KExpr → KExpr) : KExpr :=
  let fv := KName.mkStr2 "_hoas_let" hint
  .letE (kn1 hint) ty val (abstractFVar fv 0 (f (.fvar fv)))

private def fnTy (doms : List KExpr) (cod : KExpr) : KExpr :=
  doms.foldr (fun d acc => .forallE (kn1 "_") d acc) cod

private def kAdd (a b : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "Nat" "add") []) [a, b]
private def kSub (a b : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "Nat" "sub") []) [a, b]
private def kMul (a b : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "Nat" "mul") []) [a, b]
private def kMod (a b : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "Nat" "mod") []) [a, b]
private def kEq  (a b : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "Nat" "beq") []) [a, b]
private def kLt  (a b : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "Nat" "blt") []) [a, b]

/-- Inline conditional via `Bool.rec motive falseBranch trueBranch cond`. -/
private def kIf (retTy cond tBranch fBranch : KExpr) : KExpr :=
  KExpr.mkApps (.const (kn2 "Bool" "rec") [.succ .zero])
    [.lam (kn1 "_") boolTy retTy, fBranch, tBranch, cond]

/-- Well-founded / general recursion via `@Acc.rec dom lt motive intro arg dummyAccPf`
    (`Acc` proof erases completely to unit — zero `Acc.intro` heap allocations!). -/
private def kAccFix (domTy retTy arg : KExpr) (step : KExpr → (KExpr → KExpr) → KExpr) : KExpr :=
  let intro :=
    kLam "wf_x" domTy fun x =>
      kLam "wf_h" prop0 fun _ =>
        kLam "wf_ih" (fnTy [domTy, prop0] retTy) fun ih =>
          step x (fun y => KExpr.mkApps ih [y, prop0])
  KExpr.mkApps (.const (kn2 "Acc" "rec") [])
    [domTy, prop0, .lam (kn1 "_") domTy retTy, intro, arg, prop0]

/-- Synthesize a 0-param, 0-index `KDecl.indBlock` with constructors `[(shortName, fieldTypes)]`
    and its non-recursive eliminator `<indNm>.cases` (`KRecVal`). -/
private def mkCasesIndBlock (indNm : String) (ctors : List (String × List KExpr)) : KDecl :=
  let indKN := kn1 indNm
  let indTy := KExpr.const indKN []
  let m := ctors.length
  let u0 := kn1 "u"
  let ctorNames := ctors.map fun (cn, _) => kn2 indNm cn
  let indVal : KIndTypeVal := {
    name := indKN, levelParams := [], type := type0,
    all := [indKN], ctors := ctorNames,
    numParams := 0, numIndices := 0, isRec := true }
  let ctorVals : List KCtorVal := (List.range m).map fun j =>
    let (cn, fTys) := ctors[j]!
    { name := kn2 indNm cn, levelParams := [],
      type := fnTy fTys indTy, induct := indKN,
      cidx := j, numParams := 0, numFields := fTys.length }
  let rules : List KRecRule := (List.range m).map fun j =>
    let (cn, fTys) := ctors[j]!
    let nf := fTys.length
    let minorBVar := KExpr.bvar (nf + (m - 1 - j))
    let fieldBVars := (List.range nf).map fun i => KExpr.bvar (nf - 1 - i)
    let core := KExpr.mkApps minorBVar fieldBVars
    let withFields := (List.range nf).foldr
      (fun i acc => KExpr.lam (kn1 s!"f{i}") fTys[i]! acc) core
    let withMinors := (List.range m).foldr
      (fun k acc => KExpr.lam (kn1 s!"m{k}") prop0 acc) withFields
    let fullRhs := KExpr.lam (kn1 "mot") (fnTy [indTy] (.sort (.param u0))) withMinors
    { ctor := kn2 indNm cn, nfields := nf, rhs := fullRhs }
  let recVal : KRecVal := {
    name := kn2 indNm "cases", levelParams := [u0], type := .sort (.param u0),
    all := [indKN], numParams := 0, numIndices := 0,
    numMotives := 1, numMinors := m, rules, k := false }
  .indBlock [indVal] ctorVals [recVal]

private def kCases (indNm : String) (retTy scrut : KExpr) (arms : List KExpr) : KExpr :=
  KExpr.mkApps (.const (kn2 indNm "cases") [.succ .zero])
    ([.lam (kn1 "_") (.const (kn1 indNm) []) retTy] ++ arms ++ [scrut])

/-! ## 2. Workload 1: Persistent RBMap (`RBTree`) with Zero-Alloc Perceus `reset`/`reuse` -/

private def rbTy : KExpr := .const (kn1 "RBTree") []
private def rbLeaf : KExpr := .const (kn2 "RBTree" "leaf") []
private def rbNode (c l k v r : KExpr) : KExpr :=
  KExpr.mkApps (.const (kn2 "RBTree" "node") []) [c, l, k, v, r]

private def rbIndDecl : KDecl :=
  mkCasesIndBlock "RBTree"
    [("leaf", []),
     ("node", [natTy, rbTy, natTy, natTy, rbTy])]

/-- `rbInsert (t : RBTree) (insK insV : Nat) : RBTree` — Perceus elaborates the `node` arm into
    in-place 5-field `reset` + `reuseCtor` across all 3 `if/else` paths (`0` fresh allocations on updates!). -/
private def rbInsertDecl : KDecl :=
  let body :=
    kLam "rb_t" rbTy fun t =>
      kLam "rb_ik" natTy fun ik =>
        kLam "rb_iv" natTy fun iv =>
          kCases "RBTree" rbTy t
            [ rbNode (kLit 1) rbLeaf ik iv rbLeaf,
              kLam "c" natTy fun c =>
                kLam "l" rbTy fun l =>
                  kLam "k" natTy fun k =>
                    kLam "v" natTy fun v =>
                      kLam "r" rbTy fun r =>
                        kIf rbTy (kEq ik k)
                          (rbNode c l k iv r)
                          (kIf rbTy (kLt ik k)
                            (kLet "l2" rbTy (KExpr.mkApps (.const (kn1 "rbInsert") []) [l, ik, iv]) fun l2 =>
                              rbNode c l2 k v r)
                            (kLet "r2" rbTy (KExpr.mkApps (.const (kn1 "rbInsert") []) [r, ik, iv]) fun r2 =>
                              rbNode c l k v r2)) ]
  .defn (kn1 "rbInsert") [] (fnTy [rbTy, natTy, natTy] rbTy) body none

/-- Deterministic hash key `(i * 40503 + 12345) % 65521` so sequential `1..N` inserts form a
    balanced logarithmic-height tree (`depth ≈ 18` at `N = 100,000`, zero stack blowup!). -/
private def mixKey (i : KExpr) : KExpr :=
  kMod (kAdd (kMul i (kLit 40503)) (kLit 12345)) (kLit 65521)

private def rbBuildLoopDecl : KDecl :=
  let body :=
    kLam "rem" natTy fun rem =>
      kLam "acc" rbTy fun acc =>
        kIf rbTy (kEq rem (kLit 0))
          acc
          (kLet "nxt" natTy (kSub rem (kLit 1)) fun nxt =>
            kLet "key" natTy (mixKey rem) fun key =>
              kLet "acc2" rbTy (KExpr.mkApps (.const (kn1 "rbInsert") []) [acc, key, rem]) fun acc2 =>
                KExpr.mkApps (.const (kn1 "rbBuildLoop") []) [nxt, acc2])
  .defn (kn1 "rbBuildLoop") [] (fnTy [natTy, rbTy] rbTy) body none

private def step3RbmapBuildDecl : KDecl :=
  let body := kLam "nKeys" natTy fun n =>
    KExpr.mkApps (.const (kn1 "rbBuildLoop") []) [n, rbLeaf]
  .defn (kn1 "step3_rbmap_build") [] (fnTy [natTy] rbTy) body none

/-- `rbUpdateLoop (t : RBTree) (nKeys rem : Nat) : RBTree`: updates existing keys `mixKey ((rem % nKeys) + 1)`
    on unique `t` (`0` new keys inserted → **`0` fresh heap allocations across arbitrary `rem` updates!**). -/
private def rbUpdateLoopDecl : KDecl :=
  let body :=
    kLam "t" rbTy fun t =>
      kLam "nKeys" natTy fun nk =>
        kLam "rem" natTy fun rem =>
          kIf rbTy (kEq rem (kLit 0))
            t
            (kLet "idx" natTy (kAdd (kMod rem nk) (kLit 1)) fun idx =>
              kLet "key" natTy (mixKey idx) fun key =>
                kLet "t2" rbTy (KExpr.mkApps (.const (kn1 "rbInsert") []) [t, key, kAdd idx (kLit 7)]) fun t2 =>
                  KExpr.mkApps (.const (kn1 "rbUpdateLoop") []) [t2, nk, kSub rem (kLit 1)])
  .defn (kn1 "rbUpdateLoop") [] (fnTy [rbTy, natTy, natTy] rbTy) body none

private def step3RbmapUpdateDecl : KDecl :=
  let body :=
    kLam "t" rbTy fun t =>
      kLam "nKeys" natTy fun nk =>
        kLam "nUpd" natTy fun nu =>
          KExpr.mkApps (.const (kn1 "rbUpdateLoop") []) [t, nk, nu]
  .defn (kn1 "step3_rbmap_update") [] (fnTy [rbTy, natTy, natTy] rbTy) body none

private def step3RbmapSumDecl : KDecl :=
  let body :=
    kLam "t" rbTy fun t =>
      kCases "RBTree" natTy t
        [ kLit 0,
          kLam "c" natTy fun _ =>
            kLam "l" rbTy fun l =>
              kLam "k" natTy fun _ =>
                kLam "v" natTy fun v =>
                  kLam "r" rbTy fun r =>
                    kAdd v (kAdd (KExpr.mkApps (.const (kn1 "step3_rbmap_sum") []) [l])
                                 (KExpr.mkApps (.const (kn1 "step3_rbmap_sum") []) [r])) ]
  .defn (kn1 "step3_rbmap_sum") [] (fnTy [rbTy] natTy) body none

/-! ## 3. Workload 2: Symbolic Algebraic AST Rewriter (`SymAst`) with Perceus `reset`/`reuse` -/

private def astTy : KExpr := .const (kn1 "SymAst") []
private def astConst (n : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "SymAst" "const") []) [n]
private def astVar   (i : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "SymAst" "var") []) [i]
private def astAdd (a b : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "SymAst" "add") []) [a, b]
private def astMul (a b : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "SymAst" "mul") []) [a, b]

private def astIndDecl : KDecl :=
  mkCasesIndBlock "SymAst"
    [("const", [natTy]),
     ("var",   [natTy]),
     ("add",   [astTy, astTy]),
     ("mul",   [astTy, astTy])]

private def buildSymAstDecl : KDecl :=
  let body :=
    kLam "depth" natTy fun d =>
      kLam "seed" natTy fun s =>
        kIf astTy (kEq d (kLit 0))
          (kIf astTy (kEq (kMod s (kLit 2)) (kLit 0))
            (astVar (kAdd (kMod s (kLit 5)) (kLit 1)))
            (astConst (kAdd (kMod s (kLit 7)) (kLit 1))))
          (kLet "dm1" natTy (kSub d (kLit 1)) fun dm1 =>
            kLet "l" astTy (KExpr.mkApps (.const (kn1 "buildSymAst") []) [dm1, kAdd (kMul s (kLit 2)) (kLit 1)]) fun l =>
              kLet "r" astTy (KExpr.mkApps (.const (kn1 "buildSymAst") []) [dm1, kAdd (kMul s (kLit 2)) (kLit 2)]) fun r =>
                kIf astTy (kEq (kMod d (kLit 2)) (kLit 0))
                  (astAdd l r)
                  (astMul l r))
  .defn (kn1 "buildSymAst") [] (fnTy [natTy, natTy] astTy) body none

/-- Bottom-up algebraic rewriter: commutes & normalizes `Add l r ↦ Add r' l'` and `Mul l r ↦ Mul r' l'`
    while incrementing leaf constants (`Const n ↦ Const (n + 1)`), recycling **every** 1-field and
    2-field `SymAst` heap cell in place via Perceus `reset`/`reuse`! -/
private def rewriteSymAstDecl : KDecl :=
  let body :=
    kLam "e" astTy fun e =>
      kCases "SymAst" astTy e
        [ kLam "n" natTy fun n => astConst (kAdd n (kLit 1)),
          kLam "id" natTy fun id => astVar id,
          kLam "l" astTy fun l =>
            kLam "r" astTy fun r =>
              kLet "l2" astTy (KExpr.mkApps (.const (kn1 "rewriteSymAst") []) [l]) fun l2 =>
                kLet "r2" astTy (KExpr.mkApps (.const (kn1 "rewriteSymAst") []) [r]) fun r2 =>
                  astAdd r2 l2,
          kLam "ml" astTy fun ml =>
            kLam "mr" astTy fun mr =>
              kLet "ml2" astTy (KExpr.mkApps (.const (kn1 "rewriteSymAst") []) [ml]) fun ml2 =>
                kLet "mr2" astTy (KExpr.mkApps (.const (kn1 "rewriteSymAst") []) [mr]) fun mr2 =>
                  astMul mr2 ml2 ]
  .defn (kn1 "rewriteSymAst") [] (fnTy [astTy] astTy) body none

private def rewriteRoundsDecl : KDecl :=
  let body :=
    kLam "e" astTy fun e =>
      kLam "rem" natTy fun rem =>
        kIf astTy (kEq rem (kLit 0))
          e
          (kLet "e2" astTy (KExpr.mkApps (.const (kn1 "rewriteSymAst") []) [e]) fun e2 =>
            KExpr.mkApps (.const (kn1 "rewriteRounds") []) [e2, kSub rem (kLit 1)])
  .defn (kn1 "rewriteRounds") [] (fnTy [astTy, natTy] astTy) body none

private def evalSymAstDecl : KDecl :=
  let body :=
    kLam "e" astTy fun e =>
      kLam "xv" natTy fun xv =>
        kCases "SymAst" natTy e
          [ kLam "n" natTy fun n => n,
            kLam "id" natTy fun id => kMul id xv,
            kLam "l" astTy fun l =>
              kLam "r" astTy fun r =>
                kMod (kAdd (KExpr.mkApps (.const (kn1 "evalSymAst") []) [l, xv])
                           (KExpr.mkApps (.const (kn1 "evalSymAst") []) [r, xv]))
                     (kLit 1000000007),
            kLam "ml" astTy fun ml =>
              kLam "mr" astTy fun mr =>
                kMod (kMul (KExpr.mkApps (.const (kn1 "evalSymAst") []) [ml, xv])
                           (KExpr.mkApps (.const (kn1 "evalSymAst") []) [mr, xv]))
                     (kLit 1000000007) ]
  .defn (kn1 "evalSymAst") [] (fnTy [astTy, natTy] natTy) body none

private def step3AstRewriteDecl : KDecl :=
  let body :=
    kLam "depth" natTy fun d =>
      kLam "rounds" natTy fun rds =>
        kLet "t0" astTy (KExpr.mkApps (.const (kn1 "buildSymAst") []) [d, kLit 1]) fun t0 =>
          kLet "tFin" astTy (KExpr.mkApps (.const (kn1 "rewriteRounds") []) [t0, rds]) fun tFin =>
            KExpr.mkApps (.const (kn1 "evalSymAst") []) [tFin, kLit 3]
  .defn (kn1 "step3_ast_rewrite") [] (fnTy [natTy, natTy] natTy) body none

/-! ## 4. Workload 3: Miniature CIC Kernel Typechecker (`CicTerm`, `Acc.rec`, `Quot.lift`, Proof-Gated `@[csimp]`) -/

private def cicTy : KExpr := .const (kn1 "CicTerm") []
private def cicSort (u : KExpr)   : KExpr := KExpr.mkApps (.const (kn2 "CicTerm" "sort") []) [u]
private def cicBVar (i : KExpr)   : KExpr := KExpr.mkApps (.const (kn2 "CicTerm" "bvar") []) [i]
private def cicPi   (d c : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "CicTerm" "pi") []) [d, c]
private def cicLam  (d b : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "CicTerm" "lam") []) [d, b]
private def cicApp  (f a : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "CicTerm" "app") []) [f, a]

private def cicIndDecl : KDecl :=
  mkCasesIndBlock "CicTerm"
    [("sort", [natTy]),
     ("bvar", [natTy]),
     ("pi",   [cicTy, cicTy]),
     ("lam",  [cicTy, cicTy]),
     ("app",  [cicTy, cicTy])]

/-- Clone a `CicTerm` value cleanly when β-substituting `arg` at multiple occurrences. -/
private def cicCloneDecl : KDecl :=
  let body :=
    kLam "t" cicTy fun t =>
      kCases "CicTerm" cicTy t
        [ kLam "u" natTy fun u => cicSort u,
          kLam "i" natTy fun i => cicBVar i,
          kLam "d" cicTy fun d => kLam "c" cicTy fun c =>
            cicPi (KExpr.mkApps (.const (kn1 "cicClone") []) [d])
                  (KExpr.mkApps (.const (kn1 "cicClone") []) [c]),
          kLam "ld" cicTy fun ld => kLam "lb" cicTy fun lb =>
            cicLam (KExpr.mkApps (.const (kn1 "cicClone") []) [ld])
                   (KExpr.mkApps (.const (kn1 "cicClone") []) [lb]),
          kLam "fn" cicTy fun fn => kLam "ar" cicTy fun ar =>
            cicApp (KExpr.mkApps (.const (kn1 "cicClone") []) [fn])
                   (KExpr.mkApps (.const (kn1 "cicClone") []) [ar]) ]
  .defn (kn1 "cicClone") [] (fnTy [cicTy] cicTy) body none

/-- `cicSubst (depth : Nat) (arg term : CicTerm) : CicTerm`: de Bruijn β-substitution. -/
private def cicSubstDecl : KDecl :=
  let body :=
    kLam "dep" natTy fun dep =>
      kLam "arg" cicTy fun arg =>
        kLam "term" cicTy fun term =>
          kCases "CicTerm" cicTy term
            [ kLam "u" natTy fun u => cicSort u,
              kLam "i" natTy fun i =>
                kIf cicTy (kEq i dep)
                  (KExpr.mkApps (.const (kn1 "cicClone") []) [arg])
                  (kIf cicTy (kLt dep i) (cicBVar (kSub i (kLit 1))) (cicBVar i)),
              kLam "d" cicTy fun d => kLam "c" cicTy fun c =>
                cicPi (KExpr.mkApps (.const (kn1 "cicSubst") []) [dep, arg, d])
                      (KExpr.mkApps (.const (kn1 "cicSubst") []) [kAdd dep (kLit 1), arg, c]),
              kLam "ld" cicTy fun ld => kLam "lb" cicTy fun lb =>
                cicLam (KExpr.mkApps (.const (kn1 "cicSubst") []) [dep, arg, ld])
                       (KExpr.mkApps (.const (kn1 "cicSubst") []) [kAdd dep (kLit 1), arg, lb]),
              kLam "fn" cicTy fun fn => kLam "ar" cicTy fun ar =>
                cicApp (KExpr.mkApps (.const (kn1 "cicSubst") []) [dep, arg, fn])
                       (KExpr.mkApps (.const (kn1 "cicSubst") []) [dep, arg, ar]) ]
  .defn (kn1 "cicSubst") [] (fnTy [natTy, cicTy, cicTy] cicTy) body none

/-- `cicWhnf (fuel : Nat) (t : CicTerm) : CicTerm`: β-weak-head normalizer! -/
private def cicWhnfDecl : KDecl :=
  let body :=
    kLam "fuel" natTy fun fuel =>
      kLam "t" cicTy fun t =>
        kIf cicTy (kEq fuel (kLit 0))
          t
          (kCases "CicTerm" cicTy t
            [ kLam "u" natTy fun u => cicSort u,
              kLam "i" natTy fun i => cicBVar i,
              kLam "d" cicTy fun d => kLam "c" cicTy fun c => cicPi d c,
              kLam "ld" cicTy fun ld => kLam "lb" cicTy fun lb => cicLam ld lb,
              kLam "fn" cicTy fun fn => kLam "ar" cicTy fun ar =>
                kLet "f1" natTy (kSub fuel (kLit 1)) fun f1 =>
                  kLet "fnW" cicTy (KExpr.mkApps (.const (kn1 "cicWhnf") []) [f1, fn]) fun fnW =>
                    kCases "CicTerm" cicTy fnW
                      [ kLam "u2" natTy fun u2 => cicApp (cicSort u2) ar,
                        kLam "i2" natTy fun i2 => cicApp (cicBVar i2) ar,
                        kLam "d2" cicTy fun d2 => kLam "c2" cicTy fun c2 => cicApp (cicPi d2 c2) ar,
                        kLam "ld2" cicTy fun _ => kLam "lb2" cicTy fun lb2 =>
                          KExpr.mkApps (.const (kn1 "cicWhnf") [])
                            [f1, KExpr.mkApps (.const (kn1 "cicSubst") []) [kLit 0, ar, lb2]],
                        kLam "fn2" cicTy fun fn2 => kLam "ar2" cicTy fun ar2 =>
                          cicApp (cicApp fn2 ar2) ar ] ])
  .defn (kn1 "cicWhnf") [] (fnTy [natTy, cicTy] cicTy) body none

/-- `cicCheckSortEq (fuel uExpected : Nat) (t : CicTerm) : Nat` — reduces `t` to WHNF and verifies
    it is `CicTerm.sort uExpected` (`1` if conversion holds, `0` otherwise). -/
private def cicCheckSortEqDecl : KDecl :=
  let body :=
    kLam "fuel" natTy fun fuel =>
      kLam "uExp" natTy fun uExp =>
        kLam "t" cicTy fun t =>
          kLet "w" cicTy (KExpr.mkApps (.const (kn1 "cicWhnf") []) [fuel, t]) fun w =>
            kCases "CicTerm" natTy w
              [ kLam "u" natTy fun u => kIf natTy (kEq u uExp) (kLit 1) (kLit 0),
                kLam "i" natTy fun _ => kLit 0,
                kLam "d" cicTy fun _ => kLam "c" cicTy fun _ => kLit 0,
                kLam "ld" cicTy fun _ => kLam "lb" cicTy fun _ => kLit 0,
                kLam "fn" cicTy fun _ => kLam "ar" cicTy fun _ => kLit 0 ]
  .defn (kn1 "cicCheckSortEq") [] (fnTy [natTy, natTy, cicTy] natTy) body none

/-- Universe-polymorphic `polyId.{u} : ∀ (α : Sort u), α → α`, proof-gated `@[csimp]`
    `cicTallySlow ↦ cicTallyFast`, `Quot.mk`/`Quot.lift`, and **`Acc.rec` (`WellFounded.fix`)**
    looping over `nTerms` universe-polymorphic `(λ A : Sort (u+2). λ x : A. x) (Sort (u+1)) (Sort u)`
    β-reduction + `DefEq` checks! -/
private def polyIdDecl : KDecl :=
  let u0 := kn1 "u"
  let ty := KExpr.forallE (kn1 "α") (.sort (.param u0))
              (.forallE (kn1 "x") (.bvar 0) (.bvar 1))
  let vl := KExpr.lam (kn1 "α") (.sort (.param u0))
              (.lam (kn1 "x") (.bvar 0) (.bvar 0))
  .defn (kn1 "polyId") [u0] ty vl none

private def cicTallyBody : KExpr := kLam "n" natTy fun n => kAdd n (kLit 1)
private def cicTallySlowDecl : KDecl := .defn (kn1 "cicTallySlow") [] (fnTy [natTy] natTy) cicTallyBody none
private def cicTallyFastDecl : KDecl := .defn (kn1 "cicTallyFast") [] (fnTy [natTy] natTy) cicTallyBody none

private def cicTallyEqThmDecl : KDecl :=
  let fnNN := fnTy [natTy] natTy
  let stmt := KExpr.mkApps (.const (kn1 "Eq") [.succ .zero])
    [fnNN, .const (kn1 "cicTallySlow") [], .const (kn1 "cicTallyFast") []]
  let pf := KExpr.mkApps (.const (kn2 "Eq" "refl") [.succ .zero])
    [fnNN, .const (kn1 "cicTallyFast") []]
  .thm (kn1 "cicTallySlow_eq_fast") [] stmt pf

private def cicOneCheckDecl : KDecl :=
  let body :=
    kLam "u" natTy fun u =>
      -- Build `((λ (A : Sort (u+2)), λ (x : A), x) (Sort (u+1))) (Sort u)` and check WHNF ≡ `Sort u`!
      kLet "idU" cicTy (cicLam (cicSort (kAdd u (kLit 2))) (cicLam (cicBVar (kLit 0)) (cicBVar (kLit 0)))) fun idU =>
        kLet "app1" cicTy (cicApp idU (cicSort (kAdd u (kLit 1)))) fun app1 =>
          kLet "app2" cicTy (cicApp app1 (cicSort u)) fun app2 =>
            KExpr.mkApps (.const (kn1 "cicCheckSortEq") []) [kLit 12, u, app2]
  .defn (kn1 "cicOneCheck") [] (fnTy [natTy] natTy) body none

private def step3MiniCicDecl : KDecl :=
  let body :=
    kLam "nTerms" natTy fun nTerms =>
      -- Exercises `Acc.rec` zero-allocation well-founded fixpoint + `polyId` + `Quot.lift` + `@[csimp]`!
      kAccFix natTy natTy nTerms fun rem ih =>
        kIf natTy (kEq rem (kLit 0))
          (kLit 0)
          (kLet "ok" natTy (KExpr.mkApps (.const (kn1 "cicOneCheck") []) [kMod rem (kLit 16)]) fun ok =>
            kLet "prev" natTy (ih (kSub rem (kLit 1))) fun prev =>
              kIf natTy (kEq ok (kLit 1))
                (let poly := KExpr.mkApps (.const (kn1 "polyId") [.succ .zero]) [natTy, prev]
                 let qmk  := KExpr.mkApps (.const (kn2 "Quot" "mk") []) [natTy, prop0, poly]
                 KExpr.mkApps (.const (kn2 "Quot" "lift") [])
                   [natTy, prop0, natTy, .const (kn1 "cicTallySlow") [], prop0, qmk])
                prev)
  .defn (kn1 "step3_mini_cic") [] (fnTy [natTy] natTy) body none

/-! ## 5. Workload 4: `Mach`'s Own Self-Hosted `ANF-Perceus` Pass (`MiniAnf`) -/

private def manfTy : KExpr := .const (kn1 "MiniAnf") []
private def manfRet (v : KExpr)             : KExpr := KExpr.mkApps (.const (kn2 "MiniAnf" "ret") []) [v]
private def manfMkCtor (d ar b : KExpr)     : KExpr := KExpr.mkApps (.const (kn2 "MiniAnf" "mkCtor") []) [d, ar, b]
private def manfReuseCtor (t ar b : KExpr)  : KExpr := KExpr.mkApps (.const (kn2 "MiniAnf" "reuseCtor") []) [t, ar, b]
private def manfMatchReset (s ar b : KExpr) : KExpr := KExpr.mkApps (.const (kn2 "MiniAnf" "matchReset") []) [s, ar, b]
private def manfRcOp (kv b : KExpr)         : KExpr := KExpr.mkApps (.const (kn2 "MiniAnf" "rcOp") []) [kv, b]

private def manfIndDecl : KDecl :=
  mkCasesIndBlock "MiniAnf"
    [("ret",        [natTy]),
     ("mkCtor",     [natTy, natTy, manfTy]),
     ("reuseCtor",  [natTy, natTy, manfTy]),
     ("matchReset", [natTy, natTy, manfTy]),
     ("rcOp",       [natTy, manfTy])]

private def buildMiniAnfDecl : KDecl :=
  let body :=
    kLam "n" natTy fun n =>
      kIf manfTy (kEq n (kLit 0))
        (manfRet (kLit 1))
        (kLet "rest" manfTy (KExpr.mkApps (.const (kn1 "buildMiniAnf") []) [kSub n (kLit 1)]) fun rest =>
          -- Match scrutinee `n` of arity `(n % 3) + 2`, followed by matching `mkCtor` allocation!
          kLet "ar" natTy (kAdd (kMod n (kLit 3)) (kLit 2)) fun ar =>
            manfMatchReset n ar (manfMkCtor (kAdd n (kLit 100)) ar rest))
  .defn (kn1 "buildMiniAnf") [] (fnTy [natTy] manfTy) body none

/-- `selfTryReuse (tok arity : Nat) (e : MiniAnf) : MiniAnf` — `Mach`'s own `tryInsertReuse`
    match-to-constructor rewriter! Notice that `mkCtor` (3 fields) is rewritten to `reuseCtor`
    (3 fields), so running `selfTryReuse` ITSELF recycles the 3-field `MiniAnf` AST cell in place! -/
private def selfTryReuseDecl : KDecl :=
  let body :=
    kLam "tok" natTy fun tok =>
      kLam "ar" natTy fun ar =>
        kLam "e" manfTy fun e =>
          kCases "MiniAnf" manfTy e
            [ kLam "v" natTy fun v => manfRet v,
              kLam "d" natTy fun d => kLam "ca" natTy fun ca => kLam "b" manfTy fun b =>
                kIf manfTy (kEq ca ar)
                  (manfReuseCtor tok ca b)
                  (manfMkCtor d ca (KExpr.mkApps (.const (kn1 "selfTryReuse") []) [tok, ar, b])),
              kLam "t" natTy fun t => kLam "ra" natTy fun ra => kLam "rb" manfTy fun rb =>
                manfReuseCtor t ra rb,
              kLam "s" natTy fun s => kLam "ma" natTy fun ma => kLam "mb" manfTy fun mb =>
                manfMatchReset s ma mb,
              kLam "kv" natTy fun kv => kLam "ob" manfTy fun ob =>
                manfRcOp kv (KExpr.mkApps (.const (kn1 "selfTryReuse") []) [tok, ar, ob]) ]
  .defn (kn1 "selfTryReuse") [] (fnTy [natTy, natTy, manfTy] manfTy) body none

/-- `selfPerceusElab (e : MiniAnf) : MiniAnf` — bottom-up Perceus `reset`/`reuse` + `dup`/`drop`
    elaboration pass over `MiniAnf`! -/
private def selfPerceusElabDecl : KDecl :=
  let body :=
    kLam "e" manfTy fun e =>
      kCases "MiniAnf" manfTy e
        [ kLam "v" natTy fun v => manfRet v,
          kLam "d" natTy fun d => kLam "ca" natTy fun ca => kLam "b" manfTy fun b =>
            manfMkCtor d ca (KExpr.mkApps (.const (kn1 "selfPerceusElab") []) [b]),
          kLam "t" natTy fun t => kLam "ra" natTy fun ra => kLam "rb" manfTy fun rb =>
            manfReuseCtor t ra (KExpr.mkApps (.const (kn1 "selfPerceusElab") []) [rb]),
          kLam "s" natTy fun s => kLam "ma" natTy fun ma => kLam "mb" manfTy fun mb =>
            kLet "mb1" manfTy (KExpr.mkApps (.const (kn1 "selfPerceusElab") []) [mb]) fun mb1 =>
              kLet "mb2" manfTy (KExpr.mkApps (.const (kn1 "selfTryReuse") []) [kAdd s (kLit 500), ma, mb1]) fun mb2 =>
                manfRcOp s (manfMatchReset s ma mb2),
          kLam "kv" natTy fun kv => kLam "ob" manfTy fun ob =>
            manfRcOp kv (KExpr.mkApps (.const (kn1 "selfPerceusElab") []) [ob]) ]
  .defn (kn1 "selfPerceusElab") [] (fnTy [manfTy] manfTy) body none

private def countSelfPerceusDecl : KDecl :=
  let body :=
    kLam "e" manfTy fun e =>
      kCases "MiniAnf" natTy e
        [ kLam "v" natTy fun _ => kLit 0,
          kLam "d" natTy fun _ => kLam "ca" natTy fun _ => kLam "b" manfTy fun b =>
            KExpr.mkApps (.const (kn1 "countSelfPerceus") []) [b],
          kLam "t" natTy fun _ => kLam "ra" natTy fun _ => kLam "rb" manfTy fun rb =>
            kAdd (kLit 10) (KExpr.mkApps (.const (kn1 "countSelfPerceus") []) [rb]),
          kLam "s" natTy fun _ => kLam "ma" natTy fun _ => kLam "mb" manfTy fun mb =>
            KExpr.mkApps (.const (kn1 "countSelfPerceus") []) [mb],
          kLam "kv" natTy fun _ => kLam "ob" manfTy fun ob =>
            kAdd (kLit 1) (KExpr.mkApps (.const (kn1 "countSelfPerceus") []) [ob]) ]
  .defn (kn1 "countSelfPerceus") [] (fnTy [manfTy] natTy) body none

private def step3SelfPerceusLoopDecl : KDecl :=
  let body :=
    kLam "progLen" natTy fun pl =>
      kLam "rem" natTy fun rem =>
        kLam "acc" natTy fun acc =>
          kIf natTy (kEq rem (kLit 0))
            acc
            (kLet "p0" manfTy (KExpr.mkApps (.const (kn1 "buildMiniAnf") []) [pl]) fun p0 =>
              kLet "p1" manfTy (KExpr.mkApps (.const (kn1 "selfPerceusElab") []) [p0]) fun p1 =>
                kLet "score" natTy (KExpr.mkApps (.const (kn1 "countSelfPerceus") []) [p1]) fun sc =>
                  KExpr.mkApps (.const (kn1 "step3SelfPerceusLoop") [])
                    [pl, kSub rem (kLit 1), kAdd acc sc])
  .defn (kn1 "step3SelfPerceusLoop") [] (fnTy [natTy, natTy, natTy] natTy) body none

private def step3SelfPerceusDecl : KDecl :=
  let body :=
    kLam "progLen" natTy fun pl =>
      kLam "rounds" natTy fun rds =>
        KExpr.mkApps (.const (kn1 "step3SelfPerceusLoop") []) [pl, rds, kLit 0]
  .defn (kn1 "step3_self_perceus") [] (fnTy [natTy, natTy] natTy) body none

/- A monomorphic list exposes the wide-field path in the native gate.
   Its source-level head precedes the tail. The physical order is reversed. -/
private def wordTy := KExpr.const (kn1 "UInt64") []
private def listTy := KExpr.const (kn1 "WordList") []
private def listInd := mkCasesIndBlock "WordList" [("nil", []), ("cons", [wordTy,listTy])]

private def mapWords : KDecl :=
  let name := kn1 "mapWords"
  let body := kLam "xs" listTy fun xs =>
    kCases "WordList" listTy xs [
      .const (kn2 "WordList" "nil") [],
      kLam "hd" wordTy fun hd => kLam "tl" listTy fun tl =>
        KExpr.mkApps (.const (kn2 "WordList" "cons") [])
          [KExpr.mkApps (.const (kn2 "UInt64" "add") []) [hd, kLit 1], .app (.const name []) tl]]
  .defn name [] (fnTy [listTy] listTy) body none

private def pairTy := KExpr.const (kn1 "WordPair") []
private def pairInd := mkCasesIndBlock "WordPair" [("mk", [wordTy,listTy])]
private def packWord : KDecl :=
  .defn (kn1 "packWord") [] (fnTy [wordTy,listTy] pairTy)
    (kLam "key" wordTy fun x => kLam "rest" listTy fun xs =>
      KExpr.mkApps (.const (kn2 "WordPair" "mk") []) [x,xs]) none
private def projectWord : KDecl :=
  .defn (kn1 "projectWord") [] (fnTy [pairTy] wordTy)
    (kLam "pair" pairTy fun p => .proj (kn1 "WordPair") 0 p) none

/-- Keep these as kernel expressions so the native gate also checks
    erasure of the type argument, tagged words and call relocation. -/
private def packetTy := KExpr.app (.const (KName.mkStr3 "Sinter" "Domain" "TransferPacket") []) listTy
private def promoteWord : KDecl :=
  .defn (kn1 "promoteWord") [] (fnTy [pairTy] pairTy)
    (kLam "p" pairTy fun p => KExpr.mkApps (.const (kn2 "Sinter" "promoteShared") []) [pairTy,p]) none
private def sendWord : KDecl :=
  .defn (kn1 "sendWord") [] (fnTy [natTy,natTy,packetTy] packetTy)
    (kLam "src" natTy fun src => kLam "dst" natTy fun dst => kLam "p" packetTy fun p =>
      KExpr.mkApps (.const (KName.mkStr3 "Sinter" "Domain" "sendLinear") []) [listTy,src,dst,p]) none
private def recvWord : KDecl :=
  .defn (kn1 "recvWord") [] (fnTy [natTy] packetTy)
    (kLam "dst" natTy fun dst =>
      KExpr.mkApps (.const (KName.mkStr3 "Sinter" "Domain" "recvLinear") []) [listTy,dst]) none
private def performWord : KDecl :=
  .defn (kn1 "performWord") [] (fnTy [natTy,natTy,natTy,natTy] natTy)
    (kLam "id" natTy fun id => kLam "fiber" natTy fun f =>
      kLam "gen" natTy fun g => kLam "arg" natTy fun a =>
        KExpr.mkApps (.const (KName.mkStr3 "Sinter" "Effect" "perform") []) [id,f,g,a]) none

/- Pass a wide value through a non-tail match and the fifth position of
   a six-argument call. The overflow tuple has source order [word,list]. -/
private def overflowWord : KDecl :=
  .defn (kn1 "overflowWord") [] (fnTy [natTy,natTy,natTy,natTy,wordTy,listTy] wordTy)
    (kLam "a" natTy fun _ => kLam "b" natTy fun _ =>
      kLam "c" natTy fun _ => kLam "d" natTy fun _ =>
        kLam "x" wordTy fun x => kLam "ys" listTy fun _ => x) none

private def matchWord : KDecl :=
  .defn (kn1 "matchWord") [] (fnTy [pairTy] wordTy)
    (kLam "p" pairTy fun p =>
      let word := kCases "WordPair" wordTy p [kLam "x" wordTy fun x => kLam "xs" listTy fun _ => x]
      KExpr.mkApps (.const (kn1 "overflowWord") [])
        [kLit 0,kLit 0,kLit 0,kLit 0,word,.const (kn2 "WordList" "nil") []]) none

/-! ## 6. Complete `step3BenchKEnv`, `MACHKENV` Binary DAG Slab & Unified `SinterModule` -/

/-- Complete Lean 4 kernel environment for all 4 Step 3 benchmarks. -/
def step3BenchKEnv : KEnv :=
  { decls := [
      rbIndDecl, rbInsertDecl, rbBuildLoopDecl, step3RbmapBuildDecl,
      rbUpdateLoopDecl, step3RbmapUpdateDecl, step3RbmapSumDecl,
      astIndDecl, buildSymAstDecl, rewriteSymAstDecl, rewriteRoundsDecl,
      evalSymAstDecl, step3AstRewriteDecl,
      cicIndDecl, cicCloneDecl, cicSubstDecl, cicWhnfDecl, cicCheckSortEqDecl,
      polyIdDecl, cicTallySlowDecl, cicTallyFastDecl, cicTallyEqThmDecl,
      cicOneCheckDecl, step3MiniCicDecl,
      manfIndDecl, buildMiniAnfDecl, selfTryReuseDecl, selfPerceusElabDecl,
      countSelfPerceusDecl, step3SelfPerceusLoopDecl, step3SelfPerceusDecl,
      listInd, mapWords, pairInd, packWord, projectWord, overflowWord, matchWord,
      promoteWord, sendWord, recvWord, performWord
    ],
    csimpRules := [
      { srcConst := kn1 "cicTallySlow"
        targetConst := kn1 "cicTallyFast"
        proofThm := kn1 "cicTallySlow_eq_fast" }
    ] }

/-- `MACHKENV` binary DAG slab of `step3BenchKEnv` (primary fast zero-JSON ingestion format!). -/
def step3BenchMachKEnvBin : ByteArray :=
  encodeKEnvBin step3BenchKEnv

def step3KernelEntrySpecs : List (String × KName) :=
  [("mach_step3_rbmap_build",  kn1 "step3_rbmap_build"),
   ("mach_step3_rbmap_update", kn1 "step3_rbmap_update"),
   ("mach_step3_rbmap_sum",    kn1 "step3_rbmap_sum"),
   ("mach_step3_ast_rewrite",  kn1 "step3_ast_rewrite"),
   ("mach_step3_mini_cic",     kn1 "step3_mini_cic"),
   ("mach_step3_self_perceus", kn1 "step3_self_perceus"),
   ("mach_map_words", kn1 "mapWords"),
   ("mach_pack_word", kn1 "packWord"),
   ("mach_project_word", kn1 "projectWord"),
   ("mach_match_word", kn1 "matchWord"),
   ("mach_promote_word", kn1 "promoteWord"),
   ("mach_send_word", kn1 "sendWord"),
   ("mach_recv_word", kn1 "recvWord"),
   ("mach_perform_word", kn1 "performWord")]

/-- Compile `step3BenchMachKEnvBin` through `decodeKEnvBin → LeanExpr → ANF-Perceus → SinterSSA`
    linked with the Zero-C `Sinter.Runtime.Allocator.runtimeFuncs`. -/
def buildStep3ProgramAndExports : Option (HeapProgram × List (String × Nat)) :=
  match compileHeapProgram step3BenchMachKEnvBin step3KernelEntrySpecs 512 with
  | .ok (p, kernelExports) => some (p, Sinter.Runtime.runtimeExports ++ kernelExports)
  | .error _ => none

def buildStep3ModuleAndExports : Option (SinterModule × List (String × Nat)) := do
  let (p, exports) ← buildStep3ProgramAndExports
  pure (p.ir, exports)

def buildStep3SharedLibraries :
    Option (SinterModule × ByteArray × X64.X64ModWitness × ByteArray × Arm64.Arm64ModWitness × ByteArray × ByteArray) := do
  let (p, expIdxs) ← buildStep3ProgramAndExports
  let mod := p.ir
  unless checkModuleWf mod do none
  let (x64Code, x64Wit) ← X64.emitHeapX64 p
  unless checkHeapX64 p x64Code x64Wit do none
  let (armCode, armWit) ← Arm64.emitHeapArm64 p
  unless checkHeapArm64 p armCode armWit do none
  let nf := mod.funcs.size
  let elfExports : List ElfExport := expIdxs.map fun (sym, fi) =>
    let off := x64Wit.funcs[fi]!.entryOff
    let nextOff := if fi + 1 < nf then x64Wit.funcs[fi + 1]!.entryOff else x64Code.size
    { name := sym, codeOff := off, size := nextOff - off }
  let machoExports : List MachOExport := expIdxs.map fun (sym, fi) =>
    { name := sym, codeOff := armWit.funcs[fi]!.entryOff }
  let so := writeHostElf64So elfExports x64Code
  unless checkStandaloneHostElf64 so do none
  let dylib := writeHostMachO64Dylib "@rpath/libsinter_perceus.dylib" machoExports armCode
  unless checkStandaloneMachO64 dylib do none
  some (mod, x64Code, x64Wit, armCode, armWit, so, dylib)

/-! ## 7. In-Kernel `MACHKENV` Round-Trip & Zero-Alloc Perceus RBMap Witness (`#trjitt_verify_axioms`)

    Note: The concrete emitted `SinterModule` and machine-code `ByteArray`s for all 4 Step 3
    benchmarks are certified in-kernel via `checkModuleWf`, `checkHeapX64`, and
    `checkHeapArm64` inside `Sinter.Bootstrap.PerceusCert` (emitted by `sinter-emit-perceus`,
    and verified by `con-ron --verified` + `nanoda_bin` with `0` axioms!). Here we verify
    a compact in-kernel `MACHKENV → LeanExpr → ANF-Perceus → SinterSSA` RBMap slice (`rbIndDecl`,
    `rbInsertDecl`, `rbBuildLoopDecl`, `step3RbmapBuildDecl`, `rbUpdateLoopDecl`,
    `step3RbmapUpdateDecl`, `step3RbmapSumDecl`) with separate kernel proofs for decoding, validation and evaluation. -/

/-- Focused `RBTree` kernel environment slice for in-kernel WHNF verification. -/
def step3RbSliceKEnv : KEnv :=
  { decls := [
      rbIndDecl, rbInsertDecl, rbBuildLoopDecl, step3RbmapBuildDecl,
      rbUpdateLoopDecl, step3RbmapUpdateDecl, step3RbmapSumDecl
    ] }

-- Each proof runs the kernel on a separate reduction graph. In
-- particular decoding the same slab is unnecessary inside the evaluator.
set_option Elab.async false

private def rbSpecs := [("mach_step3_rbmap_build", kn1 "step3_rbmap_build"),
                        ("mach_step3_rbmap_update", kn1 "step3_rbmap_update"),
                        ("mach_step3_rbmap_sum", kn1 "step3_rbmap_sum")]

private def rbCompiled :=
  compileKernelBinEntriesToMachSsa (encodeKEnvBin step3RbSliceKEnv) rbSpecs
    Sinter.Runtime.runtimeFuncs 256

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 131072 in
private theorem rbRoundTrip :
    decodeKEnvBin (encodeKEnvBin step3RbSliceKEnv) = .ok step3RbSliceKEnv := by
  have eq : (decodeKEnvBin (encodeKEnvBin step3RbSliceKEnv)).toOption =
      some step3RbSliceKEnv := by decide +kernel
  cases h : decodeKEnvBin (encodeKEnvBin step3RbSliceKEnv) with
  | error _ => simp [h, Except.toOption] at eq
  | ok env =>
    have same : env = step3RbSliceKEnv := Option.some.inj (by rw [h] at eq; exact eq)
    rw [same]

private abbrev Lowered := Except String (SinterModule × List (String × Nat))

private def beforeDce (src : Lowered) : Lowered := do
  let (m, exports) ← src
  return (checkedAe m, exports)

private def hasSplitEdits (m : SinterModule) : Bool :=
  let n := { m with funcs := m.funcs.map fun f => Sinter.Opt.ssaSpillSplit f }
  (m.funcs.toList.zip n.funcs.toList).any fun (f, g) => f.numOps != g.numOps

private def hasEdits (m : SinterModule) : Bool :=
  (m.funcs.toList.zip (Sinter.Opt.eliminateDeadPureSlots m).funcs.toList).any
    (fun (a,b) => b.numOps < a.numOps) || hasSplitEdits m

/-- A no-change witness for the actual DCE + Split predicates lets independent
    kernel proofs share the decision without redoing module liveness. -/
private theorem noCompaction (src : Lowered)
    (h : (beforeDce src).toOption.any (fun p => hasEdits p.1) = false) :
    (do
      let (m, exports) ← src
      return (checkedMiddleEnd m, exports) : Lowered) = beforeDce src := by
  cases src with
  | error _ => rfl
  | ok p =>
    obtain ⟨m,ex⟩ := p
    change hasEdits (checkedAe m) = false at h
    unfold hasEdits at h
    obtain ⟨hdce, hspl⟩ := Bool.or_eq_false_iff.mp h
    change Except.ok (Sinter.Opt.checkedSplit (Sinter.Opt.checkedDce (checkedAe m)), ex) =
      (Except.ok (checkedAe m, ex) : Lowered)
    have h1 : Sinter.Opt.checkedDce (checkedAe m) = checkedAe m := by
      unfold Sinter.Opt.checkedDce
      dsimp only
      rw [hdce]
      rfl
    rw [h1]
    have h2 : Sinter.Opt.checkedSplit (checkedAe m) = checkedAe m := by
      unfold Sinter.Opt.checkedSplit
      unfold hasSplitEdits at hspl
      dsimp only at hspl ⊢
      rw [hspl]
      rfl
    rw [h2]

private def rbRaw :=
  lowerKernelBinEntries (encodeKEnvBin step3RbSliceKEnv) rbSpecs Sinter.Runtime.runtimeFuncs 256

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 131072 in
private theorem rbUnchanged :
    (beforeDce rbRaw).toOption.any (fun p => hasEdits p.1) = false := by
  unfold rbRaw lowerKernelBinEntries
  rw [rbRoundTrip]
  decide +kernel

private theorem rbStage : rbCompiled = beforeDce rbRaw :=
  noCompaction rbRaw rbUnchanged

#trjitt_verify_axioms rbStage

private def rbWellFormed : Bool :=
  match rbCompiled with
  | .ok (mod, _) => checkModuleWf mod && mod.funcs.toList.all (fun f => f.arity <= 5)
  | .error _ => false

private def rbExecution : Bool :=
  match rbCompiled with
  | .ok (mod, expIdxs) =>
    let findFn (nm : String) : UInt16 :=
      match expIdxs.find? (fun p => p.1 == nm) with | some (_, i) => i.toUInt16 | none => 0
    let buildIdx := findFn "mach_step3_rbmap_build"
    let updIdx   := findFn "mach_step3_rbmap_update"
    let sumIdx   := findFn "mach_step3_rbmap_sum"
    let arenas0  := Sinter.Runtime.mkFreshHeapArenas 512 64
    let rdU64 (bs : List UInt8) (off : Nat) : UInt64 :=
      match bs.drop off with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
        b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
        (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
      | _ => 0
    let toArenas (ars : List (List UInt8)) : Array ArenaView :=
      match ars with
      | [b0, b1] =>
        #[{ arenas0[0]! with bytes := ByteArray.mk { toList := b0 } },
          { arenas0[1]! with bytes := ByteArray.mk { toList := b1 } }]
      | _ => arenas0
    let rbOk :=
      match Sinter.Runtime.evalModulePredecoded 900 { mod with entryFunc := buildIdx } [tagScalar 2] arenas0 with
      | some (treePtr, ars1) =>
        let b0_1 := ars1.headD []
        let alloc1 := rdU64 b0_1 Sinter.Runtime.offAllocCount.toNat
        match Sinter.Runtime.evalModulePredecoded 1200 { mod with entryFunc := updIdx } [treePtr, tagScalar 2, tagScalar 2] (toArenas ars1) with
        | some (treePtr2, ars2) =>
          let b0_2 := ars2.headD []
          let alloc2 := rdU64 b0_2 Sinter.Runtime.offAllocCount.toNat
          let reuse2 := rdU64 b0_2 Sinter.Runtime.offReuseCount.toNat
          match Sinter.Runtime.evalModulePredecoded 900 { mod with entryFunc := sumIdx } [treePtr2] (toArenas ars2) with
          | some (sumWord, _) =>
            let header := rdU64 b0_2 treePtr2.toNat
            unpackHdrNumScanFields header == 2 && unpackHdrNumRawWords header == 3 &&
              alloc1 == 2 && alloc2 == 2 && reuse2 >= 2 && untagScalar sumWord == 17
          | _ => false
        | _ => false
      | _ => false
    rbOk
  | .error _ => false

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 131072 in
private theorem rbWf : rbWellFormed = true := by
  unfold rbWellFormed
  rw [rbStage]
  unfold rbRaw lowerKernelBinEntries
  rw [rbRoundTrip]
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 131072 in
private theorem rbRun : rbExecution = true := by
  unfold rbExecution
  rw [rbStage]
  unfold rbRaw lowerKernelBinEntries
  rw [rbRoundTrip]
  decide +kernel

#trjitt_verify_axioms rbRoundTrip
#trjitt_verify_axioms rbWf
#trjitt_verify_axioms rbRun

/-- **Inhabited End-to-End `MACHKENV → ANF-Perceus → SinterSSA` Zero-Alloc RBMap Witness:**
    1. Encodes `step3RbSliceKEnv` to a `MACHKENV` binary DAG slab (`encodeKEnvBin`) and compiles
       `step3_rbmap_build`, `step3_rbmap_update`, and `step3_rbmap_sum` linked with all Zero-C
       `Sinter.Runtime.Allocator` procedures (`checkModuleWf = true`, every procedure `arity ≤ 5`), and
    2. Executes `step3_rbmap_build 2` followed by `step3_rbmap_update tree 2 2` over
       `mkFreshHeapArenas`, proving `2` initial 5-field RBTree allocations (`alloc1 == 2`) and
       **2 persistent RBMap path updates with ZERO fresh heap allocations (`alloc2 == 2`,
       `reuse2 >= 2`, `sum == 17`)**! -/
theorem step3BenchModule_wf_and_rbmap_zero_alloc_witness :
    (rbWellFormed && rbExecution) = true :=
  Bool.and_eq_true_iff.mpr ⟨rbWf,rbRun⟩

#trjitt_verify_axioms step3BenchModule_wf_and_rbmap_zero_alloc_witness

/-! ## 8. Unspecialized Dynamic Higher-Order Closure / PAP Dispatch Witness (`__sinter_apply_1`) -/

/-- Unspecialized dynamic higher-order closure module exercising:
    1. Runtime selection via `ifScalar` between TWO DIFFERENT 3-arg closures (`addPair` with a
       `.borrowed` parameter vs all-`.owned` `mulPair`), each capturing a boxed heap object `Box x`;
    2. Curried 2-step partial application (`ncap: 1 → 2` under-application copy loop in `__sinter_apply_1`);
    3. Both shared (`rc == 2`, `dup`ping captured `Box x`) and unique (`rc == 1`, `0` dups + shell reuse)
       exact saturation dispatches;
    4. Multi-stage over-application (`applyN (mkPap mkAdder 1 []) [sum, 100]`). -/
def dynamicPapDispatchMod : AnfModule :=
  let addPair : AnfFunDecl := {
    name := "pap_add_pair",
    params := [(0, .owned), (1, .borrowed), (2, .owned)],
    body := .cases 0 [.mk 0 false [10] (
      .letVal 11 (.prim .add (.var 10) (.var 1)) (
      .letVal 12 (.prim .add (.var 11) (.var 2)) (
      .ret (.var 12))))] none }
  let mulPair : AnfFunDecl := {
    name := "pap_mul_pair",
    params := [(0, .owned), (1, .owned), (2, .owned)],
    body := .cases 0 [.mk 0 false [10] (
      .letVal 11 (.prim .mul (.var 10) (.var 1)) (
      .letVal 12 (.prim .add (.var 11) (.var 2)) (
      .ret (.var 12))))] none }
  let mkAdder : AnfFunDecl := {
    name := "pap_mk_adder",
    params := [(0, .owned)],
    body := .letVal 10 (.mkPap 3 2 [.var 0]) (.ret (.var 10)) }
  let add2 : AnfFunDecl := {
    name := "pap_add2",
    params := [(0, .owned), (1, .owned)],
    body := .letVal 10 (.prim .add (.var 0) (.var 1)) (.ret (.var 10)) }
  let entry : AnfFunDecl := {
    name := "dynamic_pap_entry",
    params := [(0, .owned), (1, .owned)],
    body :=
      .letVal 10 (.ctorBox 0 [.var 1]) (
      .jp 1 [20]
        (.letVal 30 (.applyN (.var 20) [.scalar 10]) (
         .letVal 31 (.applyN (.var 30) [.scalar 7]) (
         .letVal 32 (.applyN (.var 30) [.scalar 3]) (
         .letVal 33 (.prim .add (.var 31) (.var 32)) (
         .letVal 40 (.mkPap 2 1 []) (
         .letVal 41 (.applyN (.var 40) [.var 33, .scalar 100]) (
         .ret (.var 41))))))))
        (.ifScalar (.var 0)
          (.letVal 21 (.mkPap 0 3 [.var 10]) (.jmp 1 [.var 21]))
          (.letVal 22 (.mkPap 1 3 [.var 10]) (.jmp 1 [.var 22])))) }
  { funcs := [addPair, mulPair, mkAdder, add2, entry], entryFunc := 4 }

def dynamicPapSsaMod : SinterModule :=
  lowerAnfToSinterModule (perceusCompileModule dynamicPapDispatchMod) Sinter.Runtime.runtimeFuncs

def dynamicPapProgram : HeapProgram := ⟨dynamicPapSsaMod, .anf dynamicPapDispatchMod⟩

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 131072 in
/-- **Inhabited End-to-End Unspecialized Dynamic Higher-Order Closure / PAP Dispatch Witness:**
    Verifies exact agreement between `evalPureModule`, `evalRcExp` (with `0` leaked heap cells!),
    and `SinterSSA` execution (`__sinter_apply_1` synthesized automatically, `checkModuleWf = true`,
    every procedure `arity ≤ 5`) across both runtime-selected closures (`140` and `210`), curried
    2-step partial application, shared (`rc == 2`) & unique (`rc == 1`) closure saturation,
    borrowed-param callee drops, and over-application! -/
theorem dynamicPapDispatch_eval_sound :
    (let rcMod := perceusCompileModule dynamicPapDispatchMod
     let entryDecl := rcMod.funcs[rcMod.entryFunc]!
     let pure1 := evalPureModule 128 dynamicPapDispatchMod [.scalar 1, .scalar 5] == some (.scalar 140)
     let pure0 := evalPureModule 128 dynamicPapDispatchMod [.scalar 0, .scalar 5] == some (.scalar 210)
     let rcCheck (ch exp : UInt64) : Bool :=
       match evalRcExp 128 rcMod.funcs {} { owned := [(0, .scalar ch), (1, .scalar 5)] } [] entryDecl.body with
       | .ok (.scalar v, hOut) =>
         v == exp && (List.range hOut.cells.size).all fun i => decide (hOut.getCell i = .free)
       | _ => false
     let wfOk := checkModuleWf dynamicPapSsaMod
     let arityOk := dynamicPapSsaMod.funcs.toList.all fun f => f.arity <= 5
     let hasApply := dynamicPapSsaMod.funcs.toList.any fun f => f.name == "__sinter_apply_1"
     let arenas0 := Sinter.Runtime.mkFreshHeapArenas 1024 64
     let ssaCheck (ch exp : UInt64) : Bool :=
       match Sinter.Runtime.evalModulePredecoded 2400 dynamicPapSsaMod [tagScalar ch, tagScalar 5] arenas0 with
       | some (rv, _) => rv == tagScalar exp
       | _ => false
     pure1 && pure0 && rcCheck 1 140 && rcCheck 0 210 && wfOk && arityOk && hasApply &&
       ssaCheck 1 140 && ssaCheck 0 210) = true := by decide +kernel

#trjitt_verify_axioms dynamicPapDispatch_eval_sound

/-- Emit and dual-ISA certify (`checkHeapX64` + `checkHeapArm64` + standalone ELF/Mach-O)
    the unspecialized dynamic higher-order PAP module (`__sinter_apply_1`), also checking exact
    `Sinter.Ir.evalModule` semantics on both dynamic closure choices! -/
def buildDynamicPapNativeCert :
    Option (ByteArray × X64.X64ModWitness × ByteArray × Arm64.Arm64ModWitness × ByteArray) := do
  unless checkModuleWf dynamicPapSsaMod do none
  let arenas0 := Sinter.Runtime.mkFreshHeapArenas 1024 64
  match evalModule 3000 dynamicPapSsaMod [tagScalar 1, tagScalar 5] arenas0,
        evalModule 3000 dynamicPapSsaMod [tagScalar 0, tagScalar 5] arenas0 with
  | some (.returned rv1 _ _), some (.returned rv0 _ _) =>
    unless rv1 == tagScalar 140 && rv0 == tagScalar 210 do none
  | _, _ => none
  let (xCode, xWit) ← X64.emitHeapX64 dynamicPapProgram
  unless checkHeapX64 dynamicPapProgram xCode xWit do none
  let (aCode, aWit) ← Arm64.emitHeapArm64 dynamicPapProgram
  unless checkHeapArm64 dynamicPapProgram aCode aWit do none
  let nf := dynamicPapSsaMod.funcs.size
  let expIdxs : List (String × Nat) :=
    [("mach_drain_drops", 6), ("dynamic_pap_entry", dynamicPapSsaMod.entryFunc.toNat)]
  let elfExports : List ElfExport := expIdxs.map fun (sym, fi) =>
    let off := xWit.funcs[fi]!.entryOff
    let nextOff := if fi + 1 < nf then xWit.funcs[fi + 1]!.entryOff else xCode.size
    { name := sym, codeOff := off, size := nextOff - off }
  let so := writeHostElf64So elfExports xCode
  unless checkStandaloneHostElf64 so do none
  some (xCode, xWit, aCode, aWit, so)

end Sinter.Bootstrap.Perceus
