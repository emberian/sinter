<!-- SPDX-License-Identifier: AGPL-3.0-only -->
# Lean macrobenchmarks

Run from a Linux x86-64 checkout with the pinned Lean toolchain, the Sinter
build dependencies, Python 3.9+, a C compiler and GNU binutils. Use a fresh
output directory. The default is seven builds and seven executions per backend.

```sh
tests/run_macrobench_suite.sh build build/macrobench
tests/run_macrobench_suite.sh run build/macrobench
```

The commands also accept a list of module stems after the directory.
For a quick check, set `SAMPLES=1` on each command. For a separate measurement
machine, transfer the output directory, `lean-toolchain`, this directory and the
runner, preserving their paths. The run phase uses the Lean shared runtime
from the matching elan toolchain. Set `LEAN_SYSROOT` if it lives elsewhere.
The runner runs no Lean compiler during that phase.

With an existing compiler and host you can invoke the Python driver directly.
Set `SINTERC` to override the default `.lake/build/bin/sinterc` and export
`LEAN_SYSROOT` for the build. Rebuild the host after updating its output
format. For direct runs set the Lean runtime search path as in the wrapper
and use `ulimit -s unlimited` before invoking Python. The CPS stressor can
use more than 200 MiB of stack. The build manifest identifies the compiler and extra Init modules
by SHA-256. Historical workloads keep their original input lists.

## What the numbers mean

Both compilers get the very same source, including the export declaration.
The Sinter path uses `lean -o` followed by `sinterc compile-olean --allow-partial`.
The normal native, well-formedness and container checks run. Each successful
invocation must emit both library formats and the ELF must have no dynamic
library dependencies. The metadata identifies use of executable partial
bodies. These are operational results with no claim of totality.

The other path uses `lean --c` with postponed compilation disabled and
`leanc -O3 -DNDEBUG -DLEAN_EXPORTING -fPIC -shared`. Both libraries implement
the same Lean entry. The C host only initializes runtime state, marshals
input, calls the entry, drains pending Sinter drops and reads the result.
The input is supplied at runtime. The solver also receives the original sparse
fixture, encoded as a sequence of signed integers using zigzag encoding.

* Each build manifest contains nanosecond samples for the four subprocesses,
  the two pairwise sums, medians, source and artifact hashes, byte sizes and
  the compiler's certification log. The `sinter` column starts at the olean.
  The `reference` column includes source elaboration. Compare `native_total`
  with `reference` for complete builds. The `leanc` column starts at generated C.
  The text sizes are Sinter's emitted x86-64 code and the reference ELF's
  `.text` section. The reference runtime lives in a separate shared library.
* Each execution starts in a fresh process. The measured interval runs from
  just before the entry call through completion of pending drops. Library
  loading, arena reservation, module initialization and fixture transfer are
  outside the interval. The driver records raw monotonic and thread CPU time,
  the arena bump offset and the allocation counter. The latter two are Sinter
  diagnostics, including fixture setup. Neither is a live heap measurement.
  The host also reads the process VmHWM from procfs in KiB after timing
  and the cumulative number of successful unique resets at heap offset
  32. A reset provides a reusable shell. The counter includes shells that
  are subsequently discarded. Allocation and reset fields apply only to
  Sinter. The shared host reports zero placeholders for the reference.
* An extra smaller input precedes the measured pairs. Backend order alternates.
  Every result must match the other compiler and a regression answer. The
  solver's answer is derived from the upstream expected assignment. The BDD
  regression answer includes allocation-order-dependent node IDs. Update
  that answer only after reviewing changes to interning and traversal order.
  The run phase verifies the saved artifacts and source before loading them.

## Workloads

These are standalone Lean implementations of the indicated benchmark
kernels. Library calls needing imported implementation bodies and upstream
IO timing loops are replaced by local implementations and scalar digests.

| Tier | Module | Work on the primary input |
|---|---|---|
| 1 | liasolver | Parse the original 50×50 sparse Diophantine system, reconstruct a modular solution, check all original integer equations and project SAT and UNSAT difference systems over 48 variables with state passing. |
| 1 | hashmap | Build 100,000 entries in an array of chained buckets, probe hits and misses, erase and replace, then probe again. |
| 1 | phashmap | Insert 25,000 keys in a bitmap-indexed 32-way HAMT. Keep the old root while replacing half the values and query both versions. |
| 1 | iterators | Zip an array of 100,000 elements with a range, filter, attach a proof, map, drop, take, take while and fold. Also fold a mapped stream of the array values. |
| 1 | treemap | Repeat the shared map workload on 50,000 keys using AVL rotations. |
| 2 | rbtree_del | Descending insertion of 100,000 keys, deleting every fourth step with successor removal, deficit propagation and sibling rebalancing. Hash the surviving ordered keys and values. |
| 2 | nqueens | Enumerate the 13-queen search tree with bit masks and shared placements. Independently check each leaf for attacks before counting it. |
| 3 | knuth_bendix | Complete 150 presentations of a monoid with two involutions. Rename apart, unify with occurs check, generate overlaps, normalize and orient by lexicographic path order. Check a normal form and sum weighted rule counts. |
| 3 | bdd_sat | Intern ROBDD nodes and memoize Apply on a seeded planted 13-variable 55-clause formula. Cross-check satisfiability with DPLL and refute 7 pigeons in 6 holes by unit propagation and branching. |
| 4 | selfhost_sinter_pass | Compute dominators, check SSA uses and replay algebraic and congruence witnesses on 10,000 definitions. Check a separate DAG of 10,000 dependent declarations with conversion. Reject three deliberately invalid examples. |
| 5 | ackermann_cps_mutual | Compute Ackermann (3,8), McCarthy 91 and mutually recursive Hofstadter values at 40 by passing continuations. |
| 5 | rubik_ida_star | Solve a legal 44-move scramble of the 15-puzzle with Manhattan IDA*, incremental heuristic updates and inverse-move pruning. The optimum is 42. |
| 5 | hamt_persistent_set | Build two 100,000-key compressed bitmap tries, materialize intersection and difference, check partitions and query roots retained every 1,024 inserts. |
| 5 | unification_hindley_milner | Infer nested let-polymorphic terms with 15 type doublings, prune substitution paths, and reject self-application by occurs check. |
| 5 | regexp_derivatives_brzozowski | Differentiate a Boolean regular expression on 100,000 symbols and fold nullable-prefix answers. The expression accepts words ending in 01 except those ending in 101. |
| 5 | cellular_hashlife_quadtree | Advance 128×128 toroidal Life through 24 generations. Hash-cons four-way nodes and cache central-half transitions. The digest combines final population and pool size. |

The solver uses a prime modulus to keep intermediates in signed 64-bit range.
Failure to recover a verified integer assignment fails this fixture. The
elimination procedure is exact for unit-coefficient difference constraints.
No general completeness result for integer arithmetic is assumed. The
checker specializes the forward CFG, pure scalar and named-definition
fragments of Sinter. Its dependent type checker supports numeric universes,
variables, definitions, products, functions, application and let. It omits
inductive eliminators, opaque declarations and universe polymorphism.

## Provenance

The radar ports follow Lean 4 `tests/compile_bench`. The sparse fixture,
expected assignment and red-black insertion code are from those sources,
under Apache-2.0 in `LICENSE.upstream`. Marc Huisinga authored the original
solver. Leonardo de Moura and Sebastian Ullrich authored the insertion
benchmark. The Koka `rbtree-del.kk` and `nqueens.kk` benchmarks are credited
under MIT in `LICENSE.koka`. The deletion algorithm follows the active
llrbtree-based version in the Koka benchmark. The symbolic and SAT workloads
are original Lean implementations inspired by Sandmark. The checker adapts
`Sinter/Core/RegionRewrite.lean`, `Sinter/Frontend/LeanExpr.lean` and
`Sinter/Frontend/CicErasureSim.lean`, with local inference and conversion.
