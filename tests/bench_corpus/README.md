<!-- SPDX-License-Identifier: AGPL-3.0-only -->
# Lean 4 differential benchmark corpus

These 42 workloads generate their inputs without external fixtures. Each exports a pure
`bench : Nat → UInt64` as `corpus_entry`. The same C host passes a runtime
input to both libraries and prints the full 16-digit hexadecimal result.
The 42 timed input pairs and their reference results are in `expected.json`.
The runner always executes a live reference, including for known failures.

## Run

Use Linux x86-64 with the repository's Lean 4.37.1 toolchain, Sinter build
dependencies, Python 3.9+, a C compiler, GNU binutils and procfs. Run from
the repository root. The default output is `build/bench_corpus`.

```sh
python3 tests/bench_corpus/run_corpus.py --build-samples 1 --samples 3
python3 tests/bench_corpus/run_corpus.py --out build/focused --samples 3 mandelbrot bytecode_vm
```

The default builds Sinter with Lake once outside the measurements. Pass
`--sinterc .lake/build/bin/sinterc` to use a prebuilt compiler. Set
`LEAN_SYSROOT` for a nonstandard installation of the pinned toolchain.
The runner sets `LEAN_NUM_THREADS=2`.

For separate build and measurement machines, preserve the output directory
including all manifests, the corpus directory and `lean-toolchain`. Install
the matching shared Lean runtime on the measurement machine. The run phase
checks the source, host and library hashes and does no compilation.

```sh
python3 tests/bench_corpus/run_corpus.py --phase build --build-samples 3 --out build/fixed
python3 tests/bench_corpus/run_corpus.py --phase run --samples 7 --quiet-pin 3 --out build/fixed
```

`--quiet-pin CPU` selects one allowed logical CPU for the runner and all its
children and suppresses progress printing. Arrange CPU isolation separately.
Every invocation replaces the selected directory's `results.json` and
`results.md`. Use separate output directories for subsets. Build manifests
and generated code remain in individual workload directories. A failing
workload gives exit status 1 after the remaining workloads run. This applies
to a build-only invocation too. Run the measurement phase even when some
builds were rejected.

## Measurement boundaries

* Each file becomes `Workload.lean` unless it contains a line consisting of
  `-- Split module`. One separator produces `Kernel → Workload`. Two produce
  `Core → Engine → Workload`. The runner adds each predecessor import and
  copies the license header. Both backends build every module in order.
  Their frontend timers include all of these processes.
* The original 24 and the optional frontend regression keep their focused
  `Init` lists for comparability. For the 18 new workloads, the runner reads
  simple `import Std` and `import Std.…` lines and includes implicit `Init`.
  A generated Lean helper calls `importModules`, `allImportedModuleNames`
  and `findOLean` in the selected toolchain. It checks paths against
  `lean --print-libdir`. Discovery is cached per import set outside both
  timers. Sinter's timed command reads these public oleans in dependency
  order followed by the workload oleans. See `library_modules` in each
  manifest. Definitions hidden in private companions can still cause
  frontend failures despite a complete public import graph.
* **Post** measures `leanc -O3 -DNDEBUG -DLEAN_EXPORTING -fPIC -shared` from
  generated C, or `sinterc compile-olean --allow-partial` from the oleans.
  Sinter reads the prelude and necessary Init definitions, checks the
  artifacts and writes both ELF and Mach-O. **Total** adds all the
  `lean -c -Dcompiler.postponeCompile=false` or `lean -o` processes for that
  backend. Upstream C generation is in the frontend time. The post columns
  start at different intermediate formats. Total is the end-to-end comparison.
  Build order reverses each repetition. The default is one build per side.
  JSON retains each process group time and each paired sum in ms.
  A rejected backend records `failed_post_ms` separately. The missing
  executable has no runtime, RSS, allocation counts or speed ratio.
* **Code** counts the reference ELF `.text` or Sinter's emitted x86-64
  bytes, including its embedded runtime. The reference links dynamically
  to Lean. JSON also records complete ELF sizes. Host build, hashing and
  size inspection are outside all timers.
* **Verification** checks a small and a full input before sampling. Both
  must match the frozen upstream answers. Every timed process must also
  match the live full-input oracle. A missing library, timeout, trap or
  mismatch fails the row. If Sinter fails, reference timing continues
  without a ratio. The default execution timeout is 120 seconds per process.
  Zero is an error sentinel in several workloads. No golden result is zero.
* **Runtime** uses seven fresh process pairs by default. Order alternates
  between reference-first and Sinter-first. The host uses a raw monotonic
  clock around the entry and Sinter drop drain. It excludes process startup,
  loading, module initialization and arena reservation. JSON stores every
  sample in ns. Markdown gives medians and inclusive-interpolated IQRs in
  ms. With one sample the IQR is unavailable. SLOW denotes a matching result
  with Sinter median over three times the reference median.
* **RSS** is the largest per-process VmHWM in KiB across measured runs.
  It includes mapped runtime pages. The host reserves a 2 GiB object arena
  and a 128 MiB auxiliary arena on demand. JSON includes the Arena 0 bump
  offset, allocation count and successful Perceus resets after draining.
  Counts are cumulative. Neither the offset nor the counts measure live
  memory. Markdown shows median allocations and reuses.

## Fixed workload selection

| Group | Module | Input and observable result |
|---|---|---|
| Scientific | nbody | Five interacting bodies, symplectic Euler steps, all final position and velocity bits |
| Scientific | mandelbrot | Square grid width, rolling hash of all escape counts up to 100 |
| Scientific | spectral_norm | Matrix dimension, 20 applications of AᵀA and the binary64 norm bits |
| Scientific | fft_radix2 | Log₂ signal length, bit-reversed input, all real and imaginary output bits |
| Arrays | heapsort_f64 | Sample count, max-heap sorting, ordered check and raw-bit hash |
| Arrays | dijkstra_heap | Vertex count, variable-degree weighted CSR graph, binary min-heap, all distances |
| Arrays | sieve_prime | Inclusive limit, local ST reference, count and sum of primes |
| Arrays | tarjan_scc | Vertex count, directed rings with chords, stack pop order and component IDs |
| Bytes | json_lexer_sum | Record count, escaped strings and signed decimal amounts in a JSON byte slice |
| Bytes | sexpr_parser_eval | Parse count, lexical binding and recursive evaluation under changing environments |
| Bytes | lz77_hash_compress | Byte count, eight bytes per word, 4 KiB window, bounded chains and encoded token digest |
| Bytes | base64_crc32 | Byte count, padded Base64 round trip, bitwise CRC32 of encoded and decoded buffers |
| Compilers | stlc_bidirectional | Trial count, seven syntax constructors, negative check, normalization by evaluation under a binder |
| Compilers | cdcl_dpll_sat | Formula count, 18 variables, 76 ternary clauses, unit propagation and chronological DPLL without learning |
| Compilers | peephole_egraph | Rewrite rounds, hash-consed canonical node IDs, local expression equivalences and node count |
| Compilers | bytecode_vm | Counter bound, 12 stack and register opcodes, polynomial hash loop |
| Functional | monad_reader_state_except | Interpreted expressions, reader environment, exceptions with retained state and access counts |
| Functional | cps_tree_fold | Leaf count, two differently shaped trees, lazy fringe continuations |
| Functional | church_stream_pipeline | Source length, captured pull steps, filtering, zipping and folding |
| Functional | persistent_trie | Key count, radix-16 hash trie with compressed leaves, queries of two persistent versions |
| Naive | slop_list_concat | Left spine length, repeated list append before fold |
| Naive | slop_multi_pass_list | List length, repeated map, filter, reverse and a 64-bit fold |
| Naive | slop_option_chain | Query count, nested Option.bind user, team and plan lookups with misses |
| Naive | slop_non_tail_tree | Depth, two non-tail maps, folds of the original and transformed trees |

## Extended workloads

The first two columns below identify the file and the meaning of its small
and full inputs. The checks run inside the exported function and contribute
to the measured work. A failed internal check returns zero.

| Module | Inputs | Work performed and observed |
|---|---|---|
| std_hashmap_wordfreq | 48 / 3500 tickets | Four UTF-8 frequency shards, hash-map merges, ordered tree index, top 32 and retained shard queries |
| persistent_rope_undo | 128 / 6000 edits | AVL joins and splits, scalar and line indexing, undo and redo, balance checks on 64 retained versions |
| bplus_tree_mvcc | 32 / 600 writes per epoch | Order-16 page splits, redistribution and merges, 16 historical roots scanned after bulk deletes |
| utf8_json_dom_transform | 15 / 1500 records | Integer JSON DOM, raw Unicode and surrogate escapes, path-sensitive edits, serialization round trip and FNV-1a |
| parsec_minilean_ast | 24 / 650 declarations | Dependent string positions, parser alternatives, precedence climbing, reader and state for fresh names under shadowing |
| regex_thompson_dfa | 8 / 800 lines | Eight patterns compiled to Thompson fragments, epsilon closure, cached subsets and overlapping end positions |
| aho_corasick_multipattern | 32 / 8000 records | 326 keywords, BFS failure and output links, chunk boundaries through matches and suffix counts |
| bignat_millerrabin_crt | 1 / 8 trials | Fixed Miller–Rabin bases, signed Bézout coefficients, CRT checked against direct modular exponentiation and 1024-bit candidates |
| bitvec256_keccak_merkle | 4 / 64 leaves | SHA3-256 for single-block messages, empty-message vector, every inclusion path and a negative test |
| goldilocks_ntt_poly | 1 / 3 products | Two forward and one inverse 8192-point transforms per product, five direct cyclic convolution checks |
| cdcl_vsids_lrat | 4 / 7 pigeons | Two watched literals, first UIP, activity decay and restarts, pigeonhole and odd-charge cycle proofs, independent positive-hint LRAT replay and corruption check |
| eqsat_egraph_rebuild | 8 / 150 expression pairs | Hash-consing, union by weight, path compression, dirty parent queue, saturation and minimum-cost extraction |
| dep_whnf_nbe_typecheck | 5 / 500 proof terms | Universes, dependent functions and pairs, global and local unfolding, Nat and List Nat elimination, positive and negative conversion checks |
| ssa_regalloc_liveness | 3 / 75 diamonds | Four blocks each, loop edges, RPO, dominators, bitset liveness, split intervals, copy preferences and transfer counts |
| bvh_raytrace_f64 | 16 / 128 pixels per side | Median BVH over 121 spheres, slab tests, direct lighting, shadows, deterministic diffuse bounces and quantized luminance |
| myers_diff_patch | 96 / 3000 tokens | Furthest-reaching diagonals, reverse reconstruction, edits checked in both directions and reverse distance |
| earley_ambiguous_cfg | 6 / 32 operands | Deduplicated chart items, packed alternatives, memoized parse counts checked against Catalan numbers |
| dag_bdd_memo_sharing | 4 / 40 trials | Shared reduced ordered diagrams, fused conjunction and existential projection, reverse projection and cache teardown with retained roots |

The original byte lexer and expression parser target their generated grammars.
The extended JSON grammar accepts integers as its only numeric form. The
regular expression grammar supports concatenation, alternation, star, groups
and character classes. The CDCL inputs have no initial unit or empty clauses.
The LRAT checker consumes the in-memory addition records emitted by the solver.
The allocator counts required edge transfers without emitting machine code.
Review changed live reference answers before updating `expected.json`.

## Typed frontend regression

Run `python3 tests/bench_corpus/run_corpus.py typed_frontend` separately
from the 42 timed workloads. A user-defined class and monad pass a negative
Float bit pattern and a high-bit UInt64 through polymorphic fields and a
capturing callback. The digest is `0xbff0000000000000 + 3*n + 34`. The
class contributes 17, the shifted high bit contributes 1, the salt adds 5,
and three pure calls and two binds contribute 11 ticks.
