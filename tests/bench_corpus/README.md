<!-- SPDX-License-Identifier: AGPL-3.0-only -->
# Lean 4 differential benchmark corpus

These 24 standalone modules have no external fixtures. Each exports a pure
`bench : Nat → UInt64` as `corpus_entry`. The same C host passes a runtime
input to both libraries and prints the full 16-digit hexadecimal result.
The 24 input pairs and their reference results are in `expected.json`.
The runner always executes a live reference, including for known failures.

## Run

Use Linux x86-64 with the repository's Lean 4.37.1 toolchain, Sinter build
dependencies, Python 3.9+, a C compiler, GNU binutils and procfs. Run from
the repository root. The default output is `build/bench_corpus`.

```sh
python3 tests/bench_corpus/run_corpus.py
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

* The source is staged as `Workload.lean`. In the typechecker and VM,
  `-- Split module` separates `Kernel.lean` and its importer. Both backends
  build both modules in order. All workload modules are included in the timers.
* **Post** measures `leanc -O3 -DNDEBUG -DLEAN_EXPORTING -fPIC -shared` from
  generated C, or `sinterc compile-olean --allow-partial` from the oleans.
  Sinter reads the prelude and necessary Init definitions, checks the
  artifacts and writes both ELF and Mach-O. **Total** adds all the
  `lean -c -Dcompiler.postponeCompile=false` or `lean -o` processes for that
  backend. Upstream C generation is in the frontend time. The post columns
  start at different intermediate formats. Total is the end-to-end comparison.
  Build order reverses each repetition. The default is one build per side.
  JSON retains each process group time and each paired sum in ms.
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

The JSON and expression parsers target their generated input grammars.
The expression simplifier uses canonical IDs and local rewrites without
global saturation. Inputs and digests are deterministic. Review changed
reference results before updating the corresponding regression answers.

## Typed frontend regression

Run `python3 tests/bench_corpus/run_corpus.py typed_frontend` separately
from the 24 timed workloads. A user-defined class and monad pass a negative
Float bit pattern and a high-bit UInt64 through polymorphic fields and a
capturing callback. The digest is `0xbff0000000000000 + 3*n + 34`. The
class contributes 17, the shifted high bit contributes 1, the salt adds 5,
and three pure calls and two binds contribute 11 ticks.
