# IP93 · Stable worker origins and x86-64 stencil reuse

**The installed bank reused 591 of 5,249 con-leche procedures (11.26%).** IP75 reported 170 of 5,242 (3.24%). Reused instruction bytes before folding increased from 96,225 of 11,989,877 (0.80%) to 660,019 of 9,761,121 (6.76%). This is a historical comparison across compiler revisions. The cold measurements below use matched controls.

**Library coverage reached 530 of 1,358 procedures (39.03%).** The majority target remains open. A majority requires another 150 hits. The 61 fixed runtime hits are excluded from that ratio.

| Scope | Matches | Reused bytes / total bytes |
| --- | ---: | ---: |
| Whole executable | 591 / 5,249 | 660,019 / 9,761,121 |
| Immutable library declarations and workers | 530 / 1,358 | 638,219 / 1,635,884 |
| Library-owned lifted lambdas | 109 / 263 | 56,028 / 188,642 |

The bank also reused 327 of 841 library specializations. The lifted and specialized sets overlap. Of the 530 library hits, 156 matched the exact source key and 374 matched the same source path and identical residual machine input. The latter include 135 rows with closure relocations.

## Where the lambda bytes went

Of 2,059 procedures named `_lam_…`, only **263** traced to declarations in the immutable manifest. Those workers accounted for 188,642 of 4,220,771 lambda bytes (4.47%). The remaining 1,796 lambdas accounted for 4,032,129 bytes outside the bank's eligibility boundary. Even perfect library coverage would recover only a small part of the lambda text. The prefix is used only to compare counts with IP75.

A diagnostic comparison of the expanded seed and con-leche found a common declaration for 1,171 library procedures. Requiring the same structural path left 1,109. Matching the positional ABI left 847. Full input comparison left 530. Specializations of `Except.bind`, `List.map` and `List.foldl` often inline different callbacks. For example, the benchmark had 56 procedures originating in `Except.bind` and the seed had three. The bank preserves the source boundary even when unrelated declarations happen to compile to identical bytes.

## How the keys work

1. [Erasure](Sinter/Frontend/LeanExpr.lean) begins a tree for each resolved kernel declaration. [WorkerOrigin](Sinter/Perceus/WorkerOrigin.lean) records the structured name, lift kinds and parent-local sibling positions, and a digest of the ordered closed arguments with normalized binder annotations. A nested lift reserves one child and starts its own cursor. Fresh procedure numbers, ANF binders and join labels stay out of the origin.
2. ANF carries the origin separately from the display name. Constructor specialization, return unboxing, accumulator passing and reference workers extend it. [Callback specialization](Sinter/Perceus/Optimize.lean) uses the callback's origin and residual argument positions. The kernel checks distinct sibling paths and invariance under reindexing the worker and its callback.
3. [DeclCache](Sinter/Backend/DeclCache.lean) checks the exact structured owner against the immutable manifest and adds a positional ABI hash. The interface includes ownership, parameter representations and return layout. Ordinary compilation units retain their checked dependency cones. Native stencils require full signature comparison and linked machine-code replay. A digest only selects candidates.
4. An exact miss can reuse the same source worker with different closed arguments if its lowered input matches. Nonruntime calls use ordered symbolic slots. Each slot must match the callee ABI, arity, return type, retain behavior and slow-path classification. The linker binds the actual targets in the new executable. Release and application helpers have fixed entry signatures and image-local implementations.
5. Packed closure headers include an image-local function number in bits 1 through 16. For eligible constant and heap-store pairs the installer emits a second copy with a distinct marker per header register. Each marker must identify a unique move immediate. Restoring the original words must reproduce every byte of the original stencil. The reader validates each offset, opcode, arity and capture count, then substitutes the current SSA operand. The existing verifier checks the entire linked image, including the call displacements.

The [installer](host/build-lean4-sinter.sh) seeds the bank with a separate client covering dictionaries, iterators, formatting, parsers and error handling. Neither the seed's own declarations nor con-leche code are installed as library rows. The native archive uses `SINTX643`. The installer also retains the legacy cache. Its second entry point must replay byte-identically and show lifted, specialized and relocated hits.

## Cold verified compilation

The integrated build used `b523a5c`, the Lean 4.37.1 Linux distribution and hook sources at `1702e5b`. The compiler and fixtures built in 117.88 s. A private toolchain installation took 79.95 s and produced a 14 MiB x86-64 bank with 2,223 routes. Exact and residual keys may refer to one procedure.

| Library inputs | Mode | Wall s | User s | System s | Peak RSS KiB |
| --- | --- | ---: | ---: | ---: | ---: |
| 2,484 | Catalog with installed bank | 21.12 | 56.99 | 5.42 | 939,048 |
| 2,484 | Same catalog alone | 20.77 | 55.92 | 4.62 | 987,096 |
| 2,484 | Raw imports | 21.55 | 57.21 | 5.97 | 1,477,944 |
| 2,650 | Full installed catalog and bank | 21.98 | 59.73 | 6.51 | 978,840 |
| 2,650 | Full installed list, raw imports | 23.25 | 60.12 | 6.31 | 1,475,404 |

On the original input list the bank run finished 0.43 s ahead of raw imports and 0.35 s behind the catalog alone. The compiler reported 687 reads with the catalog and 3,046 without it. Procedure emission took 3.206 s with the bank, 3.175 s with only the catalog and 3.937 s raw. Reading the bank took 20.05 ms, excluding the concurrent compiler image check. **These measurements do not establish a consistent wall-time gain from stencils alone.** On two earlier builds the bank beat the catalog alone by 1.65 s and 0.72 s. On one earlier full-list comparison the bank trailed raw by 0.41 s. All runs reproduced the same library procedure counts and byte coverage. The fixed runtime changed by 81 bytes between revisions.

Each measurement used a fresh compiler process and existing input oleans. The benchmark retained all 186 project inputs in order. For the original 2,484 library inputs, the installed bank was copied unchanged beside a catalog built using the installer smoke program. The catalog-only control used an identical index in a directory without either bank. The second pair used the complete installed library list. Timing included startup, verification and writing the executable. It excluded source elaboration, installation and queue time. Filesystem caches and contention on the shared host were uncontrolled. No project compilation cache was supplied.

```bash
sinterc compile-olean --lib-list "$library_list" "${project[@]}" \
  --catalog "$catalog" --no-csimp --entry main --allow-partial \
  --fuel 2048 --exe --verify --jobs 16 --profile -o "$output"
```

The raw controls replaced `--catalog "$catalog"` with `--no-catalog`. Both manifests gave the same bank statistics. All five output files compared byte for byte. The benchmark catalog and both bank files retained their original digests throughout the comparison.

| Artifact | SHA-256 |
| --- | --- |
| Compiler | `cff7ed7ceb58772edb8a920318faed2f0cb1f479ba5a1dfad3a656f9dcaa084f` |
| Native bank | `6078c5f25b7f4a136a803a42e6ab42dfef5a55eb5e1c33192b1feb4b4791de2e` |
| con-leche executable | `76ad430ebbb9bcec8efe588d4bbe4341914bf8dfb827c7543a18a41ec7c6e991` |

## Verification

- **43/43 con-leche checks** passed against the reference compiler's executable. We compared stdout and exit status on 19 modules individually through two paths, both group runs, home lookup, reads with levels and a missing module. The suite ran on all three original-list modes and on the full installation. The full raw control compared identically to the full installation.
- **42/42 corpus cases verified** with [the corpus runner](tests/bench_corpus/run_corpus.py), one sample and one build sample, private case directories, reference results and both native certificates. The runner reported 40 PASS and two SLOW. The timing ratios were 3.157 for `persistent_rope_undo` and 3.368 for `earley_ambiguous_cfg`.
- **0 P0 findings** in the integrated audit of `Sinter.Cli`, `Sinter.Perceus.StructuredTest`, `Sinter.Perceus.TailModMonoidTest` and their imports. The audit covered 68,974 declarations including 28,667 theorems across 224 modules. An earlier unfiltered audit of the 432 built modules in the release directory found 0 P0 across 100,464 declarations including 45,620 theorems.
- The installer's second entry reused 200 of 221 library procedures and 47 of 48 lifted lambdas. [The separate client test](tests/run_stdlib_cache.sh) reused 61 of 72 library procedures, 17 of 19 lifted lambdas and 20 of 23 specialized workers, including 12 relocated rows. Mutated instructions with recomputed checksums failed machine-code verification. Compiler mismatch and truncation both produced byte-identical cold outputs.
- [The declaration cache tests](tests/decl_cache.py) passed on x86-64 and AArch64, including edited bodies and roots, truncated entries, fuel rejection and fast-mode isolation.

All builds and executable checks ran on Linux through the requested launcher. A guard sampled per-process high-water RSS during module builds. The integrated build peaked at 2,146,716 KiB. In a separate, wider build at `cd7d25f`, the guard stopped `DynamicPapBench` at 2,906,844 KiB (2.977 GB), the largest observed sample. The umbrella build did not complete. The audits above cover built modules only.

## Landed changes

- `a931bc8` carries the worker identity through erasure and optimization, binds it to the ABI in the cache and adds coverage instrumentation.
- `4a46d03` handles generated import entries and checked closure-header relocation.
- `cd7d25f` installs the expanded bank and checks cross-entry replay.
- `b523a5c` updates structured ANF fixtures and checks the exact promoted natural-number sum of 2^62 before and after the fold transformation. The subtraction counterexample remains in place.

No StageObligations contract changed. No proof placeholders, custom axioms or native decision shortcuts were added. The tracked tree and IP93 commit messages passed the requested hygiene scan. Four pre-existing messages matched in older history at `5cf2f01`, `862d3e4`, `1de915a` and `61d8a26`. Shared history was left intact.
