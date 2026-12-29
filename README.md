# Sinter

**Sinter** is a self-certified, zero-C-runtime native compiler, interactive Lean 4 metaprogrammed compilation workbench, hybrid `Perceus + Incinerator` non-moving memory manager, compositional capability linker, and isolated multi-vat + Vulkan 1.3 `GLCompute` runtime written and machine-checked in Lean 4 (`v4.37.1`).

Sinter compiles Lean 4 `.olean` v4 object graphs (and binary `KEnv` / `leanexport` DAGs), WebAssembly 2.0 (`wasm32` + `simd128` + `return_call`), sBPF, and dynamic hidden-class `Shape` programs directly into standalone Linux x86-64 ELF64 (`.so`) and Apple Silicon ARM64 Mach-O64 (`.dylib`) binaries—linking **zero `libc`**, **zero `libleanshared`**, **zero `mimalloc`**, and **zero C compiler or system linker output** into emitted target images.

Every proof module in `Sinter/` and `spv-proofs/` builds with **`0 sorry`**, **`0` custom axioms** (strictly standard `[propext, Classical.choice, Quot.sound]`, enforced on every public theorem by `#trjitt_verify_axioms`), **`0 bv_decide`**, and **`0 native_decide`**, with concrete binary certificates checked independently by external Lean 4 kernels (`con-ron --verified` and `nanoda_bin`).

---

## Architecture

```
  Lean 4 (.olean v4 / Live Lean.Environment / Binary KEnv DAG)
        │  • Direct compacted .olean v4 object-graph decoder (OleanGraph, OleanLower)
        │  • Proof-gated @[csimp] & Sort 0 / type-parameter erasure (LeanExpr, CicErasureSim)
        ▼
  ANF-Perceus Functional Middle-End
        │  • Call-pattern specialization (Optimize: checkAnfSpecialize_sound)
        │  • Fluet–Weeks contification & non-escaping tuple unboxing (UnboxContify: unboxContify_sound)
        │  • Associative Tail-Modulo-Monoid & O(1)-stack Nat.rec loops (TailModMonoid, NatRecLoop)
        │  • Fixed-point borrow inference + inline Perceus reset/reuse + COW Array/ByteArray
        │  • Split [rc_u32 | tag_u16 | scan_u8 | raw_u8] headers & destination-passing TMC loops
        │  • Hybrid Perceus (rc ≥ 1) + Ueno–Ohori Incinerator (rc = 0) 32 KiB TZCNT+BLSR segments
        ▼
  SinterSSA Flat 16-Byte/Op Lower IR (i64, IEEE-754 f32/f64, 128-bit v128 SIMD, WireQty.one tokens)
   ▲    │  • Dominator-scoped Acyclic E-Graph + UserAeRule hints (checkAeRewrite_evalModule_sound)
   │    │  • Backward-liveness pure SSA Dead-Code Elimination (checkDceSound_evalModule)
   │    │  • Masked power-of-two spatial SFI (ArenaView) + capability-gated r11/x16 Perceus heap
   │    │  • Bounded-slack ObservePt side-tables for fibers & cross-ISA live continuation
   │    ▼
   ├── WebAssembly 2.0 + simd128 + return_call Frontend (Wasm, WasmCfgSim)
   ├── Self-Hosted 1-Walk sBPF Verifier & Lowerer (SbpfBootstrap: 98.40 host insns/slot, 203 ELFs)
   └── Multi-Vat Capability Engine + LeanSpv SPIR-V 1.6 Tile Rasterizer + Vulkan 1.3 Host Contracts
        │
        ├──► x86-64 Emitter (ZellicX86) ──► checkNativeModuleX64   ──► ELF64 .so (0 DT_NEEDED)
        └──► ARM64 Emitter (LNSym Arm)  ──► checkNativeModuleArm64 ──► Mach-O64 .dylib (0 LC_LOAD_DYLIB)
```

| Subsystem | Modules & Primary Mechanized Theorems |
|---|---|
| **Core SSA & Float/SIMD** | `Sinter/Ir/{SinterSsa,Sem}.lean` (`decodeSlot_encodeSlot`, `ArenaView.maskedOff_in_bounds`, `stepState_tailCall_frames_eq`), `Sinter/Isa/FloatSimd.lean` (99-opcode IEEE-754 canonical-NaN & `v128` SIMD, `x86_paddusb70_pshufb_eq_wasmSwizzle`) |
| **Tier-2 E-Graph, DCE & Hints** | `Sinter/Opt/{AeGraph,AeGraphValSound,SsaDce}.lean` (`checkAeRewrite_evalModule_sound`, `checkDceSound_evalModule`), `Sinter/Hints/{Repr,Laws,AeRules,Regime}.lean` (word-packing & zero-tag niche `Option` unboxing, AoS $\leftrightarrow$ SoA columnar views, user monoid right-fold & 2-way parallel reduction laws, domain `UserAeRule`s, and blame-pinpointing `@[sinter_zero_alloc]` / `@[sinter_fbip]` / `ScratchPhase` checkers) |
| **Lean 4 Frontend & Interactive Workbench** | `Sinter/Frontend/{OleanGraph,OleanLower,OleanPlugin,LeanExport,LeanExpr,CompileEnv,Dictionary,NatRecLoop,Specialize,CicErasureSim}.lean`, `Sinter/Cli.lean` (`sinterc`), `Sinter/Elab/{Inspect,ScheduleCore,Schedule,LiveBench}.lean` (`1.07 ms` in-RAM `Environment → KEnv` reflection, `#sinter_xray`, `#sinter_why_alloc`, `#sinter_asm`, `#sinter_schedule`, `#sinter_eval_native`) |
| **ANF-Perceus, TMC & COW Arrays** | `Sinter/Perceus/{Anf,ObjectHeader,TmcAndLayout,TmcWitness,TaggedWord,ArrayLayout,ArrayCow,Optimize,UnboxContify,TailModMonoid,Scalar,RcSound,CheckPerceusSim,LowerSsaSim,HeapProgram}.lean` (`checkAnfSpecialize_sound`, `unboxContify_sound`, `tailModMonoid_sound`, `tmc_destination_passing_sound`, `checkPerceusModule_sound`, `eval_shared_set`, `eval_shared_push`) |
| **Unified `Perceus + Incinerator` Runtime & Effects** | `Sinter/Runtime/{Allocator,IncineratorOps,IncineratorGc,AllocatorChecks,ArrayChecks,DrainChecks,DomainEffects}.lean`, `Sinter/Builtins.lean` (18-entry zero-C runtime over 32 KiB `TZCNT + BLSR` leased bitmap segments, `rc = 0` zero-write shared DAGs `RcGuard.shared_no_write`, scanned-prefix drop bounds `scan_prefix_only`, bounded lazy drops + drain-before-clone `drain_preserves_aliases`, `ObservePt` one-shot algebraic effects, and linear `Domain` channels) |
| **Dual-ISA Backends, Containers & Certificates** | `Sinter/Backend/{RegAlloc,X64,Arm64}.lean`, `Sinter/Object/{Elf64Host,MachO64Host}.lean`, `Sinter/Cert/{CheckNative,DirectHeap,NativeIsaSim,CompositionalLink,ApexCorrectness}.lean` (`checkNativeModuleX64_sound`, `checkNativeModuleArm64_sound`, arbitrary-length straight-line `Arm` simulation & slot-replayed `ZellicX86` composition, dual-ISA spill simulation, Patterson–Ahmed `CCC` linking & re-entrant foreign opponent safety, `apex_functional_pipeline_forall_inputs_sound`, `apex_wasm_aegraph_forall_inputs_sound`) |
| **WebAssembly, Multi-Vat & Vulkan 1.3 GPU UI** | `Sinter/Frontend/{Wasm,WasmCfgSim}.lean` (`wasmMemAccess_spectre_v1_clean`, `structuredWasm_to_machSsa_eval_sound`), `Sinter/Vat/{Shape,MicroVat,Fork,Teleport,CompiledVatKernel}.lean` (`compiled_validateCap_eq_spec`, `compiled_revokeMembrane_eq_spec`, `teleport_observePt_live_equiv`), `Sinter/Ui/ComputeRaster.lean` (`Compositor.compositor_sound`), `Sinter/Gpu/VulkanHostApi.lean`, `spv-proofs/SinterUiRasterProof.lean` (`trusted_chrome_non_occludable`) |

---

## How to Use Sinter

### 1. Compile Lean 4 `.olean` Modules to Standalone Zero-C Libraries or `--load-dynlib` Plugins (`sinterc`)

```sh
lake build sinterc
mkdir -p build

# 1. Elaborate any Lean 4 source file to .olean v4:
lake env lean -o build/prog.olean tests/real_lean_prog.lean

# 2. Inspect constants or compile directly to certified zero-C .so (x86-64) and .dylib (ARM64):
.lake/build/bin/sinterc inspect-olean build/prog.olean
.lake/build/bin/sinterc compile-olean \
  "$(lake env lean --print-prefix)/lib/lean/Init/Prelude.olean" build/prog.olean \
  --entry real_scalar_bench --entry real_tree_bench \
  --name prog --out-dir build

# 3. Or emit an arena-free C-ABI plugin and load it directly into unmodified upstream `lean`:
.lake/build/bin/sinterc compile-olean build/prog.olean \
  --entry real_scalar_bench --plugin --out-dir build
lake env lean --load-dynlib=./build/libl_real__scalar__bench.so tests/real_lean_plugin.lean
```

- Pass `--allow-partial` when compiling operational `partial def` / `implemented_by` programs; `sinterc` records `containsPartialDefs=true` in the adjacent metadata sidecar so operational binaries are never conflated with total CIC certificates.
- Pass `--trusted-heap` on closed typed Lean modules linked with Sinter's runtime to enable pinned `r11` (x86-64) / `x16` (ARM64) `Arena 0` direct heap addressing (`0` view-table mask reloads).
- On macOS ARM64, ad-hoc sign emitted `.dylib` images once before `dlopen` (`codesign -s - -f build/libprog.dylib`).

### 2. Interactive White-Box Workbench & Schedules Inside Lean (`Sinter.Elab`)

Import `Sinter.Elab.LiveBench` in any Lean 4 file to inspect inferred borrows, Perceus reuse vs. allocation blame, step-by-step pass metrics, certified disassembly, and hard compile-time zero-allocation ratchets directly in Lean's InfoView (`1.07 ms` median in-RAM reflection, `0` disk files):

```lean
import Sinter.Elab.LiveBench

def twice (n : Nat) : Nat := n + n

#sinter_xray twice
#sinter_schedule twice do
  specialize (maxRounds := 4)
  unbox_contify
  perceus_borrows
  lower_ssa (tmc := true)
  aegraph
  assert_zero_alloc
  assert_spills_le 0
  emit_certified
#sinter_why_alloc twice
#sinter_asm twice
#sinter_eval_native twice 21
```

If a future edit introduces an unexpected heap box, `PAP` closure, or stack spill, `assert_zero_alloc` / `assert_max_pap` / `assert_spills_le` fails closed at that exact line during Lean elaboration.

### 3. Compile WebAssembly 2.0 (`.wasm` + `simd128` + `return_call`) to Zero-C `.so` / `.dylib`

```sh
.lake/build/bin/sinterc compile-wasm my_kernel.wasm --name my_kernel --out-dir build
```

### 4. Run Verification & Benchmark Gates

```sh
# Build all library, hint, certificate, and CLI targets:
LEAN_NUM_THREADS=2 lake build Sinter sinterc Sinter.Elab.LiveBench

# Direct .olean -> sinterc -> zero-C native gate (Linux x86-64 & macOS ARM64):
bash tests/run_olean_selfhost_gate.sh

# Interactive Lean InfoView workbench + --load-dynlib gate:
bash tests/run_interactive_workbench_gate.sh

# Official upstream Lean 4 tests/compile_bench suite (9 benchmarks):
bash tests/run_lean4_compile_bench.sh compile build/cbench

# 10-module Tier 1-4 functional/symbolic/self-hosted macrobenchmark suite:
bash tests/run_macrobench_suite.sh

# Wasm 2.0 + SIMD128 (10,010-module Wasmtime diff-fuzz + Cranelift benchmark), sBPF (203 ELFs), and native Vat gates:
bash tests/run_wasm_gate.sh
bash tests/run_sbpf_gate.sh
bash tests/run_vat_native_gate.sh build/vat
```

---

## Performance vs. Upstream Lean 4 (`leanc -O3`) & Wasmtime Cranelift

All timings below are **7-run medians** in milliseconds. Linux execution benchmarks ran on **AMD Zen 5** (`Ryzen AI 9 HX PRO 370`, pinned core, `performance` governor); Linux compilation timings ran on the remote **AMD EPYC-Milan** builder (`dregg-burst`). Every Sinter library has `0` `DT_NEEDED` / `0` external `LC_LOAD_DYLIB` entries and matches `leanc -O3` outputs byte-for-byte.

### 1. Compile + Link + Dual-ISA Certificate Speed (Upstream `leanprover/lean4/tests/compile_bench`)

*Pipeline boundary:* `Upstream Total` runs `lean --c -Dcompiler.postponeCompile=false` + `leanc -O3 -DNDEBUG` (producing **one** x86-64 ELF linked against `libleanshared` and `libc`). `Sinter Total` runs `lean -o` (`.lean → .olean`) + `sinterc compile-olean --allow-partial`, which compiles, **in-kernel certifies**, and writes **both** a standalone x86-64 ELF64 `.so` and an ARM64 Mach-O64 `.dylib`. `sinterc Alone` measures post-elaboration `.olean → certified .so + .dylib`.

| Upstream Benchmark | `Upstream Total` (`lean --c` + `leanc -O3`) | `Sinter Total` (`lean -o` + `sinterc`) | **`sinterc` Alone** (`.olean → .so + .dylib`) | Full-Build Ratio (`Sinter / leanc`) |
|---|---:|---:|---:|---:|
| `nat_lit` | `480.66 ms` | **`236.68 ms`** | **`58.91 ms`** | **`0.492×` (`2.03×` faster)** |
| `binarytrees.st` | `560.44 ms` | **`277.24 ms`** | **`63.57 ms`** | **`0.495×` (`2.02×` faster)** |
| `qsort` | `628.05 ms` | **`315.29 ms`** | **`83.58 ms`** (`197.1 ms` w/ `Prelude.olean`) | **`0.502×` (`1.99×` faster)** |
| `rbmap` | `603.45 ms` | **`315.64 ms`** | **`105.89 ms`** | **`0.523×` (`1.91×` faster)** |
| `deriv` | `698.89 ms` | **`369.67 ms`** | **`128.34 ms`** | **`0.529×` (`1.89×` faster)** |
| `const_fold` | `598.23 ms` | **`319.94 ms`** | **`87.84 ms`** | **`0.535×` (`1.87×` faster)** |
| `rbmap_checkpoint` | `655.21 ms` | **`359.63 ms`** | **`117.25 ms`** | **`0.549×` (`1.82×` faster)** |
| `rbmap_fbip` | `611.00 ms` | **`344.47 ms`** | **`117.79 ms`** | **`0.564×` (`1.77×` faster)** |
| `unionfind` | `851.69 ms` | **`494.95 ms`** | **`205.59 ms`** | **`0.581×` (`1.72×` faster)** |

### 2. Executed Runtime on AMD Zen 5 (`PerceusBench`, Upstream `compile_bench`, and Tier 1–4 `macrobench`)

| Suite & Workload | Scale / Verification Check | Sinter (`ms`) | `leanc -O3` (`ms`) | `Sinter / leanc` |
|---|---|---:|---:|---:|
| `compile_bench` `nat_lit` | `1,000` literal fold (`0` `libleanshared` init) | **`0.329`** | `1.592` | **`0.21×` (`4.84×` faster)** |
| `compile_bench` `rbmap_fbip` | `2,000` FBIP tree ops (`53,668` Perceus resets) | **`0.744`** | `1.790` | **`0.42×` (`2.40×` faster)** |
| `macrobench` `liasolver` | 50×50 integer system + Fourier–Motzkin | **`2.089`** | `4.789` | **`0.44×` (`2.29×` faster)** |
| `PerceusBench` `SymAst` | `2,047`-node AST × `200` rounds (`409,400` reuses) | **`0.884`** | `0.694` | **`1.27×`** |
| `macrobench` `selfhost_sinter_pass` | **10,000 SSA + 10,000 CIC kernel declarations** | **`99.877`** | `75.222` | **`1.33×`** |
| `macrobench` `rbtree_del` | `100,000` inserts + `25,000` deletions | **`33.337`** | `20.927` | **`1.59×`** |
| `PerceusBench` `RBMap` | `1,024` keys × `20,000` updates (`306,724` reuses, `0` fresh allocs) | **`1.364`** | `0.811` | **`1.68×`** |
| `macrobench` `treemap` | `50,000` AVL map operations | **`66.221`** | `37.450` | **`1.77×`** |
| `compile_bench` `const_fold` | Depth-15 expression reassociation & fold (`278,527` resets) | **`6.463`** | `3.634` | **`1.78×`** |
| `compile_bench` `rbmap` (`--trusted-heap`) | `100,000` inserts (`4,229,104` Perceus resets) | **`36.689`** | `19.189` | **`1.91×`** |
| `macrobench` `hashmap` | `100,000` COW hash-table ops | **`35.467`** | `18.176` | **`1.95×`** |
| `compile_bench` `deriv` | Depth-7 symbolic differentiation (`99,114` resets) | `5.347` | `2.565` | `2.08×` |
| `macrobench` `phashmap` | `25,000` persistent bitmap HAMT ops | `26.537` | `11.011` | `2.41×` |
| `PerceusBench` `SelfPerceus` | `100` arms × `1,000` rounds (`301,000` reuses) | `7.923` | `3.273` | `2.42×` |
| `compile_bench` `qsort` (`--trusted-heap`) | `6,400` array sorts (`1` final buffer, `0` forced clones) | `20.907` | `7.420` | `2.82×` |
| `macrobench` `knuth_bendix` | 150-step LPO term rewrite completion | `15.725` | `5.019` | `3.13×` |
| `macrobench` `bdd_sat` | ROBDD + DPLL 7-in-6 pigeonhole UNSAT | `28.467` | `8.036` | `3.54×` |
| `compile_bench` `binarytrees.st` | Depth-14 cold tree alloc/teardown (`3.22M` fresh nodes) | `100.723` | `18.492` | `5.45×` |
| `compile_bench` `unionfind` | `70,000` `ExceptT (StateT Id Array)` ops (`ok 69000`) | `210.499` | `21.509` | `9.79×` |

*Where the remaining `2×–9.8×` runtime gaps come from:*
1. **Cross-call 1-word return ABI on monad stacks (`unionfind`):** Non-inlined recursive functions return a single 64-bit word (`rax`/`x0`), so `ExceptT (StateT Id ufData)` still allocates `(Except × ufData)` pairs across recursive calls instead of returning 2–3 registers.
2. **Out-of-line segmented allocation on pure cold-allocation benchmarks (`binarytrees.st`) & borrowed array reads (`hashmap`, `phashmap`):** Inlining the 4-instruction `TZCNT + BLSR` 64-slot word lease into `ctorBox`, inline borrowed `arrayGet`, scalar-type RC elision across calls, and SSA live-range splitting + dominator-tree chordal register allocation are actively closing these paths.

### 3. WebAssembly 2.0 + `simd128` vs. Wasmtime `52.0.1` Cranelift `-O3` (Zen 5)
- **Tier-1 Compile Cost:** **`57.90` host x86-64 instructions per Wasm op** under Callgrind (`0` `malloc`/`free`), **`0` divergences across `10,010` differential-fuzz `.wasm` modules**, `4,983` declarations verified in `con-ron --verified` and `nanoda_bin`.
- **`#![no_std]` Rust SIMD Kernels:** `flexbox_layout` **`1,449.4 ns` vs. `1,652.8 ns` (`0.877×`)**, `lz4_parser` **`1,287.6 ns` vs. `1,233.7 ns` (`1.044×`)**, `blake3_simd` **`8,357.0 ns` vs. `7,707.9 ns` (`1.084×`)** *(note: Wasmtime's C API includes `~150–220 ns` of `wasmtime_func_call` entry overhead vs. Sinter's direct SysV ABI call)*.

---

## Trust Boundary & Verification Scope

To keep what is kernel-proved strictly distinct from what is empirically tested:

- **Trusted Computing Base of Certified Binaries:** Lean 4's kernel (and external checkers `con-ron --verified`, `nanoda_bin`), the ISA/GPU specifications (`ZellicX86`, LNSym `Arm`, `LeanSpv`), the top-level certificate predicates (`checkNativeModule*`, `checkStandaloneHostElf64`, `checkStandaloneMachO64`), and the OS/driver loader (`mmap`/`dlopen`/Vulkan).
- **Load-Path Validators vs. Subset Simulation Proofs:**
  - Every `sinterc` compilation runs `Optimize` trace replay (`checkAnfSpecialize_sound`), `UnboxContify` (`unboxContify_sound`), `TailModMonoid` (`tailModMonoid_sound`), `AeGraph` (`checkAeRewrite_evalModule_sound`), `SsaDce` (`checkDceSound_evalModule`), `checkModuleWf` (`ArenaView.maskedOff_in_bounds`), and `checkNativeModuleX64` / `checkNativeModuleArm64` (per-instruction backward liveness non-aliasing, bank/spill bounds, template byte partitions, and `observeTable` coverage).
  - `ApexCorrectness` composes universal input-quantified vertical theorems (`apex_functional_pipeline_forall_inputs_sound`, `apex_wasm_aegraph_forall_inputs_sound`) across the mechanized simulation subsets (`CicErasureSim`, `CheckPerceusSim`, `LowerSsaSim`, `WasmCfgSim`), while `NativeIsaSim` proves universal straight-line `Arm` execution, slot-replayed `ZellicX86` execution, and 32-slot dual-ISA spill execution.
  - General operational compilation (`--allow-partial`, `OleanLower` recursion recovery, multi-block/vector ISA machine stepping) is outside the universal end-to-end CIC theorem and is validated by `CheckNative` binary certificates plus differential execution against `leanc -O3` and Wasmtime `52.0.1`.

---

## Comparison with CakeML & Pancake

[CakeML](https://cakeml.org/) (Kumar et al. POPL'14; Tan et al. JFP'19) and its systems frontend [Pancake](https://cakeml.org/pancake.html) (Åman Pohjola et al. PLOS'23; `arXiv:2501.08249`) are the gold-standard verified functional and systems compilers in HOL4:

| Dimension | CakeML (HOL4) | Pancake (HOL4 → CakeML `WordLang`) | Sinter (Lean 4.37.1) |
|---|---|---|---|
| **End-to-End Proof & Bootstrap Maturity** | **Complete** whole-compiler functional big-step refinement (source → 12 IRs → 5 ISAs, diverging I/O traces, static stack bounds) + in-logic HOL4 bootstrap (Myreen 2021) | **Complete** end-to-end refinement (`panLang → crepLang → loopLang → WordLang → machine bytes`) + static stack-overflow absence | **Certificate-checked load path** (`Optimize`, `UnboxContify`, `TailModMonoid`, `AeGraph`, `SsaDce`, `checkModuleWf`, `CheckNative`) + universal subset theorems (`ApexCorrectness`, `NativeIsaSim`); full multi-block ISA simulation & self-bootstrap in progress |
| **Source Language & Proofs-in-Source** | Impure SML dialect (Hindley–Milner; program proofs written externally over deep AST embeddings in HOL4) | Untyped imperative C-lite (words, code pointers, flat structs; `0` polymorphism, `0` ADTs, `0` closures) | **Dependently typed Lean 4** (specifications, proofs, and executable code live in one language; `.zero`-quantity `Prop`/type indices erase to `0` runtime bits) |
| **Memory Management** | Stop-the-world copying / generational tracing GC in `DataLang`/`StackLang` | Statically allocated fixed memory only (`0` `malloc`/`free`, `0` dynamic structures) | **Unified spectrum:** `--no-runtime` zero-heap mode, **Perceus** `rc == 1` in-place reuse + split `[Ptrs \| Raw]` headers + `TMC`, and **non-moving `Incinerator`** 32 KiB `TZCNT + BLSR` segments + `rc = 0` zero-write shared DAGs (`0` moving-GC pauses or `CAMLparam` FFI roots) |
| **Low-Level IR, SIMD & GPU** | Tree-structured scalar `WordLang` (loops compiled to tail calls; `0` SIMD vectors) | Shares scalar `WordLang` → `StackLang` → `LabLang` (`0` SIMD vectors) | Flat 16 B/op **`SinterSSA`** CFG (`i64`, IEEE-754 `f32`/`f64`, **99-opcode `v128` SIMD**, `lock orq`/`ldaxr-stlxr` atomics, `ObservePt` fibers/cross-ISA OSR) + **`LeanSpv` SPIR-V 1.6** & **Vulkan 1.3** host contracts |
| **Linking, FFI & Inline Tuning** | Closed-world whole-program binary parameterized by a deterministic `io_event` FFI oracle | Closed-world binary + `ExtCall` C FFI shims (`2501.08249` adds shared-memory `LabLang` ops) | Standalone `.so`/`.dylib` & `--load-dynlib` plugins, **Spectre-v1 masked `ArenaView` SFI**, **Patterson–Ahmed `CCC` linking** against arbitrary re-entrant foreign opponents, and **interactive `#sinter_xray` / `#sinter_schedule` + `Sinter.Hints`** inside Lean |

---

## License

Copyright (C) 2026 Ember and contributors.

Sinter is free software: you can redistribute it and/or modify it under the terms of the **GNU Affero General Public License as published by the Free Software Foundation, version 3 of the License (`AGPL-3.0-only`)**. See [LICENSE](LICENSE) for the full license text.
