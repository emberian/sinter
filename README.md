# Sinter

**Sinter** is a self-certified, zero-C-runtime native compiler, multi-language capability linker, hybrid `Perceus + Incinerator` non-moving memory manager, and isolated capability-vat + GPU compute UI runtime written and machine-checked in Lean 4.

In metallurgy, *sintering* fuses distinct materials directly into solid metal under pressure without melting them into liquid. Sinter fuses computational Lean 4 kernel environments, WebAssembly 2.0 (`wasm32` + `simd128` + `tail-call`), sBPF, dynamic hidden-class `Shape` programs, and SPIR-V 1.6 `GLCompute` shaders directly into standalone x86-64 ELF64 (`.so`) and ARM64 Mach-O64 (`.dylib`) machine images—linking **zero `libc`**, **zero `libleanshared`**, **zero `mimalloc`**, and **zero LLVM or C compiler output** into emitted target binaries.

Every proof module is verified with **`0 sorry`**, **`0` custom axioms** (`propext`, `Classical.choice`, `Quot.sound` only, enforced on every public theorem by `#trjitt_verify_axioms`), **`0 bv_decide`**, and **`0 native_decide`**, and exported proof environments are checked by two independent external Lean 4 kernels (`con-ron --verified` and `nanoda_bin`).

---

## Architecture Overview

Sinter separates constructor-level memory management from flat word/SIMD register code generation across two explicit IR tiers, backed by in-kernel binary emission certificates and compositional multi-language boundary seals:

```
  Lean 4 Kernel DAG (MACHKENV / .ndjson / .olean v4)
        │  cic_erasure_simulation_sound (βδ⍳, Quot.lift, proof-gated @[csimp])
        ▼
  ANF-Perceus Upper IR (tagged 63-bit scalars, boxed RC cells, closures, COW slices)
        │  checkAnfSpecialize_sound ──► unboxContify_sound ──► checkPerceusModule_sound
        │  + Perceus reset/reuse + Hybrid Ueno–Ohori Incinerator 32 KiB TZCNT+BLSR slabs
        │  + LowerSsaSim (Scalar region & ANF → SinterSSA CFG operational simulation)
        ▼
  SinterSSA Flat 16-Byte/Op Lower IR (i8..i128, IEEE-754 f32/f64, 128-bit v128 SIMD)
   ▲    │  • WireQty.one linear arena tokens & branchless power-of-two spatial SFI
   │    │  • Coarse bounded-slack ObservePt side-tables (< 15 µs live cross-ISA OSR)
   │    │  • Tier-2 Dominator-Scoped Acyclic E-Graph (checkAeRewrite_evalModule_sound)
   │    ▼
   ├── WebAssembly 2.0 + simd128 + return_call Frontend (structuredWasm_to_machSsa_eval_sound)
   ├── Self-Hosted 1-Walk sBPF Verifier & Lowerer (98.40 host insns/slot, 203 ELFs)
   └── Dynamic Hidden-Class Shape Vats + Linear-Token ShapeGuards + ObservePt Fibers
        │
        ├──► SysV AMD64 Emitter (ZellicX86) ──► checkNativeModuleX64 ──► Standalone ELF64 .so (0 DT_NEEDED)
        └──► AArch64 / Darwin Emitter (Arm) ──► checkNativeModuleArm64 ──► Standalone Mach-O64 .dylib (0 LC_LOAD_DYLIB)
```

| Directory / Module | Role & Primary Mechanized Guarantees |
|---|---|
| `Sinter/Ir/{SinterSsa,Sem}.lean` | Flat `16 B`/op `(w0, w1 : UInt64)` SSA IR (`decodeSlot_encodeSlot`), linear `WireQty.one` arena tokens, branchless power-of-two masked spatial confinement (`ArenaView.maskedOff_in_bounds`), constant-frame `tailCall` (`stepState_tailCall_frames_eq`), and `ObservePt` state snapshots |
| `Sinter/Isa/FloatSimd.lean` | Bit-exact IEEE-754 `f32`/`f64` arithmetic, canonical-NaN (`0x7FC00000` / `0x7FF8000000000000`) & signed-zero `min`/`max`, 99-opcode `v128` SIMD (`x86_paddusb70_pshufb_eq_wasmSwizzle`, `step_neon_and16b`, `step_neon_eor16b`) |
| `Sinter/Opt/{AeGraph,AeGraphValSound}.lean` | Dominator-scoped Acyclic E-Graph (`optimizeAeGraph`, `checkAeRewrite`, `checkAeRewriteStrict`) with full `evalModule` value, trap, and arena outcome equivalence (`checkAeRewrite_evalModule_sound`) |
| `Sinter/Backend/{RegAlloc,X64,Arm64}.lean` | Backward-liveness linear-scan GPR + 128-bit SIMD allocator with Poletto–Sarkar eviction and cycle-breaking parallel-move scheduling; x86-64 (`ZellicX86`, `step_x64_and64_rax_mem_r15`) and Apple/Linux ARM64 (`Arm`, `physGprOf_ne_x18`, `step_arm64_and64_x13_x14`) emitters |
| `Sinter/Object/{Elf64Host,MachO64Host}.lean` | Standalone zero-dependency `EM_X86_64` ELF64 `ET_DYN` (`.so`) and `CPU_TYPE_ARM64` Mach-O64 `MH_DYLIB` (`.dylib`, `LC_DYLD_EXPORTS_TRIE` for `dyld4`) shared-object writers |
| `Sinter/Cert/{CheckNative,NativeIsaSim,CompositionalLink,ApexCorrectness}.lean` | Per-instruction liveness & byte-stream binary certificate verifiers (`checkNativeModuleX64_sound`, `checkNativeModuleArm64_sound`), multi-step `ZellicX86`/`Arm` operational machine simulation (`native_x64_straightline_alu_simulates`, `native_arm64_straightline_alu_simulates`), Patterson–Ahmed `CCC` linking & `RichWasm`-style re-entrant opponent safety (`robust_reentrant_foreign_context_safety`), and composed apex theorems |
| `Sinter/Frontend/{LeanExport,LeanExpr,CicErasureSim,Specialize,OleanGraph,OleanLower,OleanPlugin}.lean` | Binary `MACHKENV` postorder DAG slab codec (`deserializeKEnvDag_serializeKEnvDag`), proof-gated `@[csimp]` computational erasure, forward CIC $\to$ pure ANF simulation (`cic_erasure_simulation_sound`), and direct Lean 4.37.1 `.olean` v4 object-graph decoding and `--load-dynlib` C-ABI plugin emission (`mangleLeanSymbol_injective`) |
| `Sinter/Perceus/{Anf,Optimize,UnboxContify,Scalar,RcSound,CheckPerceusSim,LowerSsaSim}.lean` | Constructor-level `ANF-Perceus`, trace-validated call-pattern specialization (`checkAnfSpecialize_sound`), Fluet–Weeks contification & non-escaping box elimination (`unboxContify_sound`), connected multi-variable Perceus linear/borrow validation (`checkPerceusModule_sound`, `compile_sound`), and `Scalar`/CFG lowering simulation (`LowerSsaSim`) |
| `Sinter/Runtime/{Allocator,IncineratorGc,IncineratorRuntime,IncineratorFastInline,DomainEffects}.lean` | Bounded-budget lazy drop queue (`drainDropsSpec_steps_le_maxSteps`); hybrid Perceus (`rc ≥ 1`) + Ueno–Ohori `Incinerator` (`rc = 0` zero-atomic shared/cyclic) 32 KiB non-moving bitmap collector (`incinerator_satb_never_reclaims_live`), 64-slot `TZCNT + BLSR` register-batched word leases (`wordLease_commit_and_flush_exact`) & `v128` SIMD sweeps; and OCaml-5-style `ObservePt` algebraic effect fibers + zero-STW multi-core `Domain`s (`domainRun_preserves_disjoint_owned`) |
| `Sinter/Frontend/{Wasm,WasmCfgSim}.lean` | Total WebAssembly 2.0 (`wasm32` + `simd128` + `return_call`) parser, validator, reference `WasmSem`, Spectre-v1-clean masked compiler (`wasmMemAccess_spectre_v1_clean`), and structured multi-block CFG simulation (`structuredWasm_to_machSsa_eval_sound`) |
| `Sinter/Vat/{Shape,MicroVat,Fork,Teleport,CompiledVatKernel}.lean` | 64-bit NaN-boxed `DynVal`, hidden-class `Shape` DAGs, C4 `[primary, around]` flat vtables, linear-token `ShapeGuard` across-call safety (`shapeGuard_linear_tok_sound`), cycle-free SIMD SoA UI arenas, unboxed 64-bit `CapHandle`s, transitive `MembraneBank` revocation, 32-way COW `Fork`, and `"MVAT"` v2 cross-ISA `ObservePt` live teleportation (`teleport_observePt_live_equiv`) |
| `Sinter/Ui/ComputeRaster.lean`, `Sinter/Gpu/VulkanHostApi.lean`, `spv-proofs/SinterUiRasterProof.lean` | Dirty-cone SoA Flexbox layout; `LeanSpv`-verified SPIR-V 1.6 `GLCompute` Wave32 tile-binning & fine-raster shaders with non-occludable trusted system chrome (`SinterTileFineRaster.verified`, `trusted_chrome_non_occludable`); and mechanized Vulkan 1.3 `VK_KHR_synchronization2` (`VUID-03900`), Timeline Semaphore, and `OpAtomicIAdd` worklist host contracts |

---

## Performance vs. Upstream Lean 4, Wasmtime Cranelift & `mimalloc`

Benchmarks ran on **AMD Zen 5** (`Ryzen AI 9 HX PRO 370` pinned at `4.0 GHz`, Linux, `RADV STRIX1` Vulkan 1.3) and **Apple M2 Max** (`ARM64` macOS). All Sinter target libraries are standalone `.so`/`.dylib` images with `0` external dynamic library dependencies (`0` `DT_NEEDED`, `0` external `LC_LOAD_DYLIB`s).

### 1. Sinter vs. Upstream Lean 4 (`lean -c` + `leanc -O3`): Compile Time & Executed Runtime
Measured across the 33-procedure functional Lean 4 suite (`perceus_bench.sinterkv`, `19,377 B` binary kernel DAG slab; `6,510` exported certificate declarations verified by `con-ron --verified` and `nanoda_bin`):

#### A. Backend Compile + Link Latency (`KEnv → .so` vs. `lean -c` + `leanc -O3`, x86-64 Linux)
*Scope note:* Sinter's `20.11 ms` starts **after** Lean parsing, elaboration, and kernel typechecking (ingesting the pre-exported `19,377 B` `KEnv` binary DAG slab directly into `ANF-Perceus → SinterSSA → ELF64 .so` in memory), whereas `lake env lean -c` (`582.63 ms`) includes `lake env` process startup, `Init` `.olean` loading, `.lean` parsing/elaboration, and LCNF-to-C emission, followed by `leanc -O3` (`416.44 ms` for `.so`, `558.53 ms` for executable) running `clang -O3` and system `ld`. Comparing strictly post-elaboration native backend + link steps (`20.11 ms` vs. `416.44 ms` `leanc -O3 -shared`) is **`20.7×`** (`49.7×` against the full `lake env lean -c + leanc -O3 -shared` command):

| Pipeline Stage | What Runs | Output | Latency | Backend Ratio (vs. `leanc -O3 -shared`) |
|---|---|---|---:|---:|
| **Sinter Direct Native Backend** | `KEnv` binary DAG → `ANF-Perceus` → `SinterSSA` → x86-64 `ELF64 .so` (`0` C, `0` `clang`, `0` `ld`) | `36,960 B` `.so` (`33` procs, `0` `DT_NEEDED`) | **`20.11 ms`** | **`20.7×` faster** (`49.7×` vs. `lean -c + leanc`) |
| **Sinter Dual-ISA + In-Kernel Cert Check** | **Both** x86-64 `.so` & ARM64 `.dylib` **+** `checkModuleWf` + `checkNativeModule(X64+Arm64)` + ELF/Mach-O checks | `.so` + `.dylib` + machine-code proofs | **`160.62 ms`** | **`2.6×` faster** (certifying **2 ISAs**) |
| **Upstream `leanc -O3 -shared` (C → `.so`)** | `clang -O3 -shared -fPIC` + system `ld` on emitted `perceus_leanc_ref.c` | `.so` (links `libleanshared` + `libc`) | `416.44 ms` | `1.00×` |
| **Upstream `lake env lean -c` + `leanc -O3`** | Source parse/elaborate/C-emit (`582.63 ms`) + `leanc -O3` (`.so`: `416.44 ms` / exe: `558.53 ms`) | `.so` / exe (`libleanshared` + `mimalloc`) | `999.07 ms` / `1,141.17 ms` | — |

#### B. Executed Runtime, Perceus Allocation Invariants & Bounded Lazy Drop Latency
| Workload | Memory & Output Invariant (Bit-Identical Across x86-64, ARM64 & `leanc`) | Sinter x86-64 `.so` | Sinter ARM64 `.dylib` | Upstream `leanc -O3` (`x86-64`) |
|---|---|---:|---:|---:|
| **1. Persistent `RBMap` (`1,024` keys, `20,000` updates)** | **`0` fresh heap allocs on update**, **`0 B` bump growth**, **`306,724` in-place Perceus reuses**, `sum = 531968` | `15.84 ms` | `18.44 ms` | **`0.98 ms`** |
| **2. Symbolic AST Rewriter (`2,047` nodes, `200` rounds)** | `eval = 517420348`, `2,047` initial allocs, **`411,447` in-place Perceus reuses** (`0` steady-state allocs) | `9.13 ms` | `11.00 ms` | **`0.76 ms`** |
| **3. Mini CIC Typechecker (`5,000` derivations)** | `verified = 5000/5000` (universe-poly, `Quot.mk`/`Quot.lift`, proof-gated `@[csimp]`, `Acc.rec` `whnf`) | `3.25 ms` | `2.75 ms` | **`0.23 ms`** |
| **4. Self-Hosted `ANF-Perceus` Pass (`100` arms × `1,000` rounds)** | `score = 1100000`, **`602,000` self-hosted AST cell reuses** | `26.58 ms` | `30.26 ms` | **`3.67 ms`** |
| **5. `100,000`-Node Bounded Lazy Drop (`budget = 64/tick`)** | `100,000 / 100,000` nodes freed in `1,563` ticks (`0` leaks, `0` cascading free-storm pauses) | **`root_drop = 0.23 µs`**, tick **`p99 = 1.10 µs`** (`max = 6.58 µs`) | **`root_drop < 0.1 µs`**, tick **`p99 = 2.00 µs`** (`max = 2.00 µs`) | Unbounded recursive `lean_dec` free-storm |

*Why `leanc + clang -O3` currently executes `~7–16×` faster on Workloads 1–4 (and what we are actively optimizing):* Sinter achieves `0` steady-state heap allocations via Perceus `reset`/`reuse`, but `Sinter/Perceus/Anf.lean` currently emits out-of-line `SinterSlot.call` procedure calls to the `Sinter/Runtime/Allocator.lean` helpers (`dup`, `drop_lazy`, `reset_obj`, `reuse_or_alloc`) on every constructor match/allocation rather than inlining the 2-instruction `isTaggedScalar` / `rc == 1` header fast-path into the caller (compare Section 2 below, where inlining the `TZCNT + BLSR` fast-path sped cold-tree allocation up by **`5.14×`** to beat `mimalloc` by `2.02×`).

---

### 2. Hybrid `Perceus + Incinerator` Native Runtime vs. Lean 4.37.1 `mimalloc` & Atomic RC
3-process median measurements across `24,576` randomized bitmap checks, `101 × 1,000,000`-slot cyclic collections (`375k` dead cyclic objects reclaimed, `500k` live cyclic diamonds + `125k` local Perceus cells preserved), `524,288`-node concurrent 2-mutator deletion stress during `Mark`, Valgrind Memcheck (`0` errors/leaks), and macOS TSan/ASan/UBSan:

| Workload | Policy Comparison | Zen 5 (`ns/op`) | Apple M2 Max (`ns/op`) | Speedup |
|---|---|---:|---:|---|
| **8-Thread Shared Immutable DAG (`10M` ops)** | `Incinerator` `rc = 0` zero-write vs. `LOCK XADD` / `LDADDAL` atomic RC | **`0.48 ns`** vs. `21.96 ns` | **`0.20 ns`** vs. `15.21 ns` | **`45.84×` / `77.91×`** |
| **Cold Fresh 1M-Node Tree (`0` `reuse`, `TZCNT + BLSR` 64-slot word lease)** | `IncineratorFastInline` (`98.4%` inline hit rate) vs. Lean `mimalloc` (`mi_malloc`/`mi_free`) | **`6.90 ns`** vs. `13.94 ns` (`malloc`: `40.39 ns`) | **`7.77 ns`** vs. `8.96 ns` (`malloc`: `20.01 ns`) | **`2.02×` / `1.15×`** (`5.86×` / `2.58×` over system `malloc`) |
| **RB-Map Functional Updates (`100k` ops)** | Perceus `rc == 1` `reuse` (`0` fresh allocs) vs. Lean `mimalloc` | **`53.41 ns`** vs. `102.94 ns` | **`52.03 ns`** vs. `95.42 ns` | **`1.93×` / `1.83×`** (`6.8×` / `3.2×` lower RSS) |
| **512-Slot Segment Bitwise Sweep (`101M` slots)** | `sinter_incin_sweep_segment512` / `v128` SIMD (`1,954` × 32 KiB segments) | **`0.025 ns/slot`** (`12.8 ns/seg`) | **`0.074 ns/slot`** (`37.7 ns/seg`) | `40B` / `13.6B` slots/s |

*(Tradeoff note: on the cold 1M-node 32 B tree, 32 KiB aligned non-moving segments hold 512 slots = 16 KiB of payload per segment, using higher peak RSS than `mimalloc` (`63.5 MB` vs. `49.1 MB` on Zen 5).)*

---

### 3. WebAssembly 2.0 + `simd128` vs. Wasmtime `52.0.1` Cranelift `-O3` (`4.0 GHz` Zen 5)
- **Tier-1 Compile Cost:** **`57.90` x86-64 host instructions per Wasm op** under Callgrind (`0` `malloc`/`free` calls), with **`0` divergences across `10,010` random and spec-edge `.wasm` modules** tested against Wasmtime `52.0.1`; `4,983` exported certificate declarations accepted by `con-ron --verified` and `nanoda_bin`.
- **Self-Hosted sBPF Verifier + Lowerer (`libsinter_sbpf.{so,dylib}`):** **`98.40` x86-64 host instructions per sBPF slot** under Callgrind (`0` `malloc`/`free` delta), **`0` mismatches across 203 ELF programs (`6,596,156` slots)** on both x86-64 Linux and ARM64 macOS (`3,841` certificate declarations accepted by `con-ron --verified` and `nanoda_bin`).

| `#![no_std]` Rust Wasm Kernel | Workload per Call | Sinter Tier-2 | Wasmtime Cranelift `-O3` | Ratio |
|---|---|---:|---:|---:|
| `blake3_simd.rs` | `64` blocks (`4 KiB` `v128` 7-round compress) | `8,357.0 ns` | `7,707.9 ns` | `1.084×` |
| `flexbox_layout.rs` | `1,024` SoA `f32x4` items (`256` vector iters, 7 args) | `1,449.4 ns` | `1,652.8 ns` | `0.877×` |
| `lz4_parser.rs` | `16 KiB` `i8x16_eq` + `i8x16_bitmask` + `popcnt` (`12.7 GB/s`) | `1,287.6 ns` | `1,233.7 ns` | `1.044×` |

*Methodology note:* Sinter emits a direct SysV AMD64 C-ABI function (`0` trap-trampoline setup because spatial SFI is an inline bitwise `AND`), whereas Wasmtime's C API enters through `wasmtime_func_call` (`~150–220 ns` per call of `wasmtime_val_t[]` marshaling and trap-handler entry). On `8.36 µs` `blake3_simd` calls the trampoline share is `< 2%`; discounting trampoline overhead on the `~1.3–1.6 µs` calls puts pure inner-loop execution at `~1.00×` (`flexbox_layout`) and `~1.18×` (`lz4_parser`) of Cranelift `-O3`.

---

### 4. Native vat and compositor gate

`Sinter/Vat/CompiledVatKernel.lean` builds one SinterSSA module for both
architectures. The Linux emitter creates the scene, a small evaluator oracle,
the two standalone libraries and a Lean certificate for the concrete text
and allocation witnesses. The gate times only the dynamically loaded tick.
Each frame advances 100 phases, checks the selected delegated handles, scans
50,000 rows in topological order and appends damage commands. A paint-only
parent keeps its cached layout. Hashing all logical arena bytes and rasterizing
the final damage tape are separate from the tick timing.

```sh
# Linux x86-64
bash tests/run_vat_native_gate.sh vat-artifacts
# Apple Silicon, after copying the same artifact directory
bash tests/run_vat_native_gate.sh vat-artifacts vat-artifacts/x86_64.trace
# Optional CPU and Vulkan raster checks and COW overlay benchmark on either host
cc -O3 -std=c11 host/vat_compositor_bench.c -ldl -o vat-artifacts/raster
vat-artifacts/raster vat-artifacts/vat.draw
```

The arena table uses the usual Sinter four-word descriptors. Keep view 0
eight-byte aligned. The validator returns a row or `UINT64_MAX`. Revocation
performs an atomic OR and returns 1 for ids below 64, otherwise 0. The tick
returns a command count, `UINT64_MAX` on invalid dimensions, or `UINT64_MAX-1`
at a cooperative yield. A quota of zero runs to completion. The sliced fixture
allows eight vats or nodes per call. The script compares the complete frame
against 6,263 such calls, including the cache and command bytes.

To exercise a live architecture switch, run these commands inside the
artifact directory, copying the named intermediate file between hosts.
The gate transports full logical views including the continuation cursor.
This test exercises a cooperative loop-header resume. The compact MVAT
codec and register-recovery proofs live in `Sinter/Vat/Teleport.lean`.

```sh
# Linux, pause in the vat loop
./gate-x86_64 ./libsinter_vat.so vat.slice first.bin 12
# macOS, resume and pause during layout
./gate-arm64 ./libsinter_vat.dylib first.bin second.bin 3100
# Linux, finish and compare with an uninterrupted call
./gate-x86_64 ./libsinter_vat.so second.bin final.bin 3151
cmp x86_64.trace.full final.bin
```

---

## Trust Boundary & Current Scope

To keep what is machine-checked strictly distinct from what is empirically tested:

- **Trusted Computing Base of Certified Binaries:** Lean 4's logic and the external proof checkers (`con-ron --verified`, `nanoda_bin`), the mechanized ISA specifications (`ZellicX86` for x86-64, `Arm` / LNSym for AArch64, `LeanSpv` for SPIR-V 1.6 and the Khronos Vulkan memory model), the statement of `checkNativeModule*` and the ELF64/Mach-O64 header loaders, and the host OS kernel (`mmap`/`dlopen`/Vulkan driver).
- **Proved End-to-End vs. Actively Expanding:**
  - Spatial SFI (`wasmMemAccess_spectre_v1_clean`, `ArenaView.maskedOff_in_bounds`), `AeGraphValSound` (`checkAeRewrite_evalModule_sound`), `WasmCfgSim` (`structuredWasm_to_machSsa_eval_sound`), `CicErasureSim` (`cic_erasure_simulation_sound`), `Optimize` (`checkAnfSpecialize_sound`), `UnboxContify` (`unboxContify_sound`), `CheckPerceusSim` (`checkPerceusModule_sound`, `compile_sound`), `LowerSsaSim` (`Scalar` & `ANF → SinterSSA` CFG simulation), `IncineratorGc` hybrid SATB snapshot preservation (`incinerator_satb_never_reclaims_live`), `IncineratorFastInline` (`wordLease_commit_and_flush_exact`), `DomainEffects` ownership disjointness, `CompositionalLink` re-entrant foreign boundary safety, `VulkanHostApi` `Synchronization2`/timeline/atomic-worklist invariants, and `SinterUiRasterProof` SPIR-V 1.6 shader correctness are machine-checked theorems.
  - `CheckNative` verifies per-instruction backward liveness non-aliasing, bank/spill bounds, exact `observeTable` coverage, and instruction-template byte partitioning, paired with `NativeIsaSim` proving multi-step `ZellicX86` (33-step ALU & 31-step masked load) and `Arm` (39-step ALU) whole-procedure execution across universal `UInt64` inputs; full 99-opcode vector/FP ISA simulation and C11 weak-memory refinement of `host/sinter_incinerator*.h` remain outside the mechanized proof boundary and are backed by the `10,010`-module Wasmtime differential fuzz suite, `24,576`-state bitmap differential tests, Memcheck, and TSan/ASan/UBSan.

---

## How to Use Sinter

### 1. Compile Computational Lean 4 Declarations to Zero-C `.so` / `.dylib` or `--load-dynlib` Plugins

`sinterc` reads Lean 4.37.1 compacted v4 object graphs directly. Pass the modules
that contain the required definitions, including Prelude when needed. From the
project root on Linux x86-64, build and run the native gate with
`bash tests/run_olean_selfhost_gate.sh`. To compile just the example libraries,
run the following commands.

```sh
lake build sinterc
mkdir -p build
lake env lean -o build/example.olean tests/real_lean_prog.lean
.lake/build/bin/sinterc inspect-olean build/example.olean
.lake/build/bin/sinterc compile-olean \
  "$(lake env lean --print-prefix)/lib/lean/Init/Prelude.olean" build/example.olean \
  --entry real_scalar_bench --entry real_tree_bench --name example --out-dir build
```

The exports in `build/libexample.so` and `build/libexample.dylib` take an arena
table followed by tagged arguments. See `tests/real_lean_prog_host.c` for the
calling convention. With a single scalar entry, `--plugin` uses the mangled
Lean symbol as the library stem and omits the arena argument. It rejects
remaining heap operations. Copy both gate-generated `.dylib` files to a
directory on Apple Silicon and run `bash tests/run_olean_selfhost_gate.sh DIR`
there to sign and test the same binaries.

The decoder checks file bounds and object layouts. It assumes Lean has already
typechecked the input. Native replay checks the lowered SSA and its machine
code. The gate compares the final tagged results with independent reference
formulas, including after specialization of structural recursion.

The library API also accepts binary `MACHKENV` slabs and `leanexport` streams.
For example, a slab can be compiled into an arena-free plugin as follows.

```lean
import Sinter.Frontend.OleanPlugin

-- Emit both x86-64 ELF64 (.so) and ARM64 Mach-O64 (.dylib) with mangled `l_<Decl>` C-ABI symbols
-- verified in-kernel by `checkNativeModuleX64` and `checkNativeModuleArm64`:
def emitPlugin (kenvSlab : ByteArray) (entry : Sinter.Frontend.KName) :
    Except Sinter.Frontend.OleanPlugin.PluginError (ByteArray × ByteArray) := do
  let pkg ← Sinter.Frontend.OleanPlugin.buildLeanDynlibFromBin kenvSlab entry
  return (pkg.so, pkg.dylib)
```

On Linux, load the gate's scalar plugin into Lean with the same declaration
name and tagged `Nat → Nat` signature.

```sh
lake env lean --load-dynlib=./build/olean-selfhost/libl_real__scalar__bench.so tests/real_lean_plugin.lean
```

### 2. Compile WebAssembly (`.wasm` + `simd128` + `tail-call`) to Standalone Native `.so` / `.dylib`
```sh
lake build sinter-emit-wasm
.lake/build/bin/sinter-emit-wasm --compile-wasm my_kernel.wasm ./out_dir
# Emits standalone ./out_dir/libwasm_out.so (Linux x86-64) and ./out_dir/libwasm_out.dylib (macOS ARM64)
```

Each exported Wasm procedure compiles to a direct C-ABI function taking `(SinterArenaHdr *arenas, uint64_t arg0, ...)` over a power-of-two masked linear-memory arena (`0` trap-trampoline setup, `0` 4 GiB virtual-memory guard pages).

### 3. Verify Concrete Emitted Binary Certificates Externally (`con-ron` & `nanoda_bin`)
```sh
# Emit target libraries together with an in-kernel concrete certificate module:
lake build sinter-emit-sbpf
.lake/build/bin/sinter-emit-sbpf ./sbpf-artifacts --emit-cert-lean Sinter/Bootstrap/SbpfCert.lean
lake build Sinter.Bootstrap.SbpfCert

# Export kernel proof DAG and verify independently in con-ron and nanoda_bin:
LEAN_BIN="$(lake env lean --print-prefix)/bin"
lake env "$LEAN_BIN/leanexport" Sinter.Bootstrap.SbpfCert -- \
  Sinter.Bootstrap.machStep1_x64_binary_certified \
  Sinter.Bootstrap.machStep1_arm64_binary_certified \
  > ./sbpf-artifacts/cert.ndjson
"$LEAN_BIN/con-ron" --verified --jobs=4 ./sbpf-artifacts/cert.ndjson
```

### 4. Run Gate & Benchmark Suites
Sinter's Lean modules build against a Lean 4 (`v4.37.1`) workspace providing `ZellicX86`, `Arm`, and `Trjitt.AxiomGate` / `Trjitt.ByteBounds`, while `spv-proofs/SinterUiRasterProof.lean` checks against [`lean-spv`](https://github.com/emberian/lean-spv):

```sh
# Check the compiler, runtime, multi-vat, and certificate modules
lake build Sinter

# Run 203-ELF sBPF zero-C bootstrap + con-ron / nanoda_bin + Callgrind gate
bash tests/run_sbpf_gate.sh

# Run Wasm 2.0 + SIMD128 + 10,010-module Wasmtime diff-fuzz + Cranelift benchmark
bash tests/run_wasm_gate.sh

# Run Lean 4 Perceus zero-C compiler + con-ron / nanoda_bin + leanc -O3 benchmark
bash tests/run_perceus_gate.sh

# Run 64-slot TZCNT+BLSR word-leased Perceus + Incinerator benchmark vs. mimalloc & atomic RC
cc -std=c11 -O3 -pthread tests/incinerator_fast_bench.c -ldl -o incinerator_fast_bench
```

---

## License

Copyright (C) 2026 Ember and contributors.

Sinter is free software: you can redistribute it and/or modify it under the terms of the **GNU Affero General Public License as published by the Free Software Foundation, version 3 of the License (`AGPL-3.0-only`)**. See [LICENSE](LICENSE) for the full license text.
