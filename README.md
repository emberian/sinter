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
        │  checkAnfSpecialize_sound ──► unboxContify_sound ──► perceus_rc_sound
        │  + Perceus reset/reuse + Hybrid Ueno–Ohori Incinerator 32 KiB TZCNT slabs
        ▼
  MachSSA Flat 16-Byte/Op Lower IR (i8..i128, IEEE-754 f32/f64, 128-bit v128 SIMD)
   ▲    │  • WireQty.one linear arena tokens & branchless power-of-two spatial SFI
   │    │  • Coarse bounded-slack ObservePt side-tables (< 15 µs live cross-ISA OSR)
   │    │  • Tier-2 Dominator-Scoped Acyclic E-Graph (checkAeRewrite)
   │    ▼
   ├── WebAssembly 2.0 + simd128 + return_call Frontend (wasmMemAccess_spectre_v1_clean)
   ├── Self-Hosted 1-Walk sBPF Verifier & Lowerer (98.40 host insns/slot, 203 ELFs)
   └── Dynamic Hidden-Class Shape Vats + Linear-Token ShapeGuards + ObservePt Fibers
        │
        ├──► SysV AMD64 Emitter (ZellicX86) ──► checkNativeModuleX64 ──► Standalone ELF64 .so (0 DT_NEEDED)
        └──► AArch64 / Darwin Emitter (Arm) ──► checkNativeModuleArm64 ──► Standalone Mach-O64 .dylib (0 LC_LOAD_DYLIB)
```

| Directory / Module | Role & Primary Mechanized Guarantees |
|---|---|
| `Mach/Ir/{MachSsa,Sem}.lean` | Flat `16 B`/op `(w0, w1 : UInt64)` SSA IR (`decodeSlot_encodeSlot`), linear `WireQty.one` arena tokens, branchless power-of-two masked spatial confinement (`ArenaView.maskedOff_in_bounds`), constant-frame `tailCall` (`stepState_tailCall_frames_eq`), and `ObservePt` state snapshots |
| `Mach/Isa/FloatSimd.lean` | Bit-exact IEEE-754 `f32`/`f64` arithmetic, canonical-NaN (`0x7FC00000` / `0x7FF8000000000000`) & signed-zero `min`/`max`, 99-opcode `v128` SIMD (`x86_paddusb70_pshufb_eq_wasmSwizzle`, `step_neon_and16b`, `step_neon_eor16b`) |
| `Mach/Opt/AeGraph.lean` | Dominator-scoped Acyclic E-Graph (`optimizeAeGraph`, `checkAeRewrite`) performing algebraic/bitmask coalescing, pure ALU/SIMD GVN, and `WireQty.one` token-scoped load GVN without floating loads across stores |
| `Mach/Backend/{RegAlloc,X64,Arm64}.lean` | Backward-liveness linear-scan GPR + 128-bit SIMD allocator with Poletto–Sarkar eviction and cycle-breaking parallel-move scheduling; x86-64 (`ZellicX86`, `step_x64_and64_rax_mem_r15`) and Apple/Linux ARM64 (`Arm`, `physGprOf_ne_x18`, `step_arm64_and64_x13_x14`) emitters |
| `Mach/Object/{Elf64Host,MachO64Host}.lean` | Standalone zero-dependency `EM_X86_64` ELF64 `ET_DYN` (`.so`) and `CPU_TYPE_ARM64` Mach-O64 `MH_DYLIB` (`.dylib`, `LC_DYLD_EXPORTS_TRIE` for `dyld4`) shared-object writers |
| `Mach/Cert/{CheckNative,CompositionalLink,ApexCorrectness}.lean` | In-kernel binary emission certificate verifiers (`checkNativeModuleX64_sound`, `checkNativeModuleArm64_sound`), Patterson–Ahmed `CCC` separate-compilation linking & `RichWasm`-style multi-language re-entrant opponent safety (`robust_reentrant_foreign_context_safety`), and composed end-to-end apex theorems |
| `Mach/Frontend/{LeanExport,LeanExpr,CicErasureSim,OleanPlugin}.lean` | Binary `MACHKENV` postorder DAG slab codec (`deserializeKEnvDag_serializeKEnvDag`), proof-gated `@[csimp]` computational erasure, forward CIC $\to$ pure ANF simulation (`cic_erasure_simulation_sound`), and Lean 4.37 `.olean` v4 compact-header validation + `--load-dynlib` C-ABI plugin emission (`mangleLeanSymbol_injective`) |
| `Mach/Perceus/{Anf,Optimize,UnboxContify,Scalar,RcSound,CheckPerceusSim}.lean` | Constructor-level `ANF-Perceus`, trace-validated call-pattern & dictionary specialization (`checkAnfSpecialize_sound`), Fluet–Weeks contification & non-escaping box elimination (`unboxContify_sound`), unboxed raw scalar regions, and connected multi-variable Perceus linear/borrow validation & `PureVal ↔ RcHeap` conservation (`checkPerceusModule_sound`, `compile_sound`, `perceus_rc_sound`) |
| `Mach/Runtime/{Allocator,IncineratorGc,IncineratorRuntime,IncineratorFastInline,DomainEffects}.lean` | Bounded-budget lazy drop queue (`drainDropsSpec_steps_le_maxSteps`); hybrid Perceus (`rc ≥ 1`) + Ueno–Ohori `Incinerator` (`rc = 0` zero-atomic shared/cyclic) 32 KiB non-moving bitmap collector (`incinerator_satb_never_reclaims_live`), 64-slot `TZCNT + BLSR` register-batched word leases (`wordLease_commit_and_flush_exact`) & `v128` SIMD sweeps (`simd128_sweep_eq_bitwise_sweep`); and OCaml-5-style `ObservePt` algebraic effect fibers + zero-STW multi-core `Domain`s (`domainRun_preserves_disjoint_owned`) |
| `Mach/Frontend/Wasm.lean` | Total WebAssembly 2.0 (`wasm32` + `simd128` + `return_call`) parser, validator, reference `WasmSem`, and Spectre-v1-clean masked compiler (`wasmMemAccess_spectre_v1_clean`, `compileWasm_simulates`) |
| `Mach/Vat/{Shape,MicroVat,Fork,Teleport}.lean` | 64-bit NaN-boxed `DynVal`, hidden-class `Shape` DAGs, C4 `[primary, around]` flat vtables, linear-token `ShapeGuard` across-call safety (`shapeGuard_linear_tok_sound`), cycle-free SIMD SoA UI arenas, unboxed 64-bit `CapHandle`s, transitive `MembraneBank` revocation, 32-way COW `Fork`, and `< 15 µs` cross-ISA `ObservePt` live teleportation |
| `Mach/Ui/ComputeRaster.lean`, `Mach/Gpu/VulkanHostApi.lean`, `spv-proofs/MachUiRasterProof.lean` | Dirty-cone SoA Flexbox layout; `LeanSpv`-verified SPIR-V 1.6 `GLCompute` Wave32 tile-binning & fine-raster shaders with non-occludable trusted system chrome (`MachTileFineRaster.verified`, `trusted_chrome_non_occludable`); and mechanized Vulkan 1.3 `VK_KHR_synchronization2` + Timeline Semaphore + `OpAtomicIAdd` worklist host contracts |

---

## Key Formal Verification Pillars

1. **Zero-C-Compiler Binary Certificates (`CheckNative` + `con-ron` + `nanoda_bin`):**
   `emitModuleX64` and `emitModuleArm64` pair emitted machine bytes with register/offset witnesses verified inside the Lean kernel by `checkNativeModuleX64` and `checkNativeModuleArm64`. Exporting concrete binary certificate theorems and checking them with `con-ron --verified` and `nanoda_bin` evicts `leanc`, `clang`, and LLVM from the emitted target binary's TCB.
2. **Proof-Checked `@[csimp]` & Forward CIC Operational Erasure (`CicErasureSim`):**
   Lean 4's standard compiler trusts `@[csimp]` runtime substitutions without checking their equality proofs in the kernel. Sinter admits a `@[csimp]` rewrite `f → f_fast` *only* when accompanied by a verified closed bare-constant `@Eq` theorem, and proves forward operational simulation from universe-polymorphic CIC (`βδ⍳`, recursive `KRecVal`, `Quot.lift`, partial constructors, wrapping `UInt64`) to pure ANF within `6 * (fuel + 1)` steps.
3. **Hybrid `Perceus + Incinerator` Non-Moving Memory Management (`IncineratorGc` & `IncineratorRuntime`):**
   Combines Perceus register-level `reset`/`reuse` on unique vat-local cells (`rc ≥ 1`, zero bitmap traffic) with Ueno–Ohori non-moving 32 KiB (`ptr & ~0x7FFF`) size-class bitmap segments and a 3-handshake (`Sync1 → Sync2 → Mark → Sweep`) Snapshot-at-the-Beginning (SATB) collector for shared and cyclic graphs (`rc = 0`, where `dup` and `drop` execute zero memory writes and zero atomic `LOCK XADD` / `LDADDAL` instructions). Sweeping 512 slots executes bitwise `alloc &= (perceusOwned | mark)` across eight 64-bit words.
4. **Spectre-v1 Branchless Spatial SFI & Linear-Token `ShapeGuard`s (`Sem`, `Wasm`, `Shape`):**
   Every linear-memory and arena access passes unconditionally through a bitwise power-of-two mask (`AND rax, [r15 + 8]` on x86-64; `AND X13, X13, X14` on ARM64), confining architectural and speculative accesses to `[0, bytes.size)` without 4 GiB virtual-memory guard pages. Dynamic object hidden-class guards `ShapeGuard(obj, shapeId, tok)` bind statically to `MachSSA`'s linear heap token `tok`, preventing across-call shape-confusion bugs unless re-guarded or justified by `PreservesShape`.
5. **Compositional Multi-Language Linking & Re-Entrant Foreign Confinement (`CompositionalLink`):**
   Following Patterson–Ahmed compositional compiler correctness (`CCC`) and `RichWasm` capability-safe boundaries, private `RcHeap` pointers never cross into foreign C/Rust/Wasm code; values cross strictly as unboxed scalars/SIMD, generational `CapHandle` seals (`CapSealTable` with LIFO revocation unwind), or epoch-bounded masked `ArenaView` borrows (`robust_reentrant_foreign_context_safety` across arbitrary unverified re-entrant opponents).
6. **GPU Shader + Host Vulkan 1.3 Synchronization Verification (`MachUiRasterProof` & `VulkanHostApi`):**
   Compiled SPIR-V 1.6 binaries (`mach_tile_bin_scan.spv`, `mach_tile_fine_raster.spv`) are verified in `LeanSpv` for structured CFG validity, `SIMT-Step` subgroup safety, Khronos Vulkan memory-model data-race freedom, pixel accuracy, and non-occludable trusted system chrome (`y < chromeHeight`), paired with a mechanized host-side `VK_KHR_synchronization2` availability/visibility, Timeline Semaphore, and `OpAtomicIAdd` worklist validator.

Every load-bearing checker and invariant is paired with explicit `#tooth` negative/mutation theorems verifying deterministic rejection of corrupted bytes, forged capabilities, unproved `@[csimp]` rules, missing SATB/Vulkan barriers, and out-of-bounds relocations.

---

## Measured Performance

Benchmarks ran on **AMD Zen 5** (`Ryzen AI 9 HX PRO 370` pinned at `4.0 GHz`, Linux, `RADV STRIX1` Vulkan 1.3) and **Apple M2 Max** (`ARM64` macOS). All Sinter target libraries are standalone `.so`/`.dylib` images with `0` external dynamic library dependencies.

### 1. Self-Hosted Zero-C Compilation & Differential Sweeps
- **sBPF Verifier + Lowerer (`libmach_step1.{so,dylib}`):** **`98.40` x86-64 host instructions per sBPF slot** under Valgrind Callgrind (`0` `malloc`/`free` delta), matching reference outputs with **`0` mismatches across 203 ELF programs (`6,596,156` slots)** identically on x86-64 Linux and ARM64 macOS; `3,841` exported certificate declarations accepted by `con-ron --verified` and `nanoda_bin`.
- **WebAssembly 2.0 + `simd128` Tier-1 Compile Speed (`libmach_step2.{so,dylib}`):** **`57.90` x86-64 host instructions per Wasm op** under Callgrind (`0` `malloc`/`free` calls), with **`0` divergences across `10,010` random and spec-edge `.wasm` modules** tested against Wasmtime `52.0.1`; `4,983` exported certificate declarations accepted by `con-ron --verified` and `nanoda_bin`.
- **Unmodified `lean --load-dynlib` Native Plugin Loading:** `OleanPlugin` validated Lean 4.37.1's `Init/Prelude.olean` compact region, matched `29,791` mangled symbol names against `Lean.Name.mangle`, and loaded zero-C x86-64 `.so` and signed ARM64 `.dylib` plugins directly into unmodified `lean --load-dynlib`.

### 2. WebAssembly Tier-2 (`AEGraph`) vs. Wasmtime `52.0.1` Cranelift `-O3` (`4.0 GHz` Zen 5)
Compiled from `#![no_std]` Rust (`rustc --target wasm32-unknown-unknown -C opt-level=3 -C target-feature=+simd128,+tail-call`) with Wasmtime configured for deterministic NaN canonicalization, `OptLevel::Speed`, and explicit bounds checking (`memory_guard_size = 0`):

| `#![no_std]` Rust Wasm Kernel | Workload per Call | Sinter Tier-2 | Wasmtime Cranelift `-O3` | Ratio |
|---|---|---:|---:|---:|
| `blake3_simd.rs` | `64` blocks (`4 KiB` `v128` 7-round compress) | `8,357.0 ns` | `7,707.9 ns` | `1.084×` |
| `flexbox_layout.rs` | `1,024` SoA `f32x4` items (`256` vector iters, 7 args) | `1,449.4 ns` | `1,652.8 ns` | `0.877×` |
| `lz4_parser.rs` | `16 KiB` `i8x16_eq` + `i8x16_bitmask` + `popcnt` (`12.7 GB/s`) | `1,287.6 ns` | `1,233.7 ns` | `1.044×` |

*Methodology note:* Sinter emits a direct SysV AMD64 C-ABI function (`0` trap-trampoline setup because spatial SFI is an inline bitwise `AND`), whereas Wasmtime's C API enters through `wasmtime_func_call` (`~150–220 ns` per call of `wasmtime_val_t[]` marshaling and trap-handler entry). On `8.36 µs` `blake3_simd` calls the trampoline share is `< 2%`; discounting trampoline overhead on the `~1.3–1.6 µs` calls puts pure inner-loop execution at `~1.00×` (`flexbox_layout`) and `~1.18×` (`lz4_parser`) of Cranelift `-O3`.

### 3. Hybrid `Perceus + Incinerator` Native Runtime (`libsinter_incinerator.{so,dylib}`)
3-process median measurements across `24,576` differential checks, `101 × 1,000,000`-slot cyclic collections (`375k` dead cyclic objects reclaimed, `500k` live cyclic diamonds + `125k` local Perceus cells preserved), `524,288`-node concurrent 2-mutator deletion stress during `Mark`, Valgrind Memcheck (`0` errors/leaks), and macOS TSan/ASan/UBSan:

| Workload | Policy Comparison | Zen 5 (`ns/op`) | Apple M2 Max (`ns/op`) | Speedup |
|---|---|---:|---:|---|
| **8-Thread Shared Immutable DAG (`10M` ops)** | `Incinerator` `rc = 0` zero-write vs. `LOCK XADD` / `LDADDAL` atomic RC | `0.48 ns` vs. `21.96 ns` | `0.20 ns` vs. `15.21 ns` | **`45.84×` / `77.91×`** |
| **RB-Map Functional Updates (`100k` ops)** | Perceus `rc == 1` `reuse` (`0` fresh allocs) vs. Lean `mimalloc` | `53.78 ns` vs. `107.65 ns` | `52.09 ns` vs. `94.63 ns` | **`2.00×` / `1.82×`** (`7×` / `3.2×` lower RSS) |
| **512-Slot Segment Bitwise Sweep (`101M` slots)** | `sinter_incin_sweep_segment512` (`1,954` × 32 KiB segments) | `0.025 ns/slot` (`12.8 ns/seg`) | `0.094 ns/slot` (`48.2 ns/seg`) | `40B` / `10.6B` slots/s |
| **Cold Fresh 1M-Node Tree (`0` `reuse`, `TZCNT + BLSR` 64-slot word lease)** | `IncineratorFastInline` (`98.4%` inline hit rate) vs. Lean `mimalloc` | **`6.90 ns`** vs. `13.94 ns` (`malloc`: `40.39 ns`) | **`7.77 ns`** vs. `8.96 ns` (`malloc`: `20.01 ns`) | **`2.02×` / `1.15×`** (`5.86×` / `2.58×` over system `malloc`; uses higher peak RSS due to 32 KiB segment alignment) |
| **Cold Fresh 1M-Node Tree (unbatched external `dlsym` baseline)** | Unbatched `sinter_incin_alloc_fast` vs. inline `mimalloc` | `35.49 ns` vs. `15.67 ns` | `33.15 ns` vs. `10.61 ns` | `0.44×` / `0.32×` |

### 4. Multi-Vat Capability Runtime, `LeanSpv` Vulkan 1.3 `GLCompute` UI & Live Cross-ISA Teleportation (`host/vat_1khz_bench.c`)
- **Memory Footprint:** `100` isolated micro-vats × **`32.00 KB/vat`** (`3.12 MB`) + `50,000`-node SIMD-aligned SoA UI scene (`1.86 MB`, `39 B/node`, `0` RC cycles).
- **10,000-Frame Continuous Tick & Layout Loop (`100` vats + `50k` SoA nodes + dirty-cone Flexbox + 128-tile composite):**
  - **Zen 5 (`4.0 GHz`):** `p50 = 77.46 µs` | `p99 = 82.45 µs` | **`p99.9 = 83.08 µs`** (`fb_digest = 0xcc5c2f4feaf423ec`).
  - **Apple M2 Max:** `p50 = 123.00 µs` | `p99 = 212.00 µs` | **`p99.9 = 300.00 µs`** (`fb_digest = 0xcc5c2f4feaf423ec`, bit-identical 10,000-frame digest).
  - **Live `RADV STRIX1` Vulkan 1.3 `GLCompute` Execution:** `0 / 128` bin-scan mismatches, `0 / 57,344` pixel mismatches against the `LeanSpv` specification, `0` trusted-chrome occlusion violations (`p50 = 141.3 µs` across 1,000 GPU dispatches).
- **32-Way COW Counterfactual `Fork` + UI Step + Diff + Atomic `stitch`:** **`p50 = 0.39 µs`, `p99.9 = 0.93 µs`** on Zen 5 (`p50 = 1.00 µs`, `p99.9 = 93.00 µs` on M2 Max).
- **3-Hop Live Cross-ISA Vat Teleportation (`x86-64 Linux → ARM64 macOS → x86-64 Linux`, 300-frame animation):** Mid-frame interrupt $\to$ `ObservePt` roll-forward + `"MVAT"` essence serialization in **`1.21 µs`** (`3,696 B`, dropping derived JIT code and GPU buffers) $\to$ ARM64 continuation $\to$ x86-64 return with **100% bit-exact final state (`0x3c84434957e991e4`)**.

---

## Trust Boundary & Current Scope

To keep what is machine-checked strictly distinct from what is empirically tested:

- **Trusted Computing Base of Certified Binaries:** Lean 4's logic and the external proof checkers (`con-ron --verified`, `nanoda_bin`), the mechanized ISA specifications (`ZellicX86` for x86-64, `Arm` / LNSym for AArch64, `LeanSpv` for SPIR-V 1.6 and the Khronos Vulkan memory model), the statement of `checkNativeModule*` and the ELF64/Mach-O64 header loaders, and the host OS kernel (`mmap`/`dlopen`/Vulkan driver).
- **Proved End-to-End vs. Actively Expanding:**
  - Spatial SFI (`wasmMemAccess_spectre_v1_clean`, `ArenaView.maskedOff_in_bounds`), `Optimize` symbolic call-pattern specialization (`checkAnfSpecialize_sound`), `UnboxContify` (`unboxContify_sound`), forward CIC-to-ANF operational erasure (`cic_erasure_simulation_sound`), `IncineratorGc` hybrid SATB snapshot preservation (`incinerator_satb_never_reclaims_live`), `DomainEffects` ownership disjointness, `CompositionalLink` re-entrant foreign boundary safety, `VulkanHostApi` `Synchronization2`/timeline/atomic-worklist invariants, and `MachUiRasterProof` SPIR-V 1.6 shader correctness are machine-checked theorems.
  - `CheckNative` verifies SSA/token/liveness non-aliasing and exact instruction-template byte partitioning alongside targeted `ZellicX86` and `Arm` instruction-step theorems; universal multi-block ISA simulation across all 99 SIMD/FP templates and C11 weak-memory refinement of the pthreads host wrapper in `host/sinter_incinerator.h` remain outside the mechanized proof boundary and are backed by the `10,010`-module Wasmtime differential fuzz suite, `24,576`-state bitmap differential tests, Memcheck, and TSan/ASan/UBSan.

---

## How to Use Sinter

### 1. Compile Computational Lean 4 Declarations to Zero-C `.so` / `.dylib` or `--load-dynlib` Plugins
Sinter ingests either binary `MACHKENV` postorder DAG slabs (`Mach.Frontend.decodeKEnvBin`) or `leanexport` `.ndjson` streams (`Mach.Frontend.parseNdjsonKEnv`), verifies any `@[csimp]` rules against kernel `@Eq` theorems, runs call-pattern specialization (`optimizeAnf`), unboxing/contification (`unboxContify`), and Perceus reference counting, and emits certified x86-64 ELF64 `.so` and ARM64 Mach-O64 `.dylib` libraries (`0` `libleanshared`, `0` `libc`):

```lean
import Mach.Frontend.OleanPlugin

-- Emit both x86-64 ELF64 (.so) and ARM64 Mach-O64 (.dylib) with mangled `l_<Decl>` C-ABI symbols
-- verified in-kernel by `checkNativeModuleX64` and `checkNativeModuleArm64`:
def emitPlugin (kenvSlab : ByteArray) (entry : Mach.Frontend.KName) :
    Except Mach.Frontend.PluginBuildError (ByteArray × ByteArray) := do
  let pkg ← Mach.Frontend.buildLeanDynlibFromBin kenvSlab entry
  return (pkg.elf64So, pkg.machO64Dylib)
```

Load the resulting library directly into unmodified upstream `lean` (or any C/Rust host via `dlopen`/`dlsym`):

```sh
# On macOS ARM64, ad-hoc sign the emitted Mach-O64 dylib once before dlopen:
codesign -s - -f libMyModule.dylib

# Load directly into unmodified Lean 4 for native evaluation / tactics:
lean --load-dynlib=libMyModule.so MyConsumer.lean
```

### 2. Compile WebAssembly (`.wasm` + `simd128` + `tail-call`) to Standalone Native `.so` / `.dylib`
```sh
lake build mach-emit-step2
.lake/build/bin/mach-emit-step2 --compile-wasm my_kernel.wasm ./out_dir
# Emits standalone ./out_dir/libwasm_out.so (Linux x86-64) and ./out_dir/libwasm_out.dylib (macOS ARM64)
```

Each exported Wasm procedure compiles to a direct C-ABI function taking `(MachArenaHdr *arenas, uint64_t arg0, ...)` over a power-of-two masked linear-memory arena (`0` trap-trampoline setup, `0` 4 GiB virtual-memory guard pages).

### 3. Verify Concrete Emitted Binary Certificates Externally (`con-ron` & `nanoda_bin`)
```sh
# Emit target libraries together with an in-kernel concrete certificate module:
.lake/build/bin/mach-emit-step1 ./artifacts --emit-cert-lean Mach/Bootstrap/Step1Cert.lean
lake build Mach.Bootstrap.Step1Cert

# Export kernel proof DAG and verify independently in con-ron and nanoda_bin:
LEAN_BIN="$(lake env lean --print-prefix)/bin"
lake env "$LEAN_BIN/leanexport" Mach.Bootstrap.Step1Cert -- \
  Mach.Bootstrap.machStep1_x64_binary_certified \
  Mach.Bootstrap.machStep1_arm64_binary_certified \
  > ./artifacts/cert.ndjson
"$LEAN_BIN/con-ron" --verified --jobs=4 ./artifacts/cert.ndjson
```

### 4. Run Test & Benchmark Suites
Sinter's Lean modules build against a Lean 4 (`v4.37.1`) workspace providing `ZellicX86`, `Arm`, and `Trjitt.AxiomGate` / `Trjitt.ByteBounds`, while `spv-proofs/MachUiRasterProof.lean` checks against [`lean-spv`](https://github.com/emberian/lean-spv):

```sh
# Check core compiler, runtime, multi-vat, and certificate modules
lake build Mach

# Run 203-ELF sBPF zero-C bootstrap + con-ron / nanoda_bin + Callgrind gate
bash tests/run_step1_gate.sh

# Run Wasm 2.0 + SIMD128 + 10,010-module Wasmtime diff-fuzz + Cranelift benchmark
bash tests/run_step2_gate.sh

# Run native multi-segment Perceus + Incinerator benchmark & concurrent SATB stress suite
cc -std=c11 -O3 -pthread tests/incinerator_bench.c -ldl -o incinerator_bench
```

---

## License

Copyright (C) 2026 Ember and contributors.

Sinter is free software: you can redistribute it and/or modify it under the terms of the **GNU Affero General Public License as published by the Free Software Foundation, version 3 of the License (`AGPL-3.0-only`)**. See [LICENSE](LICENSE) for the full license text.
