# Sinter

**Sinter** is a self-certified, zero-C-runtime native (`x86-64`, `ARM64`) and WebAssembly 2.0 compiler, sub-millisecond live delta compilation server, non-moving `Perceus + Incinerator` memory manager, staged language foundry, and multi-ISA machine-code lifter/decompiler written and machine-checked in Lean 4 (`v4.37.1`).

---

## Drop Sinter Into Any Lean 4 Project (Used by Default on `lake build`)

### 1. `lakefile.toml` — Build Libraries & Executables With Sinter by Default

Add `sinter` as a requirement and add `"sinter"` to `defaultFacets` on your library (or run `lake build :sinter` for standalone zero-C executables):

```toml
name = "my-app"

[[require]]
name = "sinter"
git = "https://github.com/emberian/sinter"
rev = "main"

[[lean_lib]]
name = "MyApp"
defaultFacets = ["leanArts", "sinter"]

[[lean_exe]]
name = "my-app"
root = "Main"
```

```lean
-- Main.lean
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def main : IO Unit := IO.println (fact 40)
```

```sh
lake build :sinter
.lake/build/bin/my-app
# 815915283247897734345611269596115894272000000000
```

### 2. `lakefile.lean` — Plain `lake build` Emits Both Libraries and Static Executables Through Sinter Automatically

Attach `sinter` as a default library facet and package `@[default_target]` so plain `lake build` (with zero extra flags) builds your `.olean`s alongside certified zero-C Sinter libraries and `.lake/build/bin/my-app`:

```lean
import Lake
open Lake DSL

require sinter from git "https://github.com/emberian/sinter" @ "main"

package «my-app»

@[default_target]
lean_lib «MyApp» where
  defaultFacets := #[LeanLib.leanArtsFacet, `sinter]

lean_exe «my-app» where
  root := `Main

@[default_target]
target sinterAll pkg : Array FilePath :=
  fetch <| pkg.facet `sinter
```

Sinter auto-discovers `main` (`IO Unit` or `IO UInt32`, with an optional `List String` parameter for `argv`). On Linux x86-64, `.lake/build/bin/my-app` is a freestanding static ELF64 binary (`0 DT_NEEDED`, no `libc`, no `libleanshared`, no `mimalloc`, and no `clang` or system `ld` invoked). On macOS Apple Silicon (`--target arm64 --exe`), Sinter emits an ad-hoc SHA-256 signed `MH_EXECUTE` Mach-O64 binary.

### 3. Build an existing project with `lake +sinter build`

On Linux x86-64, install stock Lean v4.37.1 with elan and check out the [matching Lean fork](https://github.com/emberian/lean4-sinter/tree/lean4-sinter-v4.37.1). In this Sinter checkout, point `LEAN_SRC` at the fork and adjust the libc++ headers path for your system. Choose a new installation directory.

```sh
LEAN_SRC=/path/to/lean4-sinter \
LIBCXX_HEADERS=/usr/lib/llvm-19/include/c++/v1 \
  bash host/build-lean4-sinter.sh "$HOME/.toolchains/sinter"
elan toolchain link sinter "$HOME/.toolchains/sinter"
```

The installer needs Clang, libc++ headers, a C compiler and GNU binutils. It reuses `sinterc` and `libsinter_meta_jit.so` from `.lake/build` if both exist. Otherwise it builds them in a temporary directory, using `curl` and `sha256sum` to fetch and verify the ELF loader and native library sources from [Trjitt](https://github.com/emberian/trjitt/tree/d4705351543bee11a0c889a69591e6e75f63a284). For an offline installation, set `SINTER_TRJITT_SRC` to a checkout of that revision.

From a Lean project compatible with v4.37.1, run

```sh
lake +sinter build
lean +sinter MyProof.lean
```

The alias overrides the toolchain for one command. Leave the project's `lean-toolchain`, Lake configuration and source files unchanged. Keep the stock release installed because the new toolchain shares its headers, libraries and standard library modules.

Lake passes the root and imported `.olean` files of eligible `lean_exe` targets directly to `sinterc`. A successful build produces a static ELF in `.lake/build/bin` without compiling module C files or invoking a linker. Interpreter support and custom link inputs use the usual native build. If Sinter declines an executable, Lake automatically runs the usual build and shows the reason with `lake +sinter -v build`. Set `LAKE_SINTER_BACKEND=off` to disable direct executable compilation.

The installed Lean also compiles hot metaprograms and tactics on demand.

**Kernel trust.** The installed `lean` accepts successful replies from its bundled `providers/bin/sinterc` for eligible conversions. A different compiler selected through `LEAN_SINTER_WORKER` can build executables but cannot settle kernel conversions. This makes the worker and its code generator part of the trusted base. A refusal or malformed reply returns control to Lean. Set `LEAN_SINTER_RECHECK=1` or `LEAN_SINTER_TRUST_WORKER=0` for full kernel reduction. For independent replay, run `lake +sinter env leanchecker --fresh MyProject.Root` with the module name from your project. The checker verifies replies by default.

---

## Overview & Formal Assurance Footprint

Sinter compiles Lean 4 `.olean` v4 compacted object graphs (including `.olean.server` and `.olean.private` module-system companions, live `Lean.Environment` reflections, and `MACHKENV` binary slabs), WebAssembly 2.0 (`wasm32` + `simd128` + `return_call`), and `sBPFv3` programs directly into:

- **Freestanding Linux x86-64 static ELF64 executables** (`sinterc compile-olean ... --exe -o app`, `ET_EXEC`, `0 DT_NEEDED`),
- **Ad-hoc signed Apple Silicon macOS Mach-O64 executables** (`--target arm64 --exe`, `MH_EXECUTE`, SHA-256 code directory),
- **Standalone zero-C shared libraries** (`lib*.so` on Linux x86-64 with `0 DT_NEEDED`; `lib*.dylib` on macOS ARM64 with `0` external `LC_LOAD_DYLIB`),
- **Freestanding WebAssembly 2.0 + `simd128` + `return_call` modules** (`--wasm` and `optimize-wasm`), and
- **Arena-free Lean 4 `--load-dynlib` native C-ABI plugins** (`--plugin`).

Every module in `Sinter/` is audited by `sinter-check-env` ([Sinter/EnvAudit.lean](Sinter/EnvAudit.lean)), scanning **95,870+ declarations and 44,809+ kernel-checked theorems across 403+ Sinter modules** (with every module building under `< 3.0 GB` RSS) for:
- **`0` placeholder proofs (`sorry`)** and **`0` custom axioms** (strictly standard `{propext, Classical.choice, Quot.sound}`),
- **`0 @[extern]`** and **`0` user `@[implemented_by]`** inside verified library proofs,
- **`0 native_decide`** and **`0 bv_decide`** trust escapes.

Whole-system specifications and stage discharge status are tracked programmatically in [WholeSystemSpec.lean](Sinter/Assurance/WholeSystemSpec.lean) and [AssuranceLedger.lean](Sinter/Assurance/AssuranceLedger.lean), separating proved stages (`MiddleEndRegionSound`, `ContainerLoaderSound`, weak-memory multicore & hot-splice safety, live delta daemon & Boolean reflection equivalence, bidirectional ISLE/MegaGhidra roundtrip codecs) from the six explicit open universal stage contracts (`FrontendCicErasureSound`, `PerceusRcHeapSound`, `AnfToSsaLoweringSound`, `AllocatorRuntimeHeapSound`, `X64UniversalIsaSound`, `Arm64UniversalIsaSound`).

---

## Measured Performance, Heap Footprint & Binary Size vs. Upstream Lean 4 (`leanc -O3`)

All benchmarks keep **Compile + Link Time** strictly separate from **Executed Runtime** and verify exact exit status, stdout, or 64-bit digest parity against `lean` `v4.37.1` (`leanc -O3 -DNDEBUG`).

### 1. 46-Repository Community Lean 4 Software Zoo (`46 / 46` Output Parity)

Sweeping 46 unchanged community Lean 4 repositories across parsers, regex engines, binary validators, cryptography, microkernels, compilers, statutory rule engines, and benchmarks (`tests/community_zoo.py`):

| Metric Across 46 Community Projects | Median `Sinter / leanc -O3` | Projects Where Sinter Wins | Highlights |
|---|---:|---:|---|
| **Full `.lean` Source → Linked Executable** | **`0.620×` (`1.61×` faster)** | **`44 / 46`** | Includes Lean front-end elaboration + native emit |
| **Post-`.olean` Backend + Link** | **`0.361×` (`2.77×` faster)** | **`44 / 46`** | Direct zero-C ELF64 emit + certificate replay (0 `clang`/`ld`) |
| **Stripped Executable Size** | **`0.00587×` (`170×` smaller)** | **`46 / 46`** | `15.6–72.1 KB` static ELFs vs. `4.3–92.7 MB` (`5,596×` smaller on `lean-regex`) |
| **Zero-Iteration Process Startup CPU** | **`0.097×` (`10.3×` faster)** | **`46 / 46`** | `0.35 ms` median vs. `3.61–39.38 ms` |
| **Constant-Space Refill-Paced Live Heap** | **`1.0–4.3 KiB` live (`~2.1 MiB` VmHWM)** | — | Draining $\le 128$ lazy-drop steps on 64-slot lease refills cut `anneal` (`300K` iters) from `127.2 MB → 2,048 B` (`62,109×`) and `lasm` from `48.0 MB → 2,112 B` (`22,727×`), `0 B` residual on `92 / 92` runs |
| **Executed CPU Time** | `1.53×–1.61×` | `11 / 46` | Sinter already leads on `seLe4n` (`4.59×` faster), `LeanSerde` (`2.52×`), `firelang` (`2.22×`), `lean4-json-schema` (`1.79×`), `lean-regex` (`1.61×`), `svgolf` (`1.59×`), `L4YAML` (`1.59×`), `YUP` (`1.20×`), `duper` (`1.19×`), `theseus` (`1.10×`), `noperts` (`1.03×`); remaining gap is concentrated in register spill cliffs and list-heavy statutory/parser loops |

### 2. Full Standalone Applications, Math Kernels & Data-Structure Suites

| Application / Workload | Build / Size / Memory Advantage | Runtime vs. `leanc -O3` |
|---|---|---|
| **`Charter/lean-codec`** (1,879 binary codec tests) | **`498 KB` vs. `137 MB` stripped (`186.6×` smaller)**, **`29.8×` lower RSS** | **`5.46×` faster** |
| **`abc`** (31-case search & numeric suite) | **`138.5 KB` `0 DT_NEEDED` (`31.7×` smaller)**, `0` search heap allocations | **`5.03×` faster (`31 / 31` wins)** |
| **`seLe4n`** (capability microkernel kernel) | **`16.3 KB` vs. `4.31 MB` (`265×` smaller)**, **`40 B` peak live heap (`2.08 MB` vs. `9.02 MB` RSS)** | **`4.59×` faster (`7.09 ms` vs. `32.53 ms`)** |
| **`leanprover/con-leche`** (`olean-compare`, `2,670` imports, `309K` LOC) | Cold compile `130.95 s` vs. `175.34 s` (`-44.4 s`); **`10.9 MB` static ELF vs. `161.9 MB` (`14.8×` smaller)** | **`2.04×` faster & `19.4×` less RAM** on 19-module `--views` (`25.7 ms / 4.4 MB` vs. `52.4 ms / 85.8 MB`); **`7.17×` faster** on symlinked views; **`9.54×` faster** on `--reads --levels Init.Data.Nat.Basic` (`--views Init.Data.Nat.Basic` single-file deep traversal currently slower at `1.68 s` vs. `0.29 s`) |
| **`vjeux/lean-web`** (`lean-web-raster`, `714` imports, `Float32.fma`) | **`4.72 MB` static ELF vs. `7.47 MB` (`36.8%` smaller)**, **`1.50×` lower RSS** | **`1.55×` faster (`3.00 ms` vs. `4.65 ms`)**, bit-identical 4-frame antialiased output |
| **`Seymour` $R_{10}$ matroid minors** (`120,000` determinants) | **`27.7 KB` vs. `4.31 MB` (`156×` smaller)**, **`2.20×` lower RSS** | **`2.29×` faster (`402.7 ms` vs. `924.0 ms`)** |
| **`FlatStructArray`** (`65,536` 4-word `ENode4` rows, `1M` updates) | **`0` element boxes** (`1` buffer alloc vs. `1,065,537`), **`-33.3%` live bytes**, **`-99.93%` L2 demand misses** | **`3.25×` faster (`4.12 ms` vs. `13.38 ms`)** |
| **`Std.Tactic.BVDecide` CaDiCaL LRAT Checker** (`1,000` runs) | **`248 KB` vs. `4.79 MB` (`19.3×` smaller)**, **`10.8–112 KB` peak live heap (`4.3×` lower RSS)** | Verified on pigeonhole UNSAT, RAT, and deletion certificates (`0.27×–0.38×` speed on `--allow-partial`; `1.05×–1.12×` faster on `op.hint` at `416 B` live heap) |
| **Higher-Order & Numeric Corpus** | `StateT` join lowering cut `utf8_json` PAPs **`1,617,817 → 3,000`** (`applyN`: **`857,263 → 0`**, **`3.37×` speedup** to `28.0 ms` vs. `18.4 ms`); `eqsat_egraph` PAPs **`228,867 → 26`** (**`2.03×` speedup** to `7.58 ms` vs. `4.37 ms`); 64-bit Knuth-D `.udiv128` sped `bignat_millerrabin_crt` up **`2.33×`** (`2.11×` `leanc`); 64-bit SWAR UTF-8 `String.length` sped up **`107.4×` ASCII / `26.8×` Unicode** | `42 / 42` corpus (`84 / 84` digests) and `58 / 58` Wasm workloads verified |

### 3. Sub-Millisecond Live Delta Server, Modular Stencils & `lean4-sinter` Toolchain

- **Live Resident `PATCH_DECL + RUN` (`sinterc daemon`)**:
  - `67.4 µs` median (`98.2 µs` p99) across `225,433` indexed `LeanCIL` declarations,
  - `137.5 µs` median across `73,383` indexed `lean-web-raster` declarations,
  - `142.9 µs` median (`188.1 µs` p99) across `255,221` indexed `con-leche` declarations.
- **Demand-Keyed Modular Stencils (`ModularSpec`)**:
  - Dual-ISA `Std.HashMap` library rebuilds in **`0.968 ms` (`968 µs` warm)** and **`17.4 ms` across edited imports** (`18.0 KB` ELF + `18.3 KB` Mach-O); 500-declaration polymorphic call tree compiles in **`13.21 ms` cold** and **`288 µs` incremental**.
- **`lake +sinter build` on Linux x86-64** with stock Lean v4.37.1 and `sinterc` identified by SHA-256 prefix `b7c4383392734878`. Times are medians of three runs on a shared machine except for the two proof comparisons, each measured once per toolchain.
  - The unmodified eight-module Lake `examples/deps/bar` package built in 1.45 s with Sinter and 1.66 s with stock. The static executable used 26,736 bytes on disk and 2,056 KiB peak RSS, down from 6,102,432 bytes and 8,476 KiB. A process trace confirmed one `sinterc` call and zero C compiler or linker calls.
  - The `tests/meta_jit` modules `Module`, `Rewrite` and `Subset` ran 5.58×, 3.40× and 1.75× faster with dependencies built. The clean default build took 1.75 s with Sinter and 1.94 s with stock.
  - The clean 40-module `+Sinter.Runtime.FixedPrefix` build took 73.97 s with Sinter and 131.65 s with stock. All 40 `.olean` files matched. Running the [original 97-check module](https://github.com/emberian/sinter/blob/68137031681278cabb2db3410957f54d79a5f259/Sinter/Runtime/FixedPrefix.lean) with dependencies built took 9.46 s with Sinter and 92.77 s with stock (9.81×).

---

## Glass-Box Performance & Heap Tooling Built Into `sinterc`

Sinter ships its own static and dynamic performance diagnostics—and uses them on `sinterc` itself:

```sh
# 1. Ranked whole-program static pathology & compiler-blocker diagnosis:
.lake/build/bin/sinterc doctor MyMod.olean --top 20 --json
# Classifies & ranks: cow_hazard (post-consume reads forcing rc >= 2 clones),
# boxed_struct_array (FlatStructArray RepIso candidates), loop_closure_alloc,
# loop_slab_deficit, register_spill_cliff, and bignat_slow_in_loop.

# 2. Zero-C dynamic heap high-water & Perceus ownership flight recorder (0 overhead when off):
.lake/build/bin/sinterc profile-run MyMod.olean --entry main --json -- arg1 arg2
# Reports per-size-class peak live bytes/cells, residual live bytes at exit,
# rc == 1 reuse hits vs. shared/immutable misses, Array COW in-place vs. cloned words,
# dynamic PAP / applyN counts, and BigNat slow-path entries.

# 3. Compiler-self phase & cone bloat X-ray:
.lake/build/bin/sinterc cone-xray MyMod.olean --entry main --json
# Reports microsecond splits across all 16 compiler phases, Prop/panic! cone pruning,
# top 1 -> K polymorphic specialization fanouts, and shortest why-demanded dependency chains.

# 4. Managed ANF + dual-ISA loop/spill layout report & compile-time allocation contracts:
.lake/build/bin/sinterc inspect MyMod.olean --enforce-zero-alloc hotLoop --enforce-fip step --json
```

Inside any `.lean` file, import `Sinter.Elab.Contracts` for persistent `@[sinter_zero_alloc]`, `@[sinter_fip]`, and `@[sinter_no_pap]` attributes, or import `Sinter.Elab.LiveBench` for `#sinter_xray`, `#sinter_why_alloc`, `#sinter_asm`, `#sinter_rules`, `#sinter_schedule`, and `#sinter_eval_native`.

---

## Architecture & Core Subsystems

```
  Lean 4 (.olean v4 + .server/.private / Live Lean.Environment / Binary MACHKENV)
        │  • Demand-driven .olean v4 cursor & persistent SINTCAT1 routing catalog (OleanCursor, OleanCatalog)
        │  • Proof-relevance Sort 0 & cold panic! cone pruning at ingress (ConePrune: relevantCone_erasure_eq)
        │  • Phase-gated kernel-verified @[sinter_rule] & @[csimp] rewrites, Float32/Float64 FMA, SmallInt
        ▼
  Composable Core & ANF-Perceus Functional Middle-End (Sinter/Core/*, Sinter/Perceus/*)
        │  • PassCombinators, GaloisFixpoint, Kincaid *-semiring AlgebraicAnalysis & Nat -> UInt64 unswitching
        │  • RepIso representation isomorphisms, FlatStructArray (0xfff8 inline K-word structs) & MonadUnbox SROA
        │  • Kruskal homeomorphic-embedding online Supercompile & 6-point FIPGrade SkewRig (FipModal)
        │  • Demand-keyed ModularSpec, hybrid 12-arg callback specialization & StateT iterator join lowering
        │  • O(N) AlphaHygiene binder freshening, fixed-point borrow inference, sibling read/proj hoisting,
        │    inline Perceus rc == 1 reset/reuse, O(1) consuming Array.pop, and closed static array/object pools
        ▼
  SinterSSA & StructuredRegion Lower IR (i64, f32/f64, v128 SIMD, Scoped Weak-Memory Atomics)
   ▲    │  • ScopedAeGraph, SuperblockSched, RegionMiddle & dominator Tree-Scan RegAlloc
   │    │  • Pre-verified native templates, ParallelScc multi-core codegen & identical code folding (Fold)
   │    │  • Zero-C Perceus + 2,048-slot Ueno-Ohori Incinerator SATB runtime with 128-step refill drop pacing,
   │    │    64-bit Knuth-D .udiv128 BigNat, 64-bit SWAR UTF-8, Chase-Lev work stealing & symbolic OS NativePorts
   │    │  • Multi-arch weak-memory models: IMM, x86-TSO, ARMv8-MCA + Ifetch/ISB hot-splice coherence
   │    ▼
   ├──► Linux x86-64 (ZellicX86)  ──► Static ELF64 / .so (0 DT_NEEDED) & LazyStubJit / MetaAbiBridge
   ├──► macOS ARM64 (LNSym Arm)   ──► Ad-hoc signed Mach-O64 / .dylib (0 external LC_LOAD_DYLIB)
   ├──► WebAssembly 2.0 + simd128 ──► Freestanding .wasm (0 imports) & Wasm -> Wasm optimizer
   └──► MegaGhidra & Foundry      ──► Multi-ISA lifter/decompiler (x86-64, ARM64, sBPFv3) & 2LTT/Exo DSLs
```

---

## CLI Reference (`sinterc`)

### Build `sinterc` and Run the Full Kernel Environment Audit

```sh
lake build Sinter sinterc sinter-check-env libsinter_meta_jit
.lake/build/bin/sinter-check-env
```

### Compile `.olean` Modules, Batches, Live Daemons, Staged DSLs, and Lifted Binaries

```sh
# 1. Freestanding Linux x86-64 static ELF or signed macOS ARM64 executable:
.lake/build/bin/sinterc compile-olean App.olean --entry main --exe -o build/app
.lake/build/bin/sinterc compile-olean App.olean --entry main --target arm64 --exe -o build/app_macos

# 2. Dual-ISA zero-C shared libraries (.so + .dylib) with parallel codegen:
.lake/build/bin/sinterc compile-olean "$(lean --print-libdir)/Init/Prelude.olean" Lib.olean \
  --target all --jobs 8 --out-dir build --name mylib

# 3. Freestanding WebAssembly 2.0 + simd128 + return_call (and Wasm -> Wasm superoptimizer):
.lake/build/bin/sinterc compile-olean Lib.olean --entry run --wasm -o build/lib.wasm
.lake/build/bin/sinterc optimize-wasm input.wasm -o build/opt.wasm

# 4. Resident batch server (JSON or whitespace argv lines, persistent SINTCAT1 catalog + SINTCMX3 stencils):
.lake/build/bin/sinterc batch --stdin

# 5. Sub-200 us live incremental delta server (PING | INSPECT | PATCH_DECL | ADD_RULE | RUN | CHECK | QUIT):
.lake/build/bin/sinterc daemon Project.olean --entry step

# 6. Checked closed-Boolean reflection in an isolated Linux child:
.lake/build/bin/sinterc decide Inputs.olean --entry Goal.check --expected true

# 7. Staged 2LTT / First-Futamura / Exo SIMD guest specialization:
.lake/build/bin/sinterc specialize-dsl crc64 --target all --out-dir build
.lake/build/bin/sinterc specialize-dsl horner4 --wasm -o build/horner4.wasm

# 8. Multi-ISA verified ISLE lifting & pure-Lean decompilation (x86-64, ARM64, Solana sBPFv3):
.lake/build/bin/sinterc lift 4839c87204 --roundtrip
.lake/build/bin/sinterc decompile 4885ff7407b801000000eb05b802000000c3 --arch x86_64
.lake/build/bin/sinterc decompile '2f10000000000000 3700000010270000 9500000000000000' --arch sbpf
```

For batch and `--incremental` workflows:
- Supply immutable toolchain paths via `--lib-list` (indexed automatically into `.lake/sinter-catalog-<hash>.bin` and `<catalog>.units/`).
- For closed native entry sets, `ModularSpec.Session` resolves demand-keyed symbolic workers and native stencils across edits (`MODULAR` profile lines report worker hits, native hits, and fallbacks), while `--incremental` retains up to 48 lowered modules and their unlinked native stencils in memory, splicing the runtime, placing and relocating user blocks, and re-verifying containers on every output.

---

## Trust Boundary & Verification Scope

Sinter distinguishes unconditionally proved components from explicit open obligations and operational boundaries:

- **Inspectable Assurance Ledger**: Run `#eval Sinter.Assurance.AssuranceLedger.entries` and `#eval Sinter.Assurance.AssuranceLedger.remaining` in [AssuranceLedger.lean](Sinter/Assurance/AssuranceLedger.lean) to inspect every discharged stage theorem, open universal contract, positive execution witness, and `#tooth` boundary counterexample.
- **Middle-End, RegAlloc & Upfront Emission Certificates**: `MiddleEndRegionSound` and `ContainerLoaderSound` are discharged in-kernel; `RegAlloc.linearScanAlloc_nonAliasing`, `X86Moves.parallel`, `ArmMoves.parallel`, `X64.emitModuleX64_certified`, and `Arm64.emitModuleArm64_certified` are machine-checked without `sorry` or custom axioms, and standalone compilation additionally replays `checkNativeModuleX64` / `checkNativeModuleArm64` unless `--fast` is requested.
- **Weak-Memory & Hot-Splice Models**: `Sinter/Memory/*` mechanizes IMM, x86-TSO, ARMv8-MCA, ARMv8 instruction-fetch (`DC CVAU; DSB ISH; IC IVAU; DSB ISH; ISB`) hot-splice coherence, Perceus DRF, and Release/Acquire shared-promotion & Chase–Lev protocols. Hardware floating-point rounding and host OS syscall behavior (`NativePorts` Linux/Darwin process shims) are tested differentially rather than modeled as OS kernel semantics.
- **Operational Mode (`--allow-partial`) vs. Pure Logical Cones**: `--allow-partial` lowers Lean `@[implemented_by]` operational bodies and erases runtime-irrelevant `lcProof` markers for executable compilation (`containsPartialDefs=true`). Logical reflection (`sinterc decide`, `OpenDecision`, and `Assurance.ConePure`) strictly rejects partial definitions, custom axioms, bodyless opaques, and unverified rewrites.
- **Open Universal Contracts**: The six open universal classes in [StageObligations.lean](Sinter/Assurance/StageObligations.lean) (including the pinned LNSym ARM64 model's unimplemented exclusive-load `LDAXR` path documented by `IsaSimulation.ArmLimit.no_return`) remain explicit hypotheses on `apex_olean_to_dual_silicon_whole_system_sound` until each universal induction is constructively discharged.

---

## License

Copyright (C) 2026 Ember Arlynx and contributors.

Sinter is free software: you can redistribute it and/or modify it under the terms of the **GNU Affero General Public License as published by the Free Software Foundation, version 3 of the License (`AGPL-3.0-only`)**. See [LICENSE](LICENSE) for the full license text.
