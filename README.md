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

Lake passes the root and imported `.olean` files of eligible `lean_exe` targets directly to `sinterc` (and eligible `Module:dynlib` / `precompileModules` plugins directly to `sinterc compile-ir --plugin`), deferring `.c` emission unless a native C target or fallback actually needs it. A successful executable build produces a static ELF in `.lake/build/bin` without compiling module C files or invoking a system C compiler. Across multi-module builds on Linux, Lake also runs a single-threaded pre-`task_manager` copy-on-write `fork()` compiler server and one shared `AF_UNIX` `sinterc decide-daemon` across all module jobs. Interpreter support and custom link inputs use the usual native build, and any target declined by Sinter falls back to `leanc` automatically (`lake +sinter -v build` logs the reason; `LAKE_SINTER_BACKEND=off` disables direct builds).

The installed Lean also accelerates elaborator-side `Lean.Meta.{whnf,isDefEq}` reductions and compiles hot metaprograms, custom tactics, macros, parsers, and `simproc`s on demand (with persistent on-disk native caching across processes).

**Kernel trust.** Both `lean` and `leanchecker` use successful conversion results from the bundled `providers/bin/sinterc` directly. The worker and its code generator are part of the trusted base. The kernel checks the provider’s real path (and `SO_PEERCRED` socket identity) relative to the running executable. An unbundled path, refusal or malformed reply leaves conversion to Lean. Set `LEAN_SINTER_WORKER=off` to disable the worker. Run `lake +sinter env leanchecker --fresh MyProject.Root` to verify an import closure in parallel (`7.10×–13.78×` faster than stock `leanchecker --fresh` across 10 benchmark closures).

---

## Overview & Formal Assurance Footprint

Sinter compiles Lean 4 `.olean` v4 compacted object graphs (including `.olean.server` and `.olean.private` module-system companions, live `Lean.Environment` reflections, and `MACHKENV` binary slabs), WebAssembly 2.0 (`wasm32` + `simd128` + `return_call`), and `sBPFv3` programs directly into:

- **Freestanding Linux x86-64 static ELF64 executables** (`sinterc compile-olean ... --exe -o app`, `ET_EXEC`, `0 DT_NEEDED`),
- **Ad-hoc signed Apple Silicon macOS Mach-O64 executables** (`--target arm64 --exe`, `MH_EXECUTE`, SHA-256 code directory),
- **Standalone zero-C shared libraries** (`lib*.so` on Linux x86-64 with `0 DT_NEEDED`; `lib*.dylib` on macOS ARM64 with `0` external `LC_LOAD_DYLIB`),
- **Freestanding WebAssembly 2.0 + `simd128` + `return_call` modules** (`--wasm` and `optimize-wasm`), and
- **Arena-free Lean 4 `--load-dynlib` native C-ABI plugins** (`--plugin`).

Every module in `Sinter/` is audited by `sinter-check-env` ([Sinter/EnvAudit.lean](Sinter/EnvAudit.lean)), scanning **103,243+ declarations and 48,345+ kernel-checked theorems across 482 Sinter modules** (with every module building under `< 3.0 GB` RSS) for:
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
| **Executed CPU Time** | **`0.963×–0.972×` (faster than `leanc -O3`!)** | **`24–25 / 46`** | Leads on `percolator-lean` (`5.75×` faster), `seLe4n` (`5.68×`), `LeanSerde` (`3.79×`), `beamc` (`2.65×`), `lean-regex` (`2.66×`), `firelang` (`2.35×`), `lean4-json-schema` (`2.13×`), `L4YAML` (`1.87×`), `duper` (`1.66×`), `YUP` (`1.57×`), `ship-your-interpreter` (`1.50×`), `SPHINCS-` (`1.45×`), `lean-web` (`1.43×`), `yuami` (`1.35×`), `svgolf` (`1.38×`), `mojo-grimoire` (`1.22×`), `theseus` (`1.23×`), `noperts` (`1.20×`), `bald` (`1.12×`), `invargent` (`1.05×`), `talos` (`1.04×`), `LeanCIL` (`1.04×`) |
| **Process Peak Resident Memory (`VmHWM`)** | **`0.233×` (`4.29×` less RAM)** | **`46 / 46`** | Sum of all 46 full-input Sinter live-heap peaks is **`50,680 B` (`50.7 KB` total across 46 programs!)**; scaling inputs `10×` adds `216 B` (`anneal` `127.2 MB → 2,048 B` = `62,109×` smaller, `lasm` `48.0 MB → 2,112 B` = `22,727×` smaller), `0 B` residual on `92 / 92` runs |
| **Full `.lean` Source → Linked Executable** | **`0.574×–0.591×` (`1.69×–1.74×` faster)** | **`45 / 46`** | Includes Lean front-end elaboration + native emit |
| **Post-`.olean` Backend + Link** | **`0.339×` (`2.95×` faster)** | **`45 / 46`** | Direct zero-C ELF64 emit + certificate replay (`0` `clang`/`ld`) |
| **Stripped Executable Size** | **`0.00575×` (`174×` smaller)** | **`46 / 46`** | `15.6–73.7 KB` static ELFs vs. `4.3–92.7 MB` (`5,596×` smaller on `lean-regex`) |
| **Zero-Iteration Process Startup CPU** | **`0.100×` (`10.0×` faster)** | **`46 / 46`** | `0.33 ms` median vs. `3.30–39.38 ms` |

### 2. Full Standalone Applications, Math Kernels & Data-Structure Suites

| Application / Workload | Build / Size / Memory Advantage | Runtime vs. `leanc -O3` |
|---|---|---|
| **`Charter/lean-codec`** (1,879 binary codec tests) | **`498 KB` vs. `137 MB` stripped (`186.6×` smaller)**, **`29.8×` lower RSS** | **`5.46×` faster** |
| **`abc`** (31-case search & numeric suite) | **`138.5 KB` `0 DT_NEEDED` (`31.7×` smaller)**, `0` search heap allocations | **`5.03×` faster (`31 / 31` wins)** |
| **`seLe4n`** (capability microkernel kernel) | **`16.3 KB` vs. `4.31 MB` (`265×` smaller)**, **`40 B` peak live heap (`2.08 MB` vs. `9.02 MB` RSS)** | **`5.68×` faster (`5.73 ms` vs. `32.05 ms`)** |
| **`leanprover/con-leche`** (`olean-compare`, `2,670` imports, `309K` LOC) | **Cold verified compile `18.30–20.06 s` vs. `175.34 s` (`8.74×–9.58×` faster!)**; **`10.55 MB` static ELF vs. `161.9 MB` (`15.3×` smaller)** | **`2.04×` faster & `19.4×` less RAM** on 19-module `--views` (`25.7 ms / 4.4 MB` vs. `52.4 ms / 85.8 MB`, `43 / 43` CLI checks); **`7.17×` faster** on symlinked views; **`9.54×` faster** on `--reads --levels Init.Data.Nat.Basic` |
| **`vjeux/lean-web`** (`lean-web-raster`, `714` imports, `Float32.fma`) | **`4.72 MB` static ELF vs. `7.47 MB` (`36.8%` smaller)**, **`1.50×` lower RSS** | **`1.55×` faster (`3.00 ms` vs. `4.65 ms`)**, bit-identical 4-frame antialiased output |
| **`Seymour` $R_{10}$ matroid minors** (`120,000` determinants) | **`27.7 KB` vs. `4.31 MB` (`156×` smaller)**, **`2.20×` lower RSS** | **`2.29×` faster (`402.7 ms` vs. `924.0 ms`)** |
| **`FlatStructArray`** (`65,536` 4-word `ENode4` rows, `1M` updates) | **`0` element boxes** (`1` buffer alloc vs. `1,065,537`), **`-33.3%` live bytes**, **`-99.93%` L2 demand misses** | **`3.25×` faster (`4.12 ms` vs. `13.38 ms`)** |
| **`Std.Tactic.BVDecide` CaDiCaL LRAT Checker** (`1,000` runs) | **`248 KB` vs. `4.79 MB` (`19.3×` smaller)**, **`10.8–112 KB` peak live heap (`4.3×` lower RSS)** | Verified on pigeonhole UNSAT, RAT, and deletion certificates (`1.05×–1.12×` faster on `op.hint` at `416 B` live heap) |
| **42-Workload Native Corpus (`42 PASS, 0 SLOW, 0 FAIL`)** | **`13 / 42` outright faster than `leanc -O3`** (`bitvec256_keccak_merkle` **`7.52×` faster**, `ssa_regalloc_liveness` **`7.22×` faster**, `monad_reader_state_except` **`5.95×` faster**, `goldilocks_ntt_poly` **`4.17×` faster**, `church_stream_pipeline` **`3.09×` faster**, `fft_radix2` **`1.84×` faster**, `bvh_raytrace_f64` **`1.43×` faster**, `persistent_trie` **`1.30×` faster**, `utf8_json_dom_transform` **`1.05×` faster**); `eqsat_egraph` shared array clones `6,785 → 0`; `stirling` `0 B` allocated | `42 / 42` native (`84 / 84` digests + `84 / 84` dual-ISA x86-64/ARM64 certs) and `58 / 58` Wasm workloads verified |

### 3. `lean4-sinter` Toolchain (`lake +sinter`), `leanchecker --fresh` (`7.10×–13.78×` Faster) & Sub-Millisecond Daemons

- **Fresh Import-Closure Kernel Certification (`lake +sinter env leanchecker --fresh`, 8 CPUs vs. stock `v4.37.1`)**:
  - **Total across all 10 benchmark closures: `1,343.93 s → 141.53 s` (`9.50×` faster summed wall time, `9.24×` geometric mean)**:
    - `Sinter.Runtime.FixedPrefix`: `174.51 s → 12.66 s` (**`13.78×` faster**)
    - `Sinter.Runtime.Prefix.BigNat`: `119.86 s → 11.01 s` (**`10.88×` faster**, half the RSS on 1 thread `2.91 → 1.47 GB`)
    - `Series.Misc.ENat`: `186.41 s → 19.47 s` (**`9.57×` faster**)
    - `Sinter.Runtime.Prefix.Allocator`: `101.48 s → 10.81 s` (**`9.38×` faster**)
    - `Seymour.Basic.Basic`: `359.16 s → 38.57 s` (**`9.31×` faster**)
    - `ForbiddenMatrix.Containment`: `85.29 s → 9.80 s` (**`8.70×` faster**)
    - `Mathlib.NumberTheory.FactorisationProperties`: `96.74 s → 11.21 s` (**`8.63×` faster**)
    - `Mathlib.Combinatorics.Enumerative.Stirling`: `87.41 s → 10.47 s` (**`8.35×` faster**)
    - `equational_theories.MemoFinOp`: `81.53 s → 10.27 s` (**`7.94×` faster**)
    - `Std.Tactic.BVDecide`: `51.54 s → 7.26 s` (**`7.10×` faster**)
  - Even pinned to **1 thread** (`LEAN_NUM_THREADS=1`), spine-batched $O(N)$ checked `infer_app` (`21.89×` faster on 256-arg dependent telescopes) + flat linear-probing checker caches speed up all 8 single-thread roots by **`1.374×` geomean (`-24.5%` CPU)**.
- **Elaboration, Metaprogramming & `lake +sinter build`**:
  - **Elaborator-side `Lean.Meta.{whnf,isDefEq}`**: **`22.41×` faster inner (`3.49×` full-process)** dependent `Meta.isDefEq` and **`1.57×–1.60×` faster** inner `by decide` / `simp +decide` while preserving `.reducible`/`.instances` transparency; `9.81×–12.49×` faster on the 97-goal `FixedPrefix.lean` (`92.77 s → 7.43–9.46 s`, `2.59×` lower RSS).
  - **On-Demand Tactic & Macro JIT (`libsinter_meta_jit.so`)**: `0` `dlopen`s on cold Mathlib modules; **`1.70×` faster** on `MathlibTest.Tactic.Ring.Ring` (`3.38 → 1.99 s`), **`1.28×` faster** on `Mathlib.Analysis.Complex.ExponentialBounds`, **`5.58×–6.05×` faster** on `Module.lean`, **`3.40×–3.86×` faster** on `Rewrite.lean`, **`2.71×` faster** clean 7-module `tests/meta_jit` package build, and `100%` native execution across custom macros, term elaborators, `simproc`s, and initialized globals (with persistent `.lake/build/sinter-meta/` disk caching and zero-`clang` `Module:dynlib` `.so` generation).
  - **Live Resident `PATCH_DECL + RUN` (`sinterc daemon`)**: `67.4 µs` median (`98.2 µs` p99) across `225,433` `LeanCIL` decls; `142.9 µs` median across `255,221` `con-leche` decls; **`968 µs` warm** `ModularSpec` dual-ISA rebuilds; **`32.6×` faster** parallel `--verify` certificate replay (`100.5 ms` on 13,380-decl `PFR`).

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
