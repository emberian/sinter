# Sinter

Sinter is a compiler written in Lean 4. It reads Lean `.olean` files and emits native x86-64, AArch64 or WebAssembly code. On Linux x86-64 it can produce a freestanding static executable directly, without generating C or running a system linker. Programs that call foreign libraries use a [dynamic executable](#calling-c-from-lean) instead.

Start with [`sinter-build`](#compile-a-lean-source-file) for a fresh build from source. For an existing Lake project, use the [Lean fork](#install-the-lean-toolchain-on-linux-x86-64) or add a [Lake facet](#add-a-lake-facet). For prebuilt modules and other targets, see [compiler commands](#compiler-commands) and [measurements](#linux-measurements).

> **Kernel trust.** The fork’s `lean` and `leanchecker` trust successful conversion answers from the bundled `providers/bin/sinterc`. The worker, code generator and native code it runs are part of the trusted base. Set `LEAN_SINTER_WORKER=off` to disable worker reduction. For an independent check, replay the built modules with stock Lean. [Verification scope](#verification-scope) describes what the compiler checks.

## Compile a Lean source file

On Linux x86-64 with stock Lean v4.37.1, a C compiler, GNU coreutils and
`curl`, run this from the repository root. The [preparation script](host/prepare-source.sh)
downloads seven pinned [Trjitt inputs](host/trjitt-inputs.sha256) for the
compiler and verifies their checksums. For an offline build, set
`SINTER_TRJITT_SRC` to a local [checkout of the pinned revision](https://github.com/emberian/trjitt/tree/d4705351543bee11a0c889a69591e6e75f63a284).

```sh
bash host/prepare-source.sh
lake build sinter-build sinterc
lake env .lake/build/bin/sinter-build . tests.observations.Dispatch \
  --entry Dispatch.run -o app --report plan.json
./app 3
# 178
```

Here `.` is the source root, `tests.observations.Dispatch` names
[the file](tests/observations/Dispatch.lean), and `Dispatch.run` is the
`Nat → Nat` function to compile. The launcher follows local imports, looks
for verified replacements and checks the emitted code. `plan.json` records
the entry it compiled, the proposals it tried and where the build spent time.
Only build trusted sources. Lean can execute code during elaboration and
initialization.

Use `--plan-only --report plan.json` in place of `-o app --report plan.json`
to inspect the optimizer's choices. Add `--compare-native` to an executable
build to compare the original and selected machine code and see compiler
phase times for both. See the [source build guide](tests/observations/README.md#build-from-source)
for import handling, project limitations and fresh comparisons with stock Lean.
The [fresh compilation plan](tests/observations/FreshCompilation.md) traces
where the compiler can skip a pass, share a checked analysis or release
an intermediate result, and describes how to measure each change.

## Install the Lean toolchain on Linux x86-64

Install `leanprover/lean4:v4.37.1` with elan and keep it installed. The new toolchain shares its headers, libraries and standard library modules. From this repository, point `LEAN_SRC` at a checkout of [the matching fork branch](https://github.com/emberian/lean4-sinter/tree/lean4-sinter-v4.37.1). Adjust the libc++ include path and choose a new destination directory.

```sh
LEAN_SRC=/path/to/lean4-sinter \
LIBCXX_HEADERS=/usr/lib/llvm-19/include/c++/v1 \
  bash host/build-lean4-sinter.sh "$HOME/.toolchains/sinter"
elan toolchain link sinter "$HOME/.toolchains/sinter"
```

The installer needs Clang, libc++ headers, a C compiler and GNU binutils. It reuses a complete set of provider artifacts from `.lake/build` or builds them in a temporary directory. For the latter it uses `curl` and `sha256sum` to fetch and verify sources from [Trjitt](https://github.com/emberian/trjitt/tree/d4705351543bee11a0c889a69591e6e75f63a284). For an offline install, set `SINTER_TRJITT_SRC` to a checkout of that revision.

In a compatible project, select the toolchain per command. The project’s `lean-toolchain` and Lake configuration can stay unchanged.

```sh
lake +sinter build
lean +sinter MyProof.lean
lake +sinter env leanchecker --fresh MyProject.Root
```

For eligible `lean_exe` targets, the matching fork and installer run the same observation planner as `sinter-build --explore` on the project's compiled modules, with `main` as the entry. The bundled planner hands a checked replacement to the linked Sinter backend with native verification enabled. Planning costs time even on a miss. It does not run the resulting program. Use trusted projects as with ordinary Lean elaboration.

For a fresh target with multiple jobs, Lake can start one planner while source files build. It loads the fixed compiler imports before receiving the project manifest. The planner checks that manifest, entry ownership and project initializers before enabling project extensions. Use `LAKE_SINTER_PRELOAD=off` to run the same planning steps sequentially. The [host guide](tests/observations/README.md#native-handoff) covers the worker override and report fields.

Run `lake +sinter -v build` to see the selected strategy or the reason for declining. If the planner cannot use exactly Lake's project inputs, finds project initializers, or produces no usable replacement, Lake continues with the existing Sinter object and whole-program routes, then `leanc` if needed. A custom worker keeps its own build path. Use `LAKE_SINTER_PLANNER=off` to skip search or `LAKE_SINTER_BACKEND=off` to use the standard builders. Reinstall the toolchain to pick up both the Lake change and the private planner modules.

Lake defers C generation where possible and can build eligible `Module:dynlib` plugins from Lean IR. Plugins use C metadata and a linker. The [fork README](https://github.com/emberian/lean4-sinter/blob/lean4-sinter-v4.37.1/README.md) covers import checkpoints, the shared decision worker and JIT controls.

## Add a Lake facet

With stock Lean v4.37.1, add Sinter to `lakefile.toml`. The `sinter` library facet builds native libraries alongside Lean artifacts when Lake builds `MyApp`. The package facet `lake build :sinter` also builds the executable.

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

For example, define `fact` in `MyApp.lean` and import it from `Main.lean`.

```lean
-- MyApp.lean
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n
```

```lean
-- Main.lean
import MyApp

def main : IO Unit := IO.println (fact 40)
```

```sh
lake build :sinter
.lake/build/bin/my-app
# 815915283247897734345611269596115894272000000000
```

With `lakefile.lean`, make the package facet a default target so that plain `lake build` includes the executable.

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

Sinter discovers `main` returning `IO Unit` or `IO UInt32`, optionally taking `List String` for command-line arguments.

## Linux measurements

These Linux x86-64 runs used Lean v4.37.1 on shared hosts. Each IP number identifies a benchmark report and its particular compiler snapshot. The linked code and tests show what ran. Timings from different snapshots have different controls.

### Community Zoo

The [Zoo harness](tests/community_zoo.py) runs selected modules with checksum drivers from 46 pinned repositories. All 46 full-input checksums matched `leanc -O3 -DNDEBUG` in [IP59](https://github.com/emberian/sinter/commit/eb85a40) and again in [IP78](https://github.com/emberian/sinter/commit/640e274). These are workload results. Building an entire upstream package can have different costs.

| IP59 measurement | Median Sinter / Lean | Lower with Sinter |
|---|---:|---:|
| Process CPU, serial run | 0.972× | 24/46 |
| Process wall time, serial run | 0.985× | 23/46 |
| Process peak RSS (`VmHWM`) | 0.235× | 46/46 |
| Source through link | 0.591× | 45/46 |

The serial run used seven alternating pairs and included startup. Rotating the same binaries gave **0.963× CPU and 25/46 wins**. The median hides real slowdowns. `lean4-parseit` used **3.659×** Lean’s CPU in the serial run. The separate heap profiles ended with zero residual bytes. Their live peaks summed to 50,680 bytes across independent runs, a different measure from process RSS.

In an earlier size comparison (IP51), stripped binaries were smaller on all 46 workloads. The median ratio was 0.00575×, about 1/174 of the reference size. In IP66, the installed compiler achieved a 3.93× geometric mean speedup for the backend and link, or 1.81× including the frontend. IP75 separately measured a geometric mean speedup of **2.230×** for eleven direct backend builds. The corresponding clean Lake builds were slightly slower than stock (**0.978×** speedup).

### End-to-end Lake builds

These medians compare stock Lean v4.37.1 with [Sinter](https://github.com/emberian/sinter/commit/9ece541) and the [Lean fork](https://github.com/emberian/lean4-sinter/commit/f2451fd) installed together. The first compiler job can run while the server preloads imports. Later jobs can reuse the validated import graph. Sinter indexes declarations once per demand walk. Across these three projects, **clean builds took 7–16% less time and edits took 9–11% less time**. Unchanged builds were about **1.8× faster**.

| Zoo slice | Clean (ms) | Up to date (ms) | Main edit (ms) |
|---|---:|---:|---:|
| lasm | 844 → 782 | 143 → 80 | 544 → 485 |
| mojo-grimoire | 944 → 794 | 144 → 80 | 543 → 494 |
| theseus | 1,344 → 1,196 | 144 → 79 | 643 → 576 |

The [Lake benchmark](tests/bench_lake.py) ran five alternating pairs with four Lean threads. Each fresh project gets a clean build, three unchanged builds and an edit that adds one to the printed result. All three slices selected whole-program compilation. The benchmark compares module files byte for byte and runs each executable on three inputs, checking that the edit takes effect. Timings include Lake startup and exclude output comparisons. The small samples on a shared host make these estimates sensitive to scheduling.

Use the same source directories as the Zoo harness and pass the two installed toolchain roots.

```sh
python3 tests/bench_lake.py --pairs 5 --sources "$ZOO" --stock "$STOCK" --sinter "$SINTER"
```

### Repeated edits in one Lake session

With the [Lean fork](https://github.com/emberian/lean4-sinter/commit/5d6ba80), run `lake build-batch bench` for an executable named `bench`. Send one `build` line after each edit and wait for `OK` or `ERR <code>` on stdout. Send `quit` or close stdin to release the compiler server and Sinter worker. After a toolchain or environment change, start a new session.

On Linux x86-64 with [Sinter](https://github.com/emberian/sinter/commit/2a97a64), the session saved **34–42% of the elapsed build time** across eight requests on the first three projects. Each sequence started clean, checked the unchanged project, edited Main three times, edited an imported definition, edited Main once more and checked the unchanged project again. The times below are medians in milliseconds, rounded. The dependency column compares the session directly with stock.

| Project | Main, stock | Main, fresh Sinter | Main, session | Dependency, stock → session |
|---|---:|---:|---:|---:|
| lasm | 544 | 485 | 188 | 642 → 463 |
| mojo-grimoire | 544 | 507 | 184 | 643 → 479 |
| theseus | 644 | 567 | 251 | 743 → 678 |
| lean4-parseit | 544 | 763 | 464 | 743 → 836 |

The [session benchmark](tests/bench_lake_session.py) uses four Lean threads, checks the changed answer on three inputs, compares module bytes across all tools and compares executable bytes between Sinter modes. The first three projects used three alternating rounds each. ParseIt used two. Its dependency edits still cost 13% more than stock. The savings require a live session, with memory retained between requests.

### Cold con-leche builds

The **roughly 19 s** cold build of `olean-compare` from `leanprover/con-leche` used a new compiler process starting from 2,670 compiled inputs, with no project compilation cache. Filesystem caches were left in place. IP75 requested 16 workers and included native certificate replay, packaging and writing the executable. The recorded `leanc -O3` reference from generated C took 175.34 s.

| IP75 snapshot on the same host | Installed catalog and archive | Without catalog |
|---|---:|---:|
| [Earlier compiler](https://github.com/emberian/sinter/commit/3c6cbc8) | 19.66 s | 18.86 s |
| [Later compiler with debug information](https://github.com/emberian/sinter/commit/1c92d39) | 23.66 s | 25.98 s |

The later installed run was **7.41×** faster than the recorded C build. The two paths produced identical static executables within each row and passed 43/43 stdout and exit-status checks. Several changes landed between rows. IP75 also measured **112.29 s** for a separate clean `lake +sinter build` from source on the earlier compiler with the updated fuel budget. The archive reused 170 of 5,242 procedures on the later installed run. [IP93](IP93_REPORT.md) raised reuse to 591 of 5,249 on a newer compiler. Most lifted lambdas came from project code outside the standard-library archive.

### Checking proofs and running metaprograms

- **Parallel `leanchecker --fresh`** ran **about 9.5× faster** (9.47× geometric mean) across ten import closures in the integrated [IP64 fork](https://github.com/emberian/lean4-sinter/commit/40254ba). Summed process wall time fell from 1,401.04 to 144.00 s (9.73×) on an eight-CPU allocation. Peak RSS rose on some closures, including Seymour. The comparison includes the entire fork.
- **Metavariable-neutral `Meta.isDefEq`** treats distinct unassigned applications as rigid locals during a probe. IP72’s dependent equality fixture went from 1,818.52 to 85.51 ms **inside the calls (21.27×)** and 2.207 to 0.482 s for the **whole process (4.58×)**. The control was the earlier fork with the IP62 hooks. Only a positive equality closes the probe. Lean retains control of assignments.
- **Demand JIT for kernel decisions** lowers the root first and compiles reachable bodies on a stub miss. In [IP71](https://github.com/emberian/sinter/commit/eac4716), the typed Allocator capture took **0.674 ms** to plan, excluding quotation, decoding, purity checks and execution. On the separate Shape capture, execution reached 54 procedures. A new root in the same session compiled one more in 411 µs. All 160 queries in the three measured Prefix files took the graph path. Their speedups cannot be credited to demand compilation. The separate clean 40-module `FixedPrefix` build took 144.03 s stock and 83.69 s on the fork, with matching module hashes.
- **Metaprogram JIT** compiles hot interpreter entries on demand. The [adaptive policy](https://github.com/emberian/lean4-sinter/commit/a4490eaaa66f8ad1adbca5e4479ee3daf2863af5) waits longer on imported helpers when a tactic touches many declarations. With the same [SSA provider](https://github.com/emberian/sinter/commit/e66845c), the sum of median times on Ring, Rify, Slope and Colon fell from 10.605 s to 7.871 s. Stock Lean took 7.808 s. The four [focused tests](tests/meta_jit/README.md) took 1.534 s versus 5.114 s stock. These are four interleaved rounds of fresh processes with warm caches. All module bytes matched stock.

## Compiler and runtime

The `.olean` reader follows dependencies from the requested entries. It discovers `.olean.server` and `.olean.private` companions, erases proofs, specializes functions and lowers to administrative normal form (ANF). Perceus inserts ownership operations before lowering to SSA. The structured optimizer feeds the native and WebAssembly backends.

### Separate compilation

Compile a consumer with the provider’s `.sinter.rmeta` interface or the header of its `.sinter.o`. The [linker](Sinter/Object/ThinLink.lean) selects reachable procedures, resolves relocations and replays the final native image. It writes a Linux x86-64 executable. `compile-mod --target arm64` can emit AArch64 code for a module.

```sh
sinterc compile-mod Base.olean -o Base.sinter.o
sinterc compile-mod Middle.olean --deps Base.sinter.rmeta -o Middle.sinter.o
sinterc compile-mod Driver.olean --deps Middle.sinter.o -o Driver.sinter.o
sinterc link-mods Driver.sinter.o Middle.sinter.o Base.sinter.o --entry Driver.run -o app
```

An ABI-compatible change to `Base` normally needs a new provider object and a relink. With `--thinlto` on a consumer, changing a recorded unfolding also requires recompiling that consumer. An interface digest detects corruption but cannot authenticate the provider. Modules requiring imported bodies or whole-program contracts may need `compile-olean`.

In the [IP82 fixture](tests/run_module_objects.sh), a resident eight-module rebuild from existing `.olean` files took a median of 16.438 ms versus 18.766 ms for whole-program compilation. Fresh processes reversed the result, at 49.067 versus 43.479 ms. Whole-program compilation also won on the smaller fixture.

The [Lake module facet](https://github.com/emberian/lean4-sinter/commit/deba14bfcadd2dd572e53c1b631709ad61496f79) caches `.sinter.o` files. Request one with `lake +sinter build +Name:sinter.o`. Lake falls back to whole-program compilation if the interfaces lack required definitions. In [IP96](IP96_REPORT.md), a fresh CLI rebuild of a small caller of a precompiled con-leche bundle took 7.85 s versus 21.26 s for the whole program. Editing the bundle root reversed the result, at 52.08 s versus 23.22 s. These timings start from compiled Lean modules.

A [subsequent linker change](https://github.com/emberian/sinter/commit/31d40e2403ac63be3cb21d4bd65562372e1e5a6d) parallelizes instruction replay and reuses decoded slots after relocation checks. For the same con-leche caller workload, median **link time alone** fell from 7.84 s to 5.61 s in fresh processes and from 8.04 s to 5.65 s in resident workers. Each mode used three pairs. The linked bytes matched in every pair.

[Resident linking](Sinter/Object/ThinLink.lean) reuses validated placements and instruction checks when their inputs match. The initial implementation reduced warm links from 5,698 ms to 141 ms for two alternating caller edits, but moving the entry cost 2.94 s. [Provider-first placement](https://github.com/emberian/sinter/commit/21dd079) changes the ELF layout to keep providers stable across caller edits. Median warm links took 111 ms for a stable-size edit, 128 ms for a length change and 198 ms for adding or removing a procedure. Fresh links took 5.30 s. All 176 behavior checks matched the earlier version. Lean proves that resident and fresh links agree on successes and refusals. The worker keeps one successful snapshot with a 64 MiB limit on serialized inputs.

IP96 also found that GNU `strip --strip-all` moved the text address on older debug executables. The current [ELF writer](Sinter/Object/Elf64Exe.lean) reserves the program headers ahead of the text. The [unwind regression](tests/DwarfUnwind.lean) checks that stripping preserves the entry point and executable code. The [layout theorem](Sinter/Assurance/ElfDebug.lean) covers the compiler’s final debug file before external tools modify it.

### Automatic vectorization

The [autovectorizer](Sinter/Core/AutoVectorize.lean) packs independent adjacent operations and lowers contiguous counted maps to pairs with a scalar tail on x86-64, AArch64 and Wasm. It preserves ordered reductions. Arbitrary recursive loops need to reach the counted-map representation before they can use whole-loop vectorization.

IP83’s x86-64 flat-add loop ran about 1.89× faster, but a pair of scalar multiplies in `mandelbrot` took extra shuffles and slowed the program by about 20%. The [revised selector](https://github.com/emberian/sinter/commit/53d66dc459a3c6ea4e8420bc23e0f70388fcd742) accounts for packing costs and avoids speculative pairs inside recurrences. On the matched IP83 inputs, the resulting `mandelbrot` libraries matched the scalar control byte for byte. Flat add kept its vector instructions and ran **1.83× faster** on both odd and even lengths. All 84 native outputs and 58 Wasm cases matched their references.

[Flat product arrays](Sinter/Core/FlatStructArray.lean), [register allocation](Sinter/Backend/RegAlloc.lean) and [hot/cold block placement](Sinter/Opt/CodeLayout.lean) also have workload-specific effects. IP76’s varying-row probe eliminated 250,000 allocations, while the eight named corpus and Zoo programs produced unchanged executables. IP78 cut x86-64 spill counts but increased AArch64 spills on `myers_diff_patch`. IP85’s layout pass shortened loop spans but increased total x86-64 code size. `lasm` and `lean4-parseit` slowed down in both Zoo runs.

### Calling C from Lean

```sh
sinterc compile-olean Demo.olean --exe --allow-ffi --link-lib m -o demo
```

[Linux x86-64 FFI](Sinter/Frontend/ForeignAbi.lean) accepts fixed SysV prototypes for unsigned integers, floating point, `Bool` and borrowed `String` or `ByteArray` inputs (IP84). Slices normally pass a pointer and a byte length. C must neither mutate nor retain them. Variadic calls, callbacks and stack arguments are unsupported. Only reachable imports add the dynamic loader, libc and requested libraries. **The C prototype, callee and loader are trusted.** A mismatched prototype can corrupt the process.

### Lean IR and native plugins

The [IR lifter](Sinter/Frontend/LeanIrToAnf.lean) translates Lean’s explicit reference-count operations directly to SSA. A token orders effects so the compiler can reuse the optimizer without inserting ownership operations again. The Linux metaprogram JIT and module plugin compiler use this path for all supported declarations. Raw calls carry up to 16 words, including floating-point bits. SysV adapters handle integer registers, SSE registers and stack arguments. The interpreter handles declarations the JIT declines. The simulation theorem covers a functional fragment with scalar operations, branches, joins and returns. Host calls, heap semantics and native linking remain outside it.

In [IP88](https://github.com/emberian/sinter/commit/e70df9b), the new provider **increased** median process time by **25.1% on Module, 23.4% on Rewrite and 7.0% on Tally** relative to the previous provider. Calls for field reads and small natural-number operations remain in hot loops. Warm execution also regressed. The measured `.olean` outputs matched stock. AArch64 checks used emulation.

The [IP97 measurements](tests/meta_jit/README.md#ip97-measurements) showed that SSA reduced allocator spill slots by 93.2% at the same native coverage, but all eight median process times increased. Much of the extra time on Ring and Slope went into compiling groups the JIT ultimately refused. [Resolving host imports first](tests/meta_jit/README.md#resolving-host-imports-before-native-compilation) reduced median process time by **29–62% on four Mathlib files** relative to that SSA provider. On the four smaller tests, changes ranged from −1.8% to +2.2%. All measured module files matched stock Lean byte for byte.

For the reverse direction, `compile-olean --lean-abi-so` exports a supported function to the host Lean runtime. The [adapter](host/sinter_lean_abi.c) reuses an arena per thread and can borrow compatible read-only buffers. Other inputs may require conversion. IP94’s [ABI tests](tests/run_lean_abi.sh) passed. The warmed Nat identity call fell from 13.6 µs to 27 ns, but all eight measured kernels still ran slower than stock. The adapter and linker sit outside the certificate for the Sinter body.

### Debugging and asynchronous I/O

- **DWARF and stack probes (IP86).** Freestanding x86-64 Linux executables include [DWARF v4 unwind and line tables](Sinter/Object/DwarfUnwind.lean) by default. GDB and `perf` recovered recursive frames. Line rows use declaration ordinals and may differ from editor line numbers. Large frames touch the stack in steps of at most 4,096 bytes, including the final partial page. Overflow detection requires an actual guard page.
- **One-shot stacklets and epoll (IP87).** Native emitter clients can [suspend and resume](Sinter/Runtime/Stacklet.lean) with single-use tickets. The [Linux reactor](Sinter/Object/AsyncPort.lean) completed 10,000 registered pipe and timer waits on one thread in a focused x86-64 test. The caller supplies non-moving storage, stack budgets and owned roots. Ordinary Lean binds and synchronous I/O are unchanged. The AArch64 switch code was decoded only.

### Perceus and Incinerator

See [ownership and reclamation](tests/observations/Runtime.md) for the
compiler decisions that govern traversal loans, array reuse, tracing
and bounded scratch allocation.


- **Traced leaves (IP89).** A nonescaping constructor whose fields are known immediates can use a private traced segment without per-object retain and release. A focused two-leaf test dropped from 35.52 to 9.01 ms per million calls. The isolated corpus and Zoo tests had no managed calls to the refill helper. Their code-size savings came from sharing release code.
- **Shared graphs and cycle GC (IP90).** At 64 owners, eligible immutable graphs can become traced. Reference writes and drains can trigger trial deletion of counted cycles. On the [`IO.Ref` regression](tests/IncineratorCycles.lean), peak RSS stayed at **2,120 KiB** from 100,000 to 500,000 discarded cycles. Stock rose from 10,692 to 32,736 KiB. Automatic trials require an idle domain-zero heap with at most one participant. Insufficient scratch space can defer collection. Concurrent collection needs the scheduler’s root set and synchronization. IP90 also exposed a separate bug in recursive `ST` callbacks. Closure lowering now restores the tag on a loop index held in a raw register. The [callback regression](tests/run_st_callbacks.sh) checks 500,000 cycles on a 256 KiB heap and exercises full-width `UInt64` captures.

## Measure complete workloads

The [wide suite](tests/wide/README.md) compares stock Lean, ordinary Sinter
and automatic observation optimization on 62 programs and 24 additional
clients of 20 pinned projects. Its runner checks
outputs and diagnostics, preserves failed cases in the ledger and can
profile the largest CPU deficits. Its impact report links selected
rewrites to machine code changes and shows how much of the observed
saving comes from the top two cases. An optional fourth run measures
the effect of supplying library theorems. The compiler pack exercises Sinter's own analyses and
lowering passes on generated IR. The community pack uses different
clients of the libraries in `community_zoo.py`.

The [external project registry](tests/wide/Census.md) has source
snapshots from 2,451 repositories. Its 757 generated function probes
test stock Lean and Sinter on six inputs each. The probes support
differential testing independently of the performance packs.

## Compiler commands

On Linux x86-64, prepare the standalone inputs, build the compiler and put the local binaries on your path.

```sh
bash host/prepare-source.sh
lake build sinterc sinter-ir-plugin libsinter_meta_jit
export PATH="$PWD/.lake/build/bin:$PATH"
```

Pass imported modules before the root, or use `--lib-list` with an immutable toolchain manifest. See the [CLI reference](Sinter/CliUsage.txt) for entry signatures, targets and cache options.

```sh
# Static Linux executable and ad-hoc signed Apple Silicon Mach-O
sinterc compile-olean App.olean --entry main --exe --verify -o app
sinterc compile-olean App.olean --entry main --target arm64 --exe -o app_macos

# Native shared libraries and WebAssembly
sinterc compile-olean "$(lean --print-libdir)/Init/Prelude.olean" Lib.olean \
  --target all --out-dir build --name mylib
sinterc compile-olean Lib.olean --entry run --wasm -o lib.wasm
sinterc optimize-wasm input.wasm -o opt.wasm

# Resident compiler, live edits and closed Boolean decisions
sinterc batch --stdin
sinterc daemon Project.olean --entry step
sinterc decide Inputs.olean --entry Goal.check --expected true

# Specialize a staged program or lift machine code
sinterc specialize-dsl crc64 --target all --out-dir build
sinterc specialize-dsl horner4 --wasm -o horner4.wasm
sinterc lift 4839c87204 --roundtrip
sinterc decompile 4885ff7407b801000000eb05b802000000c3 --arch x86_64
sinterc decompile '2f10000000000000 3700000010270000 9500000000000000' --arch sbpf
```

To ask the optimizer to discover replacements and rebuild callers from a
trusted module that is already on the Lean search path, use the
[entry-driven compiler](tests/observations/README.md#compile-an-existing-entry).
This opt-in path checks a Lean equality for the new entry before passing
it to Sinter. Ordinary `compile-olean` does not run the source search.

```sh
lake build sinterc sinter-optimize
lake env .lake/build/bin/sinter-optimize App --entry run -o app --report plan.json
```

`batch --stdin` accepts one command or JSON argument array per line. Use `--incremental` for unchanged library inputs. The live daemon accepts `PING`, `INSPECT`, `PATCH_DECL`, `ADD_RULE`, `RUN`, `CHECK` and `QUIT` for trusted projects.

### Inspect a build or profile a program

```sh
# Rank allocation, copying and spill sites
sinterc doctor MyMod.olean --top 20 --json
# Measure live heap, residual bytes, reuse and copy-on-write at runtime
sinterc profile-run MyMod.olean --entry main --json -- arg1 arg2
# Trace compile phases and explain why dependencies are reachable
sinterc cone-xray MyMod.olean --entry main --json
# Check allocation and in-place update contracts
sinterc inspect MyMod.olean --enforce-zero-alloc hotLoop --enforce-fip step --json
```

Import [`Sinter.Elab.Contracts`](Sinter/Elab/Contracts.lean) for `@[sinter_zero_alloc]`, `@[sinter_fip]` and `@[sinter_no_pap]`. [`Sinter.Elab.LiveBench`](Sinter/Elab/LiveBench.lean) provides `#sinter_xray`, `#sinter_why_alloc`, `#sinter_asm`, `#sinter_rules`, `#sinter_schedule` and `#sinter_eval_native`.

For [interactive optimization](tests/observations/Search.md#from-a-live-question-to-a-measured-executable), send a `plan` query to [the live session](tools/ObservationSession.lean). It runs the entry planner in an isolated Lean environment and returns choices, missing premises and flags for [the build tool](tools/SinterOptimize.lean). Use `--brief` for a JSON summary. For trusted standalone programs, `--tune N` runs checked variants on input `N` and selects by measured CPU time.

## Verification scope

```sh
lake build Sinter sinter-check-env
.lake/build/bin/sinter-check-env
```

To exercise the Stage 0 compiler, native ELF builder and fixture checks
on Linux x86-64 with Python 3 available for the test harness, run
`bash tests/run_self_bootstrap_gate.sh --preflight`.
This checks the compiled import graph used by the fixtures. The full
gate also builds the proof modules and requires Stage 2 byte equality.

The [environment auditor](Sinter/EnvAudit.lean) checks built modules for proof dependencies outside `propext`, `Classical.choice` and `Quot.sound`, foreign bindings and implementation overrides. IP88’s full library audit covered **107,491 declarations, including 49,725 theorems, across 489 modules with zero P0 findings**. These counts describe that build. IP66 also recorded a build above the 3.0 GB memory target and could not identify the peak child.

- **What replay checks.** Native compilation replays certificates against emitted bytes by default. `--verify` requires replay and `--fast` skips it. A cached procedure still needs ABI checks and final replay after relocation. The [assurance ledger](Sinter/Assurance/AssuranceLedger.lean) records discharged results including `MiddleEndRegionSound` and `ContainerLoaderSound`. The [whole-system theorem](Sinter/Assurance/WholeSystemSpec.lean) still depends on [stage obligations](Sinter/Assurance/StageObligations.lean) for erasure, ownership, lowering, allocation and both native ISAs. IP81 documents frontend and placement counterexamples. IP91 repaired the two frontend examples. The general erasure proof remains open.
- **Source to both machines.** [Project.dual](Sinter/Assurance/GraphReplay.lean) proves ordered delivery for compiled projections with a single live argument, including erased binders, subject to graph checks and valid call placement. The [identity installation](Sinter/Assurance/GraphIdentity.lean) supplies a binary input, formatted heap and both placements. For every successful installation and every list of naturals below 2^62, the proof tracks the exact incoming word and unchanged arena bytes through optimized SSA and the x86-64 and Arm64 execution models. The [regression](tests/SourceReplay.lean) builds the files, runs both models and rejects altered code and an incorrect graph entry. On Linux x86-64, [tests/run_source_replay.sh](tests/run_source_replay.sh) also launches the identity and literal ELF files. The execution proofs start at the compiled function entry. The shell test covers process startup and output.
- **Open linking.** [Verified components](Sinter/Cert/OpenWorldMany.lean) compose before all imports resolve. At each matched ABI the provider must justify the caller’s semantic contract. A three-component cycle passes physical linking and times out at every finite budget, so it cannot replace the returning reader. [Optimized closures](Sinter/Assurance/ClosureLink.lean) can receive other optimized closures through typed application rules. The [physical call proofs](Sinter/Assurance/OpenCalls.lean) account for heap ownership and distinct source and machine step counts.
- **Compiled exports.** [tests/run_olean_replay.sh](tests/run_olean_replay.sh) compiles Lean declarations, reads the resulting module, recognizes projections with one live binder, links a separate caller and runs the emitted Linux executables. [OleanCallback](Sinter/Assurance/OleanCallback.lean) links the actual optimized projection to a specialized identity dispatcher at the SSA level. The first callback returns a function used by the next call. This proof covers the specialized dispatcher. General higher-order dispatch through the production object linker remains open.
- **What can run.** `--allow-partial` permits operational definitions for executables. Certificate replay does not prove termination. Logical reflection uses a separate purity check. Standalone native code assumes trusted Lean inputs and a valid private heap. The OS, external libraries and host ABI remain operational dependencies.
- **What the kernel trusts.** The fork checks the worker’s executable-relative path and authenticates daemon peers. An invalid endpoint can fall back to a private worker. A refusal or malformed answer leaves reduction to Lean. Successful answers are used directly (IP54, IP63). For independent replay, use `lake +leanprover/lean4:v4.37.1 env leanchecker --fresh MyProject.Root` with the same compiled imports.

## License

Copyright (C) 2026 Ember Arlynx and contributors.

Sinter is free software. You can redistribute it and/or modify it under the terms of the **GNU Affero General Public License as published by the Free Software Foundation, version 3 of the License (`AGPL-3.0-only`)**. See [LICENSE](LICENSE) for the full license text.
