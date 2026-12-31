# Sinter

**Sinter** is a self-certified, zero-C-runtime native & WebAssembly compiler, interactive Lean 4 metaprogrammed compilation workbench, hybrid `Perceus + Incinerator` non-moving memory manager, and proof-carrying machine-code splice engine written and machine-checked in Lean 4 (`v4.37.1`).

---

## Build an ordinary Lean executable with Sinter

On Linux x86-64 with Lean 4.37.1, add the `[[require]]` block to your
`lakefile.toml`. Keep your existing `[[lean_exe]]` and `Main.lean`.
For example, this complete project prints 40 factorial.

```toml
name = "my-app"

[[require]]
name = "sinter"
git = "https://github.com/emberian/sinter"
rev = "main"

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

Sinter discovers `main` in the executable root. It accepts `IO Unit` or
`IO UInt32`, with an optional `List String` parameter for command-line
arguments. The executable is a static ELF with no libc or Lean runtime
dependency. No extra import, helper definition or entry flag is required.

The supported IO operations include printing, UTF-8 file reads and writes,
`IO.Ref`, `ST.Ref`, and monotonic time. The process backend supports a
subset of Lean IO. It checks SSA and image layout and does not certify
Linux syscall behavior. The linked numeric runtime promotes large `Nat`
and `Int` values to reference-counted, copy-on-write limb buffers. Rebuild
libraries and their callers together after the numeric ABI change.

### Edit a running scalar library

On Linux x86-64, [`sinterc daemon`](Sinter/Daemon/README.md) keeps an
olean forest and native slots resident. Send declaration or optimization
rule edits over stdin and optionally run a Nat export in the same request.

### Check a closed Boolean

On Linux x86-64, compile the fixture and check its exact natural-number
multiplication, including the carry beyond 64 bits.

```bash
mkdir -p build
lean -o build/Inputs.olean tests/decide/Inputs.lean
.lake/build/bin/sinterc decide build/Inputs.olean --entry Reflection.wide --expected true
```

`decide` follows logical definitions, checks their dependencies and
compares the result of a small x86-64 program with the CIC evaluator.
Unsupported terms and mismatches exit with an error. Omit `--expected`
to print either result.

The ordinary `decide` command works with stock Lean. On Linux x86-64,
the Lean 4.37.1 kernel extension can also start a resident `decide-worker`.
Set `LEAN_SINTER_WORKER` to the absolute path of `sinterc`. By default the
kernel rechecks the result. Setting `LEAN_SINTER_TRUST_WORKER=1` lets a
positive answer skip that check and adds the worker, quotation, transport
and native compiler to the trusted computing base.

For open conversions the kernel sends both operands with the original
local identifiers and universe levels. The worker uses a separate
declaration table and compares the two `OpenNbe` readbacks. Only identical
readbacks yield `R2=`. A mismatch, unsupported dependency or malformed
response leaves conversion to Lean. Set `LEAN_SINTER_TRACE=1` to see
hits, refusals and replays.

To test both paths, build `sinterc` and set `LEAN_SINTER` to the patched
executable. Run `tests/run_sinter_decide_gate.sh` for closed decisions
and `tests/run_open_conversion.sh` for open conversion and stock replay.

### Runtime exports

For Lean input, `sinterc` keeps every user procedure and follows direct calls
and tail calls into the runtime. Libraries also export `mach_alloc_obj`,
`mach_dup_val`, `mach_drop_lazy` and `mach_drain_drops` for host ownership
operations. Other runtime symbols are exported only if linked. Pass
`--full-runtime` if your host looks up additional helpers by name, for example
to construct packed bytes or call numeric primitives directly. Executables
automatically keep the helpers needed by the launcher. Procedure indices in
profile maps and observation tables refer to the linked module.

The compiler writes procedure names into ELF `.symtab` or Mach-O
`LC_SYMTAB`. Use `nm -S` on ELF to see each function’s address and byte
length. Mach-O stores addresses in local nlist records. These include
private helpers while the dynamic export list stays unchanged. Folded
procedures retain each name at the same address and share one code range.

### Compile native modules

`compile-olean` defaults to the host ISA. Use `--target all` to write
both libraries, or select `--target x86_64` or `--target arm64`. When
`--entry` is omitted for a library, one erasure worklist discovers
computable definitions in the final module. Failed candidates roll back
their partial workers. Explicit entries still report compilation errors.

IO executables share specialization, ownership inference, Perceus lowering
and the checked SSA passes with libraries. The process entry retains
ownership of the argument list. For an executable, choose exactly one
target. The Linux executable is static. The macOS arm64 executable
declares libSystem and carries an ad-hoc SHA-256 code signature. Its
process port supports packed UTF-8 arguments, printing and whole-file IO.
Handle and directory operations currently require Linux.

The demand reader indexes names before loading values. It retains
theorem signatures for erasure and reads proof bodies for reachable
compiler rewrites. A signature alone cannot authorize a rewrite.

Native `compile-olean` libraries and executables with the built-in runtime
assume trusted Lean input and a private, valid arena 0. The public entry
pins the base in R11 on x86-64 or X16 on Arm64. Internal calls preserve it.
Use `--sandbox-heap` for masked addressing. The default and `--fast` use the
same instruction selection. Only the default independently replays native
certificates. Profile maps can show several internal workers at the same
address when their code, relocations, block boundaries and live maps agree.

The standalone compiler reads global `@[sinter_rule]` and
`@[sinter_inline_phase]` entries from imported module data. Supply the
modules containing the declarations and their proof dependencies. The
compiler validates the rule head, proof, phase schedule and evaluator law
before rewriting demanded definitions. Local and namespace-scoped rules
are not activated by the standalone CLI.

### Lift an instruction window

```sh
sinterc lift 4839c87204 --roundtrip
sinterc lift 228c40a9 --arch arm64 --roundtrip
sinterc lift code.bin --arch x86_64 --offset 1 --len 5
```

Supply hex or a raw file, a little-endian ELF64 image or a thin Mach-O64
image. Offsets and lengths are decimal byte counts relative to the raw
input, `.text` or `__TEXT,__text`. For sectionless ELF the single executable
load segment supplies the bytes. Containers determine the architecture.
Raw data defaults to x86-64. Arm64 windows require four-byte alignment.

For `--roundtrip`, the window must match one complete Isle tile, including
its register bindings and branch displacement. The catalogue covers 16 x86-64 and
18 Arm64 forms. It includes heap and indexed transfers, Arm64 pairs,
flag branches and selects, and division or remainder by three. Arm64
reciprocal division requires an unsigned input below 2³². The command
prints assembly and the recovered `SRegion`. With `--roundtrip` it also
recompiles the recovered expression DAG, checks every byte and lifts
the result again. Unknown instructions and trailing bytes fail the lift.

### Decompile an integer leaf function

```sh
sinterc lift 4885ff7407b801000000eb05b802000000c3 --arch x86_64
sinterc decompile 4000f8b6200080d2c0035fd6 --arch arm64
sinterc decompile '2f10000000000000 3700000010270000 9500000000000000' --arch sbpf
```

Use `lift` to inspect the structured region and `decompile` to write
a pure Lean definition named `recovered`. For a complete function, include
the return and every branch destination. Without `--roundtrip`, lift tries
the Isle catalogue first and then the function decoder. The latter
accepts a subset of integer instructions. A native flag branch requires
an adjacent supported producer. Indirect jumps, calls and jumps into
a fused pair are rejected. Raw sBPF is v3 and uses eight-byte slots.
For sBPF ELF files, the loader relocates the image and starts at its
entry unless an explicit text offset is given.

The signature lists live physical inputs in register number order.
Memory operands use byte indices in a Sinter `ArenaView`. A read-only
sBPF input using all four aligned 64-bit fields at r1 can instead take
a `PoolState`. The field names describe that schema. Stores return the
updated view together with the result. A failed division or exhausted
loop budget returns `none`. A self loop consumes one fuel per iteration
and a dispatcher consumes one per block. For VM faults and compute
units, use `Sinter.MegaGhidra.Sbpf.execute` with the decoded program's
configuration, slot count and `fragments` table.

`Oracle.agrees_sound` checks a reified specification by comparing
normalized regions. `Oracle.differential` and `Oracle.invariant` accept Lean
functions. A successful finite run reports its sample count. See
`tests/megaghidra.lean` for an example that prints a refuting byte vector
and source PCs, and `tests/run_megaghidra_lift_gate.sh` for proofs over
the emitted Lean.

### Compile a batch in one process

The package facet shares one resident compiler across stale outputs. You can
also run `sinterc batch jobs.jsonl` or `sinterc batch --stdin` directly.
Each nonempty line is a whitespace-separated command or a JSON array of
arguments. Use JSON for paths with spaces.

```json
["compile-olean","--lib-list","init.list","Core.olean","Example.olean","--entry","bench=bench","--target","host","--out-dir","out"]
```

Each job flushes `OK <microseconds>` or `ERR <code>` to stdout. Diagnostics
go to stderr. A failed job does not stop later jobs. The process exits
nonzero if any job failed. The timer includes parsing, compilation, native
checks and output writes. It excludes waiting for input and sending the reply.

Supply toolchain inputs first, in import order. An optional `--lib-list`
file holds those absolute paths, one per line. Only installed toolchain
paths are eligible for persistent indexing. Project files, including every
local module before the final target, are opened afresh. Keep the installed
toolchain immutable for the life of a batch. Restart after upgrading it.

For more than 16 inputs the compiler automatically stores the routing index
in `.lake/sinter-catalog-<hash>.bin` or in the temporary directory if
`.lake` is absent. `--cache-catalog` enables smaller prefixes, `--catalog PATH`
selects a file and `--no-catalog` disables reuse. Populate the index once
before measuring. Disk hits require the same ordered paths, sizes and
modification times. Use a trusted location for the index. The first job
using each runtime function, target and ABI also pays for its template.

For ordinary native jobs, `<catalog>.units/` holds `SINTCMX3` procedure
summaries, symbolic dependencies, allocation witnesses and relocatable code.
For closed imports, the route includes the selected toolchain declarations,
specialization pattern, worker ordinal, compiler ABI, ISA and heap mode.
The loader also compares the specialized machine signature, call graph
and positional ownership and layout. It relocates runtime references and
branches for each new image. Certified jobs replay the complete native
image. `--fast` only reuses code generated in memory. Truncated records
and checksum failures are misses.

Within a batch, the eraser can import closed workers once their static
arguments are known. It keeps the unfoldings available to caller-side
specialization. Ownership inference, Perceus and SSA lowering can reuse
results after checking the exact input and the call interfaces. Local
optimizer and codegen results for unchanged project siblings stay in
memory. The optimization proofs erase at runtime. A new compiler process
reconstructs frontend witnesses before accepting disk stencils.

`--profile` reports erased procedure slots, borrow round steps, RC and SSA
hits in `UNITS`. The per-target `CMX` line counts library hits, disk hits,
misses, newly emitted project code and resident local hits separately.
`--fresh-runtime` bypasses native templates and resident pass reuse.
Add `--no-catalog` for a fully uncached comparison.

For repeated native library jobs with `--lib-list` and explicit entries,
`--incremental` keeps up to 48 lowered modules and their allocation plans.
It compares the argument list and every project file's bytes on every
request. A project with companion files uses the ordinary compilation path.
The compiler still splices the runtime, emits and relocates user blocks,
checks the container and writes new outputs. Certified jobs may reuse a
previously accepted witness for the same IR only if every newly emitted
code byte matches. Use the default mode to time fresh user compilation.

Run `python3 tests/bench_subms_compiler.py` after building `sinterc` on
Linux x86-64. Pass `--baseline PATH` to include a previous compiler in the
one-shot comparison. The benchmark uses the full import closure, records
phase and job times in `.lake/subms/measurements.json`, compares both
native files with `--fresh-runtime` and checks both frozen digest inputs.
Pass `--incremental` to measure unchanged-input jobs separately.
`python3 tests/bench_fresh_units.py` changes every project entry before
timing native writes with and without templates. `python3 tests/decl_cache.py`
checks disk hits across processes, image equality and torn-record recovery.

### Build libraries by default

The `:sinter` package facet also builds the project's Lean libraries.
To include Sinter libraries in plain `lake build`, set the library's
default facets in `lakefile.toml`.

```toml
[[lean_lib]]
name = "MyApp"
defaultFacets = ["leanArts", "sinter"]
```

### Use `lakefile.lean` to build both libraries and executables by default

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

Running plain **`lake build`** now emits both `.olean`s and certified zero-C Sinter libraries + `.lake/build/bin/my-app` executables automatically.

### Use the interactive workbench in a Lean file

```lean
import Sinter.Elab.LiveBench

def twice (n : Nat) : Nat := n + n

#sinter_xray twice            -- live Perceus borrows, reuse pairs & allocation blame in InfoView
#sinter_asm twice             -- certified x86-64 & ARM64 machine code in InfoView
#sinter_eval_native twice 21  -- 1.07 ms in-RAM compile -> loadDynlib -> checked native run
```

---

## Overview

Sinter compiles Lean 4 `.olean` v4 object graphs (and live `Lean.Environment` / binary `KEnv` DAGs), WebAssembly 2.0 (`wasm32` + `simd128` + `return_call`), `sBPFv3` contracts, and dynamic hidden-class `Shape` programs directly into:
- **Freestanding Linux x86-64 static ELF64 executables** (`sinterc ... --exe -o prog`, `ET_EXEC`, `0` dynamic loader/relocations),
- **Apple Silicon macOS executables** (`--target arm64 --exe`, `MH_EXECUTE`, ad-hoc signed),
- **Standalone Linux x86-64 ELF64 shared libraries** (`.so`, `0 DT_NEEDED`) and **Apple Silicon ARM64 Mach-O64 dynamic libraries** (`.dylib`, `0` external `LC_LOAD_DYLIB`),
- **Freestanding WebAssembly 2.0 + `simd128` + `return_call` binaries** (`sinterc ... --wasm -o out.wasm` and `sinterc optimize-wasm`), and
- **Arena-free Lean 4 `--load-dynlib` native plugins** (`sinterc ... --plugin`)—linking **zero `libc`**, **zero `libleanshared`**, **zero `mimalloc`**, and **zero C compiler or system linker output** into emitted target images.

Every module and executable root in `Sinter/` is audited end-to-end by `sinter-check-env` (`Sinter.EnvAudit`), scanning **100% of public, private, and compiler-generated kernel declarations** (`48,500+` declarations, `23,400+` theorems across `140+` modules) for **`0 sorry` / `0 sorryAx`**, **`0` custom axioms** (strictly standard `{propext, Classical.choice, Quot.sound}`), **`0 @[extern]`**, **`0` user `@[implemented_by]`**, **`0 bv_decide`**, and **`0 native_decide`**, with concrete binary certificates checked independently by external Lean 4 kernels (`con-ron --verified` and `nanoda_bin`).

---

## Inspect the assurance ledger

[WholeSystemSpec](Sinter/Assurance/WholeSystemSpec.lean) follows a sequence
of calls through a single installation on x86-64 and ARM64. Its end-to-end
theorem takes six explicit premises covering frontend erasure, reference
counting, SSA lowering, allocation and both instruction sets.
[AssuranceLedger](Sinter/Assurance/AssuranceLedger.lean) tracks which
contracts have proofs and lists the results and boundary cases for each
open stage.

```lean
import Sinter.Assurance.AssuranceLedger
open Sinter.Assurance.AssuranceLedger

#eval entries
#eval remaining.map fun row => (row.contract, evidence row.contract)
#eval dualSilicon
```

[ModuleEntry](Sinter/Cert/ModuleEntry.lean) starts at the procedure selected
by the emission witness. The arena table takes the first argument register.
On x86-64 the sixth user word starts at RSP + 8. On ARM64 the eighth starts
at SP. The [x86-64](Sinter/Assurance/X64Entry.lean) and
[ARM64](Sinter/Assurance/Arm64Entry.lean) proofs run emitted programs that
select a nonzero entry, sum stack and register arguments, and read masked
arena data. The ledger also covers loops and recursion. Both universal ISA
contracts remain open. For example, the pinned ARM64 execution model stops
at the exclusive load in the atomic fetch-add example.

## Specialize a staged guest interpreter

```bash
.lake/build/bin/sinterc specialize-dsl crc64 --target all --out-dir build
.lake/build/bin/sinterc specialize-dsl horner4 --wasm -o build/horner4.wasm
bash tests/run_foundry_gate.sh
```

The two built-in guests use untagged 64-bit words. Native functions take an
extra leading arena pointer, which may be null. Wasm functions have no imports
and need no linear memory.

* `crc64(bits, state)` advances a reflected CRC-64/XZ state by the indicated
  number of zero bits, without initial or final complementation.
* `horner4(lo, hi, scale)` treats each input word as two packed 32-bit lanes.
  It evaluates `scale * (5 + 8*x + 21*x² + 4*x³)` modulo 2³² on each lane and
  returns the XOR of the two packed output words.

To add a guest, write an `Interpreter P` returning a `Staged Op` term.
Use `metaLet` for static operands, `branch` for runtime tests, and
`loop` with explicit edges for recursion. The optional `Rules` argument
pairs an expression edit with its semantic proof. For an intermediate
language, pass the high interpreter and its instruction interpreter to
`towerCollapse`. See [FoundryBench.lean](Sinter/Foundry/FoundryBench.lean)
for the two examples. The projection theorem covers every initial state
and fuel. Native export additionally needs a register layout and a
`LayoutProof` for the packed function. [CrcNative.lean](Sinter/Foundry/CrcNative.lean)
also proves x86 execution through return for the CRC loop.

---

## Architecture

```
  Lean 4 (.olean v4 / Live Lean.Environment / Binary KEnv DAG)
        │  • Demand-driven .olean v4 reader (OleanCursor and the toolchain catalog)
        │  • Phase-controlled kernel-verified @[sinter_rule] & @[csimp] rewrites (VerifiedRules, LeanExpr)
        │  • Sort 0 / type erasure, 64-bit wide polymorphic boxing, Float (f64) & ST.Ref (LeanExpr, CicErasureSim)
        ▼
  ANF-Perceus Functional Middle-End (Upfront Verified Pure Passes, Zero Runtime Replay Tax)
        │  • List stream deforestation & O(N^2) -> O(N) append uplift (Uplift: upliftLists_sound)
        │  • GHC-style call-pattern constructor specialization (SpecConstr: specConstr_sound)
        │  • Multi-constructor symbolic specialization & dictionary elimination (Optimize, Specialize)
        │  • Fluet–Weeks contification & non-escaping tuple unboxing (UnboxContify: unboxContify_sound)
        │  • Associative Tail-Modulo-Monoid & O(1)-stack Nat.rec loops (TailModMonoid, NatRecLoop)
        │  • GHC-style CallArity one-shot contification, Exitification & loop FloatOut (CallArityExitify)
        │  • Fixed-point borrow inference, typed scalar RC elision, inline Perceus reset/reuse & diff-stores
        │  • Split [rc_u32 | tag_u16 | scan_u8 | raw_u8] headers, TMC loops & COW Array/ByteArray/String
        │  • Hybrid Perceus (rc ≥ 1) + 2,048-slot Ueno–Ohori Incinerator SATB GC (rc = 0, 32 KiB TZCNT+BLSR)
        ▼
  SinterSSA Flat 16-Byte/Op Lower IR (i64, IEEE-754 f32/f64, 128-bit v128 SIMD, WireQty.one linear tokens)
   ▲    │  • Region scheduling, scalar reuse and literal specialization (RegionBuild, RegionLower)
   │    │  • Backward demand and dead-code elimination (SsaDce, RegionMiddle)
   │    │  • Dominator-tree preferences and conflict-free register and spill assignment (SsaFlow, RegAlloc)
   │    │  • Masked power-of-two spatial SFI (ArenaView) + capability-gated r11/x16 Perceus heap
   │    │  • Towers Skew composition, ObservePt bounded-slack side-tables & cross-ISA MVAT continuation
   │    ▼
   ├── WebAssembly 2.0 + simd128 + return_call Frontend & Output Backend (Wasm, WasmEmit)
   ├── Proof-Carrying Splices: sBPFv3 BabyBear F_{p^5} & PCLMULQDQ/PMULL SL_2(GF(2^128)) (Sinter/Splice/*)
   └── Multi-Vat Capability Engine + SPIR-V 1.6 Scoped Atomics/Subgroups + Vulkan 1.3 DRF Memory Model
        │
        ├──► x86-64 Emitter (ZellicX86) ──► NativeIsaSim ──► Static ELF64 / .so (0 DT_NEEDED)
        ├──► ARM64 Emitter (LNSym Arm)  ──► NativeIsaSim ──► Mach-O64 .dylib (0 LC_LOAD_DYLIB)
        └──► Wasm 2.0 Binary Encoder    ──► parseWasmBinary_encode  ──► Freestanding .wasm (0 imports)
```

| Subsystem | Modules & Primary Mechanized Theorems |
|---|---|
| **Environment audit** | `Sinter/EnvAudit.lean` audits declarations, `@[csimp]`s and theorem premises. |
| **Lean 4 `.olean` Frontend & Interactive Workbench** | `Sinter/Frontend/{OleanCursor,OleanGraph,OleanLower,OleanPlugin,KernelAst,BuiltinTable,World,LeanExpr,CompileEnv,Dictionary,NatRecLoop,Specialize,CicErasureSim,ExecutableChecks}.lean`, `Sinter/Cli.lean` (`sinterc`), `Sinter/Elab/{Cone,Inspect,Rules,ScheduleCore,Schedule,LiveBench}.lean` (`#sinter_xray`, `#sinter_why_alloc`, `#sinter_asm`, `#sinter_rules`, `#sinter_schedule`, `#sinter_eval_native`) |
| **GHC-Inspired & Perceus Functional Middle-End** | `Sinter/Core/{BidirFlow,IntrinsicTable}.lean`, `Sinter/Perceus/{Anf,Uplift,SpecConstr,CallArityExitify,Optimize,UnboxContify,TailModMonoid,TmcAndLayout,ObjectHeader,TaggedWord,ArrayLayout,ArrayCow,RcSound,Scalar}.lean` (`upliftLists_sound`, `specConstr_sound`, `callArityExitify_sound`, `unboxContify_sound`, `tailModMonoid_sound`, `tmc_destination_passing_sound`, `RcSound.sound`, `Scalar.Certified.run`), `Sinter/Hints/{VerifiedRules,Repr,Laws,AeRules,Regime}.lean` (`applyVerifiedRule_sound`, `runPhasedRules_sound`) |
| **2,048-Slot `Perceus + Incinerator` Runtime & Effects** | `Sinter/Runtime/{Allocator,AllocatorProofs,IncineratorOps,AllocatorChecks,ArrayChecks,DrainChecks,DomainEffects}.lean` and `Sinter/Cert/Satb.lean` (28-procedure zero-C runtime: 32-word `1,984`-slot 32 KiB `TZCNT+BLSR` segments, Yuasa SATB write barrier `incinerator_satb_never_reclaims_live`, incremental `ObservePt` mark engine, 16-pair `v128` SIMD sweep, cross-size-class empty-extent coalescing `reformat_conserves_pool`, `rc = 0` shared DAGs, one-shot fibers & linear `Domain` channels) |
| **Chordal `Tree-Scan` Backends, Multi-Block ISA Proofs & Wasm** | `Sinter/Backend/{CodeBuf,SsaFlow,RegAlloc,X64,Arm64,WasmEmit}.lean`, `Sinter/Object/{Elf64Exe,Elf64Host,Elf64IsaProofs,MachO64Host,WasmBinary}.lean`, `Sinter/Isa/{FloatSimd,FloatSimdProofs}.lean`, `Sinter/Cert/{RegAlloc,EmitCorrect,IsaSimulation,ArmMoves,X86Moves,AtomicIsa,Cfg*,NativeIsaSim,CheckNative,DirectHeap,CompositionalLink,ApexCorrectness}.lean` (`simulates_multiblock_cfg_x64`, `simulates_multiblock_cfg_arm64`, `scheduleParallelMoves_correct`, `AutoGraph.buildGraphX64`/`Arm64`, `checkStandaloneElf64Exe_sound`, `parseWasmBinary_encodeWasmBinary`) |
| **Proof-Carrying Splices (`sBPFv3` & Dual-ISA `PMULL`)** | `Sinter/Splice/{Contract,SbpfBackend,BabyBearSplice}.lean` (`checkSpliceWeave_sound`, `ext5Mul_splice_refines_spec` & `ext5Mul_cert` for all canonical `a, b < 2013265921` in `F_{p}[X]/(X^5 - 3)`), `Sinter/Splice/{NativeContract,GF128,Field,EulerContinuant,EulerNative}.lean` (`weaveNativeSplice_sound`, `Field.nonzero_unit`, `dagAuth_eq`, `hot_splice`, 44-insn `PCLMULQDQ`/`PMULL` `SL_2(GF(2^128))` kernels) |
| **`Towers` Skew Composition, Vats & Vulkan 1.3 DRF Model** | `Sinter/Towers/{Core,CompCertSkew,SlackAndLinearity,CompilerStack,TeleportMigration}.lean` (Rideau *Towers* `Journey`/`ReturnCosts`, `HaltedSoundness`, `CompCert` mid-reply Skew completion, `SpendingSlack` on 64-bit word leases, 3-leg `x86-64 → ARM64 → x86-64` `MVAT` effect conservation), `Sinter/Gpu/{SpirvAtomics,VulkanHostApi,VulkanModel}.lean` (SPIR-V 1.6 scoped atomics/barriers/32-lane subgroups & timeline-semaphore DRF visibility), `Sinter/Vat/{MicroVat,Fork,Teleport,CompiledVatKernel}.lean` |

---

## How to Use Sinter

### 1. Build `sinterc` & Run the Whole-Environment Kernel Audit

```sh
LEAN_NUM_THREADS=2 lake build Sinter sinterc sinter-check-env
.lake/build/bin/sinter-check-env
```

### 2. Compile `.olean` Modules to Static Executables, Zero-C Libraries, Verified Bundles, Wasm, or Lean Plugins

```sh
mkdir -p build
lake env lean -o build/rbmap.olean tests/lean4_compile_bench/rbmap.lean
lake env lean -o build/entry.olean tests/lean4_compile_bench/entries/rbmap.lean

# A. Freestanding Linux x86-64 static ELF executable (0 libc, 0 dynamic loader):
.lake/build/bin/sinterc compile-olean build/rbmap.olean build/entry.olean \
  --entry bench --allow-partial --exe -o build/rbmap.bin
./build/rbmap.bin 100000

# Cross-compile the file-copy example for Apple Silicon.
lake env lean -o build/Files.olean tests/standalone/Files.lean
.lake/build/bin/sinterc compile-olean build/Files.olean --entry main \
  --target arm64 --exe -o build/copy
llvm-readobj --file-headers --symbols build/copy

# B. Standalone zero-C .so (x86-64) + .dylib (ARM64) libraries:
.lake/build/bin/sinterc compile-olean \
  "$(lake env lean --print-prefix)/lib/lean/Init/Prelude.olean" build/rbmap.olean build/entry.olean \
  --entry bench --allow-partial --trusted-heap --target all --name rbmap --out-dir build

# C. Four-argument scalar library with the default runtime
lake env lean -o build/inputs.olean tests/upfront/Inputs.lean
.lake/build/bin/sinterc compile-olean build/inputs.olean \
  --entry sinter_entry=UpfrontFixture.mix --name scalar --out-dir build

# D. Freestanding WebAssembly 2.0 + simd128 + return_call output (and Wasm -> Wasm optimization):
.lake/build/bin/sinterc compile-olean build/rbmap.olean build/entry.olean \
  --entry bench --allow-partial --wasm -o build/rbmap.wasm
.lake/build/bin/sinterc optimize-wasm build/rbmap.wasm -o build/rbmap.opt.wasm

# E. Arena-free C-ABI plugin loaded straight into unmodified upstream `lean`:
lake env lean -o build/prog.olean tests/real_lean_prog.lean
.lake/build/bin/sinterc compile-olean build/prog.olean --entry real_scalar_bench --plugin --out-dir build
lake env lean --load-dynlib=./build/libl_real__scalar__bench.so tests/real_lean_plugin.lean
```

### 3. Interactive Metaprogrammed Workbench & Phase-Controlled Verified `RULES` Inside Lean (`Sinter.Elab`)

Import `Sinter.Elab.LiveBench` in any `.lean` file (`1.07 ms` median in-RAM `Environment → KEnv` reflection) to register phase-gated kernel-checked rewrite rules (`@[sinter_rule]`, `@[sinter_inline_phase]`), inspect Perceus borrows and allocation blame, view certified disassembly, and enforce compile-time zero-allocation ratchets:

```lean
import Sinter.Elab.LiveBench

@[sinter_inline_phase 1] def step (x : Nat) : Nat := x + 1
@[sinter_rule 2] theorem step_zero : step 0 = 1 := rfl

def twice (n : Nat) : Nat := n + n

#sinter_rules twice
#sinter_xray twice
#sinter_schedule twice do
  specialize (maxRounds := 4)
  unbox_contify
  perceus_borrows
  lower_ssa (tmc := true)
  regions
  assert_zero_alloc
  assert_spills_le 0
  emit_certified
#sinter_why_alloc twice
#sinter_asm twice
#sinter_eval_native twice 21
```

### Inspecting compiled declarations and enforcing contracts

`inspect` takes the same input cone and entry names as `compile-olean`. With
no entries it discovers definitions in the last input. It prints a single
`sinter.inspect.v1` object after replaying both native certificates and
leaves the output directory untouched.

```sh
lake build sinterc Sinter.Elab.Contracts
mkdir -p build
lake env lean -o build/probe.olean tests/GlassBoxFixture.lean
.lake/build/bin/sinterc inspect "$(lake env lean --print-libdir)/Init/Prelude.olean" \
  build/probe.olean --entry Probe.cold --entry Probe.mirror --json
```

* `functions` contains one row per lowered ANF declaration. `support`
  covers linked runtime and generated helpers that have only SSA.
  `sites` records residual managed ANF bindings and call boundaries, with
  nested arms and joins. `allocations` includes conditional reuse and
  copy-on-write sites. These are static opportunities for allocation.
* `creditVec.paths` tracks the nine size classes from 16 through 4096
  bytes before RC insertion. A deficit counts spends without prior
  matching credit. A surplus counts unused credits. The summary takes
  maximum deficits and minimum surpluses. Each join body starts at zero.
  `complete: false` flags unknown costs or oversize objects.
* `loops` groups dominator back edges by header. Observation IDs connect
  native loops to their source when available. Each row includes peak
  live SSA value count, vector slots (including 128-bit loads and stores),
  and per-ISA code size, spilled values and distinct spill slots.
  Folded functions share their physical range. Loop sizes cover the
  blocks of the natural loop, including nested loops.
* On standalone `compile-olean` or `inspect`, pass `--enforce-zero-alloc`,
  `--enforce-fip` or `--enforce-no-pap` with comma-separated declaration
  names. Missing names fail the job. To persist a contract in the input
  file, import `Sinter.Elab.Contracts` and tag the definition with
  `@[sinter_zero_alloc]`, `@[sinter_fip]` or `@[sinter_no_pap]`. The short
  spellings `@[zero_alloc]`, `@[fip]` and `@[no_pap]` work too.
  Zero allocation preserves the Perceus reference heap's fresh counter
  with unrestricted arguments. Opaque calls and reuse with a possible
  shared fallback fail this check. FIP assumes unique supply of owned
  inputs and checks every slab prefix. The closure check rejects residual
  PAP construction and indirect application in the selected declaration.

### Scheduling a word map

Import `Sinter.Foundry.ExoNative`. In `Sinter.Foundry.ExoSchedule`,
`simd (scalarKernel .xor)` splits a counted source loop by two and packs
pairs with `v128Xor`. `Morphism.thenDo` composes partial schedules and
`schedule_sound` preserves the entire `evalRegion` result, including fuel.
The counted form supports 64-bit XOR, AND and OR, private operand slices
and independent views. The native adapter accepts a unary key, a word
count and a valid nonwrapping arena. It emits a scalar tail for the
remaining words. See [the source kernel and proofs](tests/GlassBoxExo.lean)
and run `tests/run_glassbox_exo_gate.sh` on Linux x86-64 for differential
tests and the native benchmark.

---

## Performance: Compile + Link Latency & Executed Binary Runtime vs. Upstream Lean 4 (`leanc -O3`)

All compile-speed and executed-runtime comparisons keep **Compile + Link Time** strictly separate from **Executed Binary Runtime**. Every Sinter output has `0 DT_NEEDED` / `0` external `LC_LOAD_DYLIB` dependencies and is checked for exact 64-bit output / stdout parity against `leanc -O3`.

### 1. Compile + Link Latency (`sinterc` vs. `lean --c` + `leanc -O3`)

- **Lazy `.olean` v4 Cone Decoding (`OleanGraph`):** Demand-driven cone indexing decodes `Init/Prelude.olean` (`2,236` constants $\to$ `17` demanded) in **`3.29 ms`** (vs. `107.44 ms` eager full-module decode, **`32.6×` faster**) and `Prelude.olean + qsort.olean` (`2,257` constants $\to$ `205` demanded) in **`7.03 ms`** while producing byte-identical libraries.
- **Upstream `leanprover/lean4/tests/compile_bench` (9 Programs, 7-Run Medians):**
  - Post-elaboration `sinterc compile-olean` (emitting **both** certified x86-64 `.so` and ARM64 `.dylib`): **`58.91 – 205.59 ms`** across all 9 programs (`nat_lit` `58.9 ms`, `binarytrees.st` `63.6 ms`, `qsort` `83.6 ms`, `const_fold` `87.8 ms`, `rbmap` `105.9 ms`).
  - Full `.lean → native` build (`lean -o` + `sinterc` dual-ISA vs. `lean --c` + `leanc -O3` single-ISA): **`236.7 – 495.0 ms` vs. `480.7 – 851.7 ms`** (**`1.72× – 2.03×` faster end-to-end**).
- **24-Workload Multi-Domain Differential Corpus (`tests/bench_corpus/`, 24 Programs):**
  - Post-elaboration `sinterc` dual-ISA compile+link beats `leanc -O3` across all 24 workloads (**`69.8 – 244.2 ms` vs. `232.8 – 404.2 ms`**, including `mandelbrot` `69.8 ms vs 271.6 ms = 3.89× faster`, `spectral_norm` `77.3 ms vs 316.3 ms = 4.09× faster`, `sieve_prime` `76.7 ms vs 245.7 ms = 3.20× faster`, and `255`-procedure `monad_reader_state_except` `173.1 ms vs 306.0 ms = 1.77× faster`).

### 2. Executed Binary Runtime (`Sinter` vs. `leanc -O3`, 7-Run Medians)

| Workload & Suite | What Executes (Bit-Exact vs. `leanc -O3`) | Sinter Runtime (`ms`) | `leanc -O3` Runtime (`ms`) | Executed Ratio (`Sinter / leanc`) |
|---|---|---:|---:|---:|
| `uplift` `left_append_10k` | 10,000-step recursive left-nested `acc ++ [i]` uplifted to $O(N)$ | **`0.092`** | `169.286` (un-uplifted) | **`1,834×` asymptotic uplift** |
| `bench_corpus` `slop_list_concat` | Recursive tree/list append flatten (`n = 1,500`, linear `3n + 2` allocs) | **`0.178`** | `2.619` | **`0.068×` (`14.7×` faster)** |
| `compile_bench` `nat_lit` | `1,000` literal fold (`0` `libleanshared` startup cost) | **`0.329`** | `1.592` | **`0.21×` (`4.84×` faster)** |
| `compile_bench` `rbmap_fbip` | `2,000` FBIP red-black tree ops (`53,668` Perceus resets) | **`0.744`** | `1.790` | **`0.42×` (`2.40×` faster)** |
| `macrobench` `liasolver` | 50×50 linear integer solver (Fourier–Motzkin) | **`2.089`** | `4.789` | **`0.44×` (`2.29×` faster)** |
| `bench_corpus` `mandelbrot` | 512×512 native IEEE-754 `Float` escape loop (`0` allocs) | **`16.519`** | `15.868` | **`1.041×`** |
| `bench_corpus` `spectral_norm` | $N = 300$, 40-step $A^T A$ `Array Float` power iteration | **`19.735`** | `16.829` | **`1.173×`** |
| `macrobench` `selfhost_sinter_pass` | 10,000 SSA + 10,000 CIC kernel declarations | **`99.877`** | `75.222` | **`1.33×`** |
| `macrobench` `rbtree_del` | `100,000` inserts + `25,000` deletions (`Tree-Scan` `-66%` frame refs) | **`33.337`** | `20.927` | **`1.59×`** |
| `bench_corpus` `lz77_hash_compress` | 500 KB sliding-window hash-chain compressor (`0` shared-array clones) | **`12.875`** | `7.462` | **`1.73×`** |
| `macrobench` `treemap` | `50,000` AVL map operations | **`66.221`** | `37.450` | **`1.77×`** |
| `compile_bench` `const_fold` | Depth-15 expression reassociation & fold (`278,527` resets) | **`6.463`** | `3.634` | **`1.78×`** |
| `compile_bench` `rbmap` (`--trusted-heap`) | `100,000` inserts (`4,229,104` Perceus resets) | **`36.689`** | `19.189` | **`1.91×`** |
| `macrobench` `hashmap` | `100,000` COW hash-table ops (`0` scalar RC checks, internal loop backedge) | **`35.467`** | `18.176` | **`1.95×`** |
| `bench_corpus` `peephole_egraph` | 25,000-round hash-consed e-graph simplifier (`0` shared-array clones) | **`24.457`** | `12.035` | **`2.03×`** |
| `bench_corpus` `sieve_prime` | Mutable `Array` prime sieve (`1` allocation) | **`13.138`** | `6.257` | **`2.10×`** |
| `bench_corpus` `cdcl_dpll_sat` | 100-instance 3-SAT unit-propagation DPLL solver | **`14.539`** | `6.906` | **`2.11×`** |
| `bench_corpus` `church_stream_pipeline` | Higher-order pull-stream `unfold/map/filter/fold` (`1,699,996` reuses) | **`27.365`** | `11.366` | **`2.41×`** |
| `bench_corpus` `bytecode_vm` | 12-opcode VM interpreter loop (`1,400,002` Perceus reuses) | **`17.723`** | `6.864` | **`2.58×`** |
| `bench_corpus` `heapsort_f64` | In-place `Array Float` heapsort | **`23.396`** | `8.523` | **`2.75×`** |
| `bench_corpus` `persistent_trie` | Radix-16 persistent patricia trie (`44,366` reuses) | **`26.843`** | `9.509` | **`2.82×`** |
| `bench_corpus` `dijkstra_heap` | 10,000-vertex CSR binary-heap shortest paths (`0` shared-array clones) | **`9.261`** | `3.242` | **`2.86×`** |
| `bench_corpus` `tarjan_scc` | 30,000-vertex Tarjan strongly connected components (`0` shared-array clones) | **`6.459`** | `1.977` | **`3.27×`** |

### 3. Hybrid `Perceus + Incinerator` 2,048-Slot Collector & WebAssembly 2.0 + `simd128`

- **2,048-Slot 32 KiB Non-Moving `Incinerator` Segments (`3.125%` metadata header):**
  - **Bounded Lazy Perceus Drops:** Dropping a `100,000`-node tree takes **`0.23 µs`** at the root and **`1.10 µs` p99** per 64-node drain tick (vs. unbounded recursive `lean_dec` free-storms).
  - **Concurrent Yuasa SATB Cyclic Reclamation & Cross-Size-Class Segment Reuse:** Reclaims `50,000 / 50,000` unreachable cyclic `rc = 0` ring nodes across `50,001` concurrent mutator pointer replacements while preserving `100%` of `50,000` live + snapshot-reachable nodes (`0.152 – 0.255 ns/node` 16-pair `v128` SIMD sweep; `37.07 MB` Peak RSS on 1M 32 B nodes vs. `34.10 MB` `mimalloc`), and recycles `1,576` freed 16 B segments into 50 MB of 128 B cells + multi-segment arrays with **`0 B` bump growth**.
- **WebAssembly 2.0 + `simd128` vs. Wasmtime `52.0.1` Cranelift `-O3` (Zen 5):**
  - **`57.90` host x86-64 instructions/op** Tier-1 compile cost (`0` `malloc`/`free`), **`0` divergences across `10,010` diff-fuzz `.wasm` modules**, and `#![no_std]` Rust SIMD execution at **`0.877×`** (`flexbox_layout`), **`1.044×`** (`lz4_parser`), and **`1.084×`** (`blake3_simd`) of Cranelift `-O3`.

---

## Trust Boundary & Verification Scope

The following results have different scopes.

- **Source semantics.** `apex_zero_tcb_lean_to_native_pipeline_sound` quantifies over lists of tagged-ABI inputs. It uses the CIC erasure relation, specialization, the Perceus checker, a lowering invariant and proved region lowering with dead-code elimination. Successful ordinary emission establishes both byte partitions. For the straight-line i64 fragment with a bounded frame it also establishes the Arm return value, return PC and restored SP.
- **Ordinary emission.** `RegAlloc.linearScanAlloc_nonAliasing` follows from function well-formedness. `X64.emitModuleX64_certified` and `Arm64.emitModuleArm64_certified` prove acceptance of successful ordinary emissions. The compiler measures addresses, emits the resolved bytes and uses the proofs. Independent certificate replay remains available for linked runtime images, direct-heap code and externally supplied witnesses.
- **Machine execution.** `ArmMoves.parallel` and `X86Moves.parallel` cover arbitrary scalar schedules with valid locations, distinct destination locations and explicit frame and fetch conditions. `IsaSimulation.Control` composes these results with jumps. `IsaSimulation.X86` proves locked memory effects and the retry branch with no intervening environment events.
- **Limits.** The Arm executor rejects exclusive loads and stores. `IsaSimulation.ArmLimit.no_return` gives an accepted two-argument fetch-add that gets stuck before modifying memory. There is no general all-module CIC-to-machine execution theorem. Path replay for calls, tail transfers and arena effects covers one input and fuel bound.

---

## License

Copyright (C) 2026 Ember and contributors.

Sinter is free software: you can redistribute it and/or modify it under the terms of the **GNU Affero General Public License as published by the Free Software Foundation, version 3 of the License (`AGPL-3.0-only`)**. See [LICENSE](LICENSE) for the full license text.
