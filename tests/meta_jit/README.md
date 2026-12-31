# Sinter metaprogram JIT

On Linux x86-64 the Lean v4.37.1 interpreter hook compiles hot λRC functions
with 0–16 parameters, including the implicit context, state and world
parameters of Lean metaprograms. The provider lifts each declaration to
Sinter SSA, runs the native optimizer and checks the x86-64 image before
linking host operations. The plugin is optional. Unsupported declarations
continue in the interpreter.

## Build and run

Use the v4.37.1 release toolchain to build Sinter. Set `LEAN_SRC` to the
matching Lean source tree with the Sinter hooks and `LIBCXX_HEADERS` to
the libc++ `include/c++/v1` directory. Choose a new toolchain directory.

```sh
stock=$(lean --print-prefix)
lake build Sinter.Jit.MetaClosuresRefTest libsinter_meta_jit sinterc
toolchain=$PWD/.lake/lean4-sinter
bash host/build-lean4-sinter.sh "$toolchain"
(cd tests/meta_jit && "$toolchain/bin/lake" build)
```

The interpreter counts calls in C++ before looking for
`../lib/lean/libsinter_meta_jit.so` relative to the executable. A missing
library leaves execution interpreted. Local IR uses a four-call threshold.
For persistent IR the initial threshold is four calls under a local or
directly imported entry and 24 under a transitive entry. Calls accumulate
across commands and threads for the same imported IR object.

A tactic can visit hundreds of imported helpers only a handful of times
each. Once the shared cache contains more than 64 declarations, the default
threshold rises for imported helpers with a non-scalar argument or no
arguments. It is the square of the IR frame size in variable slots, bounded
between 1,024 and 65,536 calls. This lets large generated functions run
longer in the interpreter before paying for native allocation and replay.
Helpers with only scalar arguments keep the initial threshold. Call counts
carry over, and compiled code stays available.
This policy lasts until the cache is retired.

Automatic discovery skips import processing and callbacks with an
`initFn`, `Linter` or `TacticAnalysis` name component. Even short commands can
make an imported helper hot. To start the provider, an imported worker must
also meet one of the following conditions.

* It has at least one argument and all arguments are scalars.
* It reaches four calls in one interpreter under a local or direct entry.
* The interpreter has counted 1,024 eligible imported calls or completed
  interpreters have accumulated 4,096 such calls in this cache generation.

Nullary loads alone do not trigger automatic discovery. Once the provider
is loaded, the extra startup checks end. The call thresholds still apply.

* Set `LEAN_SINTER_META_LIB` to an absolute path to select a different
  provider. This replaces default discovery and uses four calls for all entries.
* Set `LEAN_SINTER_DISABLE=1` to disable the metaprogram JIT, including
  explicitly registered providers. The interpreter also respects
  `-Dinterpreter.prefer_native=false`.
* Set `SINTER_META_TRACE=1` for publication events and per-interpreter hit and fallback counts,
  or `SINTER_META_TRACE=abi` to include raw entry arities. Counts measure
  interpreter transitions. Linked calls and internal recursion stay native.

## Differential checks

From the Sinter workspace, with the paths above and `strace` on PATH, run

```sh
python3 tests/meta_jit/lazy.py "$toolchain/bin/lean4-sinter"
bash tests/meta_jit/shared.sh
python3 tests/meta_jit/bench.py --stock "$stock/bin/lean" \
  --patched "$toolchain/bin/lean4-sinter" --proof-only --runs 10
```

The runner builds the tactic dependencies once with stock Lean and no native
precompilation. It checks the trace for native calls, compares output and
SHA-256 of each fresh `.olean` to stock, and checks for unexpected child
processes. Timed samples run without tracing. The proof timings alternate
stock-first and JIT-first in fresh processes, including startup, elaboration,
checking and serialization. The disabled mode provides an untimed control.

Disabling the JIT still runs the fork's interpreter. It dispatches common
Nat and Int operations, string equality, array size and indexed reads
directly to Lean's runtime.
The ABI probe compares both modes with stock on large naturals and borrowed
strings containing embedded NULs. The lazy-loading test also switches
between environments with different definitions of the same constant.
Only array positions survive those switches as lookup hints. Each lookup
checks the current declaration name.

Omit `--proof-only` for the full suite, including timings for the disabled
mode, model counter, rewriter and tally macro. Use `--runs 0` for differential
checks alone. Optional arguments include `--plugin PATH` for the library override,
`--baseline-plugin PATH` for an older provider, and `--control PATH` for a
stock relink produced by `relink.sh lean-control` in a v4.37.1 source tree.

## Workloads

* `Subset.lean` searches for a subset of 22 weights in `MetaM`. The
  nine-parameter search calls a proof-building continuation through
  `lean_apply_n` and supplies a kernel-checked chain of `CanSum` constructors.
* `Proof.lean` lifts a local equality through 16,383 additions using
  `mkCongrArg` and `mkCongr` in an eight-parameter `MetaM` recursion.
* `Addition.lean` rewrites 65,536 leaves with a reverse local equality.
  Its nine-parameter traversal constructs the rewritten term and a proof
  using a specialized congruence theorem.
* `GoalChecks.lean` elaborates a local hypothesis in `TermElabM` and
  closes eight goals in `TacticM`.
* `Module.lean` counts models of a 22-variable CNF and emits a checked
  declaration. `Rewrite.lean` renames loose bound variables in a shared
  `Expr` tree in `StateRefT Nat BaseIO` and verifies counts and sums.
* `Tally.lean` checks the expansion of the imported `tally!` macro against
  31,999,996,000,000. The macro sums the first eight million natural numbers.
* `Checks.lean` exercises signed comparisons, promotion, both Euclidean and
  truncating division, and conversion between Nat and Int. It includes
  divisors of zero and values on both sides of the immediate range.
* Untimed probes cover every arity, overflow, a 16-word rotating tail
  call, mutual recursion, closures escaping across commands, references,
  randomized CNFs and a deliberately failing diagnostic.

## Calling conventions and lifetime

The v3 provider lets the interpreter pin executable pages independently
of the compiler's IR table. Threads share imported entries through a
process cache with a thread-local lookup table. Local IR and its code stay
in the interpreter that compiled them. Freeing compacted regions retires
the shared cache and discards its IR before unmapping. Active interpreters
and escaped closures retain the code they need.

The v2 interface returns both an owning adapter and a raw entry in a single
compilation. Raw entries reserve RDI for the arena table and use five
integer registers plus stack words for IR values. Interpreter slots pass
directly with the IR's ownership conventions. Raw entries carry floating
point bits in word slots, including stack arguments, joins and raw results.
Raw calls use the integer calling convention for these bit patterns.
The boxed adapter uses six integer registers plus stack words. C imports
also use the eight SysV SSE argument registers when the IR signature
requires them. Integer and SSE overflow arguments share one stack area in
source order. A Float32 or Float result returns in XMM0. The same assignment
applies to module plugin exports. The boxed adapter unboxes scalars, then
releases borrowed arguments and heap scalar boxes after the raw call.
A v1 host or provider can still use the boxed interface. Earlier providers
retain per-interpreter code ownership.

Groups of up to 128 functions and 512 KiB of code share one immutable
executable image. Direct calls can also link to earlier images. Native
imports use IR signatures to resolve standard C externs and Lean-mangled
functions in the process. Standard C externs omit erased and void slots.
Generated Lean functions omit only void slots. Each function can use up to
4,096 variable slots. Without signature lookup the provider declines ambiguous
interior world tokens and calls with unverified floating point arguments.

Nullary references borrow initialized globals or read size-checked ELF data
slots. The provider links supported private closed initializers into the image
and memoizes their results on first use. Literal strings are copied out of IR
storage. The arena releases both kinds of roots with the last code pin. IR
increments acquire owners of borrowed globals, while a string literal
produces its own reference. Unresolved constants and unsupported initializers
fall back to interpretation.

Partial applications transfer their captures to a Lean closure with two
additional fixed slots for an owning entry and a pin on the executable
pages. Lean passes a vector for total arities above 16, hence the special
stubs for 15 and 16 user arguments. Permanent host code drops the pin
after the entry returns. The shared-runtime test counts external
finalizers, checks heap scalar ownership and verifies that escaped code
stays mapped until the last closure call returns. It also calls an external
function with seven integer and nine floating-point arguments and checks
that signed zero and a NaN payload survive a Float32 round trip.

## IP97 measurements

The SSA provider and the pre-SSA emitter at `be86510` reached the same
native coverage on all eight inputs. SSA used 633 allocator spill slots
across 2,916 emitted bodies, down from 9,273. **All eight median wall times
increased.** Each primary and split `.olean` matched stock Lean byte for byte.

| Input | Native / traced (both) | Coverage (both) | Spills old → SSA | Old (s) | SSA (s) | Change |
|---|---:|---:|---:|---:|---:|---:|
| Module | 3 / 3 | 100.00% | 115 → 3 | 0.3513 | 0.4293 | +22.2% |
| Rewrite | 6 / 7 | 85.71% | 13 → 0 | 0.4119 | 0.5128 | +24.5% |
| Subset | 2 / 4 | 50.00% | 97 → 8 | 0.3295 | 0.4228 | +28.3% |
| Tally | 1 / 1 | 100.00% | 1 → 0 | 0.2625 | 0.2985 | +13.7% |
| Ring | 653 / 1,138 | 57.38% | 2,623 → 178 | 2.0573 | 6.8885 | +234.8% |
| Colon | 400 / 819 | 48.84% | 868 → 15 | 2.7805 | 4.0759 | +46.6% |
| Slope | 476 / 861 | 55.28% | 2,359 → 243 | 3.0822 | 9.7712 | +217.0% |
| Rify | 626 / 1,170 | 53.50% | 3,197 → 186 | 1.6352 | 5.7937 | +254.3% |

Coverage counts distinct native names divided by all native and fallback
names in the interpreter trace for each file. Linked calls and recursion
stay inside native code. Spill counts include every body of a published
image, excluding saved registers, adapters and ABI argument areas. Separate
counter builds measured stack homes in the old emitter and allocation
witness spill slots in SSA with disk caching disabled.

Times are median elapsed seconds for four fresh processes per provider
on a shared Linux x86-64 host. Provider order alternated. Both libraries
used the same Sinter dependencies at `be86510` and the same Lean 4.37.1
interpreter with `-j1`, `LEAN_SINTER_WORKER=off`, explicit library selection
and separate warmed disk caches. Timed processes ran without tracing.
The Mathlib files at `58f6e1ab` were `MathlibTest.Tactic.Ring.Ring`,
`Mathlib.RingTheory.Ideal.Colon`, `Mathlib.Analysis.Convex.Slope` and
`MathlibTest.Tactic.Rify`.

### Resolving host imports before native compilation

A function can call a runtime helper that the host cannot supply. The JIT
now prepares the adapters for the entire call group first. If any binding
fails, the interpreter keeps the group and the optimizer and native emitter
never run for it. For an accepted group the linker inserts each checked
body between its entry and its adapters, then adjusts labels and relocations.

| Input | Original SSA (s) | Early resolution (s) | Wall time change |
|---|---:|---:|---:|
| Module | 0.391 | 0.392 | +0.1% |
| Rewrite | 0.598 | 0.587 | -1.8% |
| Tally | 0.301 | 0.308 | +2.2% |
| Subset | 0.416 | 0.417 | +0.3% |
| Ring | 7.195 | 2.779 | -61.4% |
| Colon | 4.214 | 3.006 | -28.7% |
| Slope | 10.023 | 3.861 | -61.5% |
| Rify | 5.325 | 2.206 | -58.6% |

These medians compare three alternating pairs per input on a shared Linux
x86-64 host, using the IP97 interpreter, inputs, provider settings and
dependency revision above. Each provider had its own disk cache warmed by
one traced process per input. The control was IP97's SSA provider. Stock
Lean supplied the reference module files.

All eight inputs retained the same native and fallback names and hit counts.
The 341 cached images had identical entry offsets, machine code and relocation
records after excluding the provider key and checksum. Every primary and
split module file matched stock Lean byte for byte.

### Short field reads and immediate values

The x86-64 bridge can fit a short field load in the five bytes of a
call to its adapter. It uses the emitter's function relocations after
confirming that resolving them produces the exact linked replay. Long
displacements and tail jumps keep their adapters. Definite heap objects
can use the same optimization to read a constructor tag. Mixed values
still need a low-bit test before reading a header.

Two consecutive checked decrements share one test in SSA. If both
objects are immediate the program skips both calls. Otherwise it releases
the original operands in order. Small Nat arithmetic and comparisons
now use the raw argument registers directly. Only the slow path sets up
a C call frame for boxed operands or overflow.

| Input | Native names | Stock (s) | `6965b71` (s) | Fast paths (s) | vs `6965b71` |
|---|---:|---:|---:|---:|---:|
| Module | 3 | 1.833 | 0.379 | 0.325 | -14.2% |
| Tally | 1 | 0.874 | 0.313 | 0.292 | -6.5% |
| Rewrite | 6 | 1.761 | 0.579 | 0.530 | -8.5% |
| Subset | 2 | 0.790 | 0.399 | 0.396 | -0.8% |
| Ring | 1 | 1.719 | 1.813 | 1.722 | -5.0% |
| Rify | 9 | 1.263 | 1.319 | 1.269 | -3.8% |
| Slope | 16 | 2.746 | 2.817 | 2.733 | -3.0% |
| Colon | 24 | 2.608 | 2.674 | 2.661 | -0.5% |

Both providers used the fork's adaptive default admission with no
provider override. Each process ran with one Lean thread and the worker
disabled on a shared Linux x86-64 host. The table gives median elapsed
seconds for four rotating rounds on Module through Subset and three on
the IP97 Mathlib inputs. One traced process warmed each provider's
separate cache before timing. The small Mathlib differences are within
the range of variation in these runs.

The four focused medians totalled 1.544 s, down 7.6% from 1.670 s.
Stock Lean took 5.259 s. The Mathlib medians totalled 8.385 s against
8.624 s for the previous provider and 8.336 s for stock. Both providers
retained the same native and fallback names and hit counts on all eight
inputs. All primary and split module files matched stock byte for byte.
