# Wide compiler benchmarks

Use [run.py](run.py) for paired performance measurements. For broader
compiler compatibility, see [the 2,451-repository source collection and
757 generated native probes](Census.md).

All workloads are available for optimization, profiling and regression testing.
Add a case to a pack's
`CASES` mapping and the default run picks it up. Each case exposes a pure
`bench : Nat → Nat` with deterministic data generation, an input size and
an observable result. There is no shared benchmark recurrence around the code.

| Pack | Programs | Work exercised |
|---|---:|---|
| [Community clients](community.py) | 20 | Changing parser inputs, handle recycling, schedules, graph traversal and nested library calls. These reuse earlier libraries with different clients. |
| [Mixed workloads](mixed.py) | 16 | Streams, mutable algorithms, data structures, interpreters and persistent history. [Small-input oracles](mixed_reference.py) are independent Python implementations. |
| [Lean upstream](upstream.py) | 16 | Pinned Lean 4.37.1 examples with scalar adapters, including iterators, persistent maps, vectors and compiler examples. See [oracles](upstream_reference.py). |
| [Sinter internals](compiler.py) | 10 | Real [SSA and control-flow](compiler/SSA.lean) and [ANF, ownership and lowering](compiler/ANF.lean) operations on generated inputs. Includes constructing the IR and reading the results. |
| [External projects](projects/) | 24 | [Algorithms and numerics](projects/data.py), [puzzles and simulations](projects/puzzle.py) and [text processing](projects/text.py). The 20 projects contribute 36 unmodified files. |

## Run

Use a matching Lean 4.37.1 installation on Linux x86-64, Python 3.10 or
later, a C toolchain and GNU binutils. Run from the Sinter checkout. Use
trusted sources and modules. The harness invokes Lean and runs compiled code.

```sh
lake build sinterc Sinter.Elab.ObservationDriver Sinter.Core.ObservationParser
lake env python3 tests/wide/run.py --pack mixed --output .lake/wide-mixed
```

The compiler pack needs the Sinter module objects from the same build.
For a partial rebuild, `--objects paths.json` supplies a mapping from
dotted module names to replacement object paths. The community pack
takes the output directory of [community_zoo.py](../community_zoo.py)
with each project's `Subject.olean`, generated C and supporting units.
Use `python3 tests/community_zoo.py --list` for the inputs and revisions.

For the upstream pack, set `LEAN4_SOURCE` to a local Git checkout containing
Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36`. The loader reads
source blobs without changing the checkout. When the checkout is on another
machine, generate the JSON there and transfer it to the benchmark host.
The JSON contains upstream source and should stay outside the repository.

```sh
LEAN4_SOURCE=/path/to/lean4 python3 tests/wide/upstream.py > /tmp/wide-upstream.json
python3 tests/wide/upstream_reference.py /tmp/wide-upstream.json
lake env python3 tests/wide/run.py --upstream-json /tmp/wide-upstream.json \
  --zoo .lake/community-zoo --output .lake/wide --rounds 6
```

Omit `--pack` for every configured pack. Without `--projects` this
uses the original 62. Supply a verified source directory to add all 24
project workloads. Use `--case` and `--pack` repeatedly for focused runs.
`--jobs` controls parallel builds. Timing is serial within one invocation.
Use `--cpu N` to pin timed processes to an available CPU. The default
`--phase both` builds, checks, measures and writes reports. Separate
`--phase build`, `--phase measure` and `--phase report` are also supported.
Keep output directories separate for different compiler revisions. The
runner records failures and exits nonzero when a case fails. Inspect
`results.csv` even after a nonzero exit. The matrix benchmark includes
`dbgTraceIfShared`. The [sharing gate](../run_trace_shared.sh) also
exercises live aliases that must print a diagnostic.

### Stage the external projects

```sh
python3 tests/wide/stage_projects.py --list
python3 tests/wide/stage_projects.py --fetch .lake/project-sources
python3 tests/wide/stage_projects.py --verify .lake/project-sources
lake env python3 tests/wide/run.py --pack projects --projects .lake/project-sources \
  --allow-ffi --output .lake/wide-projects
```

The runner compiles the pinned dependency files in order. Each workload
gets a separate module directory. Ray shading uses the upstream
`Float.pow` through libm. The explicit `--allow-ffi` applies only to cases
that declare a library, currently just that one. It trusts the specified
C prototypes. Without the flag, the unresolved external remains visible
in the results. The other 23 clients require no shared library opt-in.

### Supply a library's theorems

To measure how much a library author can contribute, add a separate
`auto_laws` executable for each client of a matching library.

```sh
lake env python3 tests/wide/run.py --pack community --zoo .lake/community-zoo \
  --laws tests/observations/parseit/laws.json --output .lake/wide-library
```

The [manifest](../observations/parseit/laws.json) maps project names to
simple Lean module names in build order. Place the trusted sources next to
the manifest. The last module registers the rules. The runner builds the
modules against the staged library, records their source hashes and build
times, then imports the last module for the extra run only. The ordinary
and automatic builds keep their original inputs. The additional columns
in `results.csv` are empty for clients without a matching project.

## Interpret the reports

* `stock` runs Lean's compiler through C emission with `lean -c`, then
  builds the generated C with `leanc -O3 -DNDEBUG`. On the Linux x86-64
  Lean 4.37.1 benchmark toolchain this invokes Clang/LLVM 23.1.3 and
  LLD. Check `leanc -### -O3 -DNDEBUG Work.c -o stock` in a staged case
  if using another toolchain or a `LEAN_CC` override. The comparison
  includes Lean's own optimization passes and runtime.
* `ordinary` uses the Sinter entry driver with zero source search attempts. `auto`
  enables automatic search. Both use `--allow-partial --verify`. The
  ordinary compiler still applies its own native optimizations.
* A fresh process checks zero, one, the smoke input, one third of the
  full input plus seven, the full input and the full input plus 13.
  Known smoke answers are checked before accepting stock as the reference.
  Each timed process must also return the exact reference result.
  Both checks compare the entire stderr stream with stock using SHA-256.
* Interleaved fresh runs include startup and teardown. Adjacent rounds
  reverse the order. Report CPU and wall time separately. Build logs and
  planner reports are kept per case. Native text digests distinguish a
  changed implementation from a different executable wrapper.
* `results.json` contains all samples (CPU ms, wall ms, peak RSS KiB),
  output checks and image identities. `results.csv` is the case ledger.
  `summary.csv` totals per-case medians only on the common successful
  set. Ratios greater than one favor automatic Sinter. These benchmarks
  use different units of useful work. Inspect per-case losses before
  interpreting an aggregate.
* The stock C launcher and Sinter launcher differ. Do not combine these
  whole-process results with library-only timers without marking the
  change of scope. A matching checksum is a regression check, not a
  general semantic proof.

### Attribute gains and regressions

`impact.csv` compares stock with automatic Sinter, ordinary with automatic
Sinter, and automatic with the optional library run. It records the entry,
cut count, compiler fallback, native text change and time saved per case.
`every_round` reports a direction only when both CPU and wall move that way
in every paired round. This describes the samples, without a significance
claim. The console totals gains and losses for changed native text and shows
the share of gross savings due to the two largest improvements. All cases
remain in the ledger and the regular aggregate.

```sh
python3 tests/wide/impact.py .lake/wide --previous .lake/wide-before
```

This creates `revision-impact.csv` with separate comparisons per compiler
mode. It marks changes to the source, imports recorded by the runner,
stock machine code or reference answers. It checks stderr when both runs
recorded it. Separate invocations have no paired round order. Use the same
host and settings and rerun overlapping cases together for careful timing.

## Find where the time went

```sh
python3 tests/wide/hot.py .lake/wide --limit 8 --divide 16
```

[hot.py](hot.py) uses Valgrind Callgrind to profile the largest measured
CPU deficits. It checks the saved image hashes and stock answer at the
profiled input. It attributes each executed guest instruction once to
a native symbol and checks the sum against Callgrind's total. The CSV
reports full-input CPU deficits next to the smaller profiling count.
A symbol's instruction share need not equal its elapsed-time share.

### Representation regressions

Run the [word and constructor controls](../run_representation_checks.sh)
and [raw position controls](../run_raw_positions.sh) with `lake env bash`.
They check list and array boundaries, partial application of Int constructors,
decimal conversion beyond the tagged range, canonical NaN bit conversions,
UTF-8 positions and custom array indexing dictionaries. The
[wide callback gate](../run_wide_callback.sh) compares actual process
outputs across worker counts. The [array snapshot gate](../run_array_snapshot.sh)
checks ownership and aliasing across branch dispatch.

The ordinary `String.Pos.Raw.get!` fallback uses Lean's exposed traversal.
Invalid positions yield the kernel default. The stock C wrapper may also
print a panic diagnostic. The fallback declines the explicit
`--fast-panic` path. Valid offsets are the intended application domain.
