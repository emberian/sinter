# Making a fresh Sinter build cheaper

The optimizing compiler is itself a program with consumers. A checker may
need a list of decoded slots, a register allocator may need the liveness of
the same slots, and an emitter may need both. The compiler can often
produce these answers together and share them during one build.

The target is a fresh source build in one quarter of the stock Lean build
time with competitive or faster executables. Stock includes Lean emitting
C and its C toolchain compiling and linking it. Report both times even
when a deliberate trade improves only one of them. A reused application
build answers a different question.

## Source and planner handoff

The native [source launcher](../../tools/SinterBuild.lean) and
[optimizer](../../tools/SinterOptimize.lean) pass a [typed request](../../Sinter/NativeJob.lean)
to the verified compiler. The first includes source elaboration, with an
isolated subprocess for eligible module-system dependencies. The optimizer
starts from compiled modules. Both paths retain the exact input order and
write a temporary module for an accepted replacement. An explicit worker
override retains the separate process interface.

On the installed path, a fresh Lake executable may start reading the fixed
planner imports during elaboration. A second overlap prepares public Init
headers for the backend. Both require the eventual inputs to agree with
the early view. See [native handoff](README.md#native-handoff) for the
controls and diagnostics. The next expensive boundary is the remaining
serialization and decoding of the project and generated plan. A replacement
has to preserve selected declarations, private companions, overrides,
rewrite witnesses, source locations and refusal behavior.

## Native analysis and verification

Follow the process path through [Cli](../../Sinter/Cli.lean),
[ParallelProcess](../../Sinter/Cert/ParallelProcess.lean),
[DeclCache](../../Sinter/Backend/DeclCache.lean) and
[EmitX64](../../Sinter/Backend/EmitX64.lean).

1. After runtime linking and SSA optimization, `inspect jobs m` constructs
   an `Inspection m`. Each parallel job pairs the original function with
   its `ReplayData` and checks the row. The result includes a proof that
   its acceptance bit equals `checkModuleWf m`, including the entry check.
2. `ModuleReplay m` relates every array position to the corresponding
   function. `rowAt` returns a function and evidence about that function's
   analysis. An out-of-range lookup fails. Missing optional evidence
   recomputes the ordinary answer. `rowAt_eq` covers both paths.
3. Native emission can reuse the decoded slots, block slices and lazy
   analyses. The independent live-set solution still checks the allocator's
   proposed call rows. Register banks, ABI, target-specific allocation and
   port replacement remain distinct.
4. The x86-64 and ARM64 process checkers consume the same function facts
   and replay the actual placement. They check final bytes, layout and
   observations against the relevant reference checker. A plan obtained
   from a file cannot manufacture the allocator's proof of non-aliasing.
   The ordinary verified path is the performance baseline.

This is a per-build table. A changed callee ABI, entry, body or table
order creates a different module. The typed table cannot simply be used
as evidence about that new module. The cost to watch is retaining a
module's analyses until replay. In particular, recording native code and
dropping its input immediately is unsound if final relocation can still
ask for the input. Compare peak memory as well as work and latency before
extending retention to more facts.

## Other ways to remove work

| Boundary | Decision implemented | What keeps it valid |
|---|---|---|
| Import and planner startup | [Inspect loaded metadata](../../tools/ObservationImports.lean) before finalizing extensions. | Compare the exact Lake input set, check regular and IR initializer entries, and use Lean's resolver if ownership of main is ambiguous. Review this helper on Lean upgrades. |
| Public declaration lookup | [Index compact owner chains](../../Sinter/Frontend/OleanGraph.lean) and read public headers directly. | A hash narrows the search. Preserve candidate order, duplicates and the remaining exact checks. |
| ANF producer search | [Stop at an exact fixed point](../../Sinter/Perceus/Structured.lean). | Compare the entire completed round, including the optional second simplification. A nonempty proposal list can produce no edit. The equality theorem preserves the remaining recurrence. |
| Worker discovery | [Skip bodies without a request site](../../Sinter/Perceus/Optimize.lean). | Include tail calls, direct calls and indirect applications, even inside a join, case or fallback. Keep refusal controls for each form. |
| Region materialization | [Ask which edits can reach native code](../../Sinter/Core/RegionDemand.lean) before optimizing a structured region. | [`buildNative_eq`](../../Sinter/Core/RegionLower.lean) proves equality with exhaustive lowering. A call can rule out preheader movement while a nested branch edit remains possible. |
| Region optimization | [Delay successor updates](../../Sinter/Core/ScopedAeGraph.lean) and limit register bookkeeping. | A binding records support for its destination and its inputs. Writes above the current support bound still advance the clock. Forcing the successor must yield the full invalidation. |
| Register moves and calls | Use a [small-list schedule](../../Sinter/Backend/RegAlloc.lean) for register-only argument sizes and [one pass over live registers](../../Sinter/Backend/X64.lean) for both volatile banks. | Ordinary equalities relate each implementation to its reference, including missing rows, large colors and cycles. |

These choices exercise four separate arguments. Prove that work has no
applicable site, establish equality with an earlier result, delay a
specific observation, or calculate more than one answer during a single
traversal. A prediction that an edit will be unprofitable has none of
these guarantees. Record such decisions separately so they can be
challenged by measuring the excluded alternative.

## Work remaining, in dependency order

The following is the development plan. The rows describe end-to-end
experiments that can run concurrently once their inputs are available.

| Question | First implementation to try | Evidence needed to adopt it |
|---|---|---|
| Which work reaches a client? | Add per-stage counts of eligible, visited, changed, reused and rejected rows to the existing profile stream. For expensive skips, replay a sample with the gate disabled in a diagnostic build. | For exact skips, compare the original and attempted IR under the same ABI. For heuristic skips, also collect time, text, executable answers and refusal reasons. Keep diagnostic overhead out of timings. |
| Can we keep import cost proportional to the demanded program? | Record loaded headers, demanded declarations, lifted bodies and final live code against one stable source identity. Compare small clients of large libraries with large clients of the same libraries. | Full and narrowed dependency selection must agree on overrides, instances, private names, initialization, malformed data and source locations. Include both successful plans and fallback. |
| Which analysis survives an edit? | Build read and write summaries for specialization and region passes. Reschedule a changed callee's affected callers. Check the transition against full reanalysis on the same program. | The check must include termination, worker identities, binder freshness, borrowed arguments, reachable helpers and final code. Replay edits that change ABI without changing body size. |
| Which work can be retired early? | Compare a bounded window of prepared procedures with the current module-wide table. Keep enough to recheck every late placement and observation. | Measure resident memory, repeated scans and scheduling stalls on large programs. Exercise both native targets, altered layouts and mismatched witnesses. |
| Can separate functions share one implementation? | Filter on shape and compare exact SSA bodies, target facts, called ABI and legal effects before sharing symbolic preparation. | Account separately for exported identities, slow helpers, relocations and ports. Check each final placement independently. Measure the cost of finding matches even when none exist. |
| When is search worth more than emission? | Use the [priority tool](../../tools/ObservationPriority.lean) to find indistinguishable decisions with different costs. Collect a missing observation such as trip count or live aliases. | Include search and proof cost, expected executions and changes to code generation. Retain an ordinary route and report every regression. Test an experimentally suggested law against the caller's actual premises. |
| Can the compiler keep its own data inexpensive? | Profile unchanged compiler sources as guest programs, then change the host in a separate comparison. Start with SSA checking, ANF lowering, register masks and drop traffic. | Keep source, host, generated artifact and workload separate. A faster edited benchmark is insufficient evidence for a faster compiler. |

## How to test a proposed change

* Use [BenchFresh](../BenchFresh.lean) for independent source builds and
  isolated backend costs. Its [usage guide](README.md#compare-fresh-compilation-with-stock-lean)
  explains the different clocks. Also build fresh Lake executables with
  the installed toolchain. Verify which planner and worker actually ran.
* Alternate previous, candidate and stock runs. Record wall time, process
  CPU, user instructions and peak memory. A parent timer includes its
  children. Summing nested phase timers double-counts their work.
* Check a tiny case, a loop, an application with no plan, a large
  application, and Sinter compiling its own code. On compiler-only
  changes compare native text and run the binaries. For deliberate
  generated-code changes, identify the changed code and measure the
  executable independently.
* [ReplayFlow](../ReplayFlow.lean), [ProducerSearch](../ProducerSearch.lean),
  [ScopedEpoch](../ScopedEpoch.lean) and [X64CallPreparation](../X64CallPreparation.lean)
  run under [the contract suite](../run_observation_contracts.sh).
  Run `bash tests/run_observation_imports.sh /path/to/installation` against
  the installed planner. Include the environment audit and downstream
  proof clients when changing executable definitions or compiler rules.
