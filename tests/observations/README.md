# Observable continuations

A producer returns a value. Its caller may need only a question answered
about that value. A pass can change the representation if it can deliver
that answer with the required effects for every admitted continuation.

For a fresh Linux checkout, run `bash host/prepare-source.sh` from the
repository root before building these tools. See the
[quick start](../../README.md#compile-a-lean-source-file) for prerequisites.

[Conditional search and live inspection](Search.md) covers durable
theorems, caller-specific proof obligations, session queries and
backwards reasoning about suspended OpenNbe eliminations.

[Source observations at machine exits](Postconditions.md) explains
forward and backward transport, the common-source requirement for
multiple answers, changes of effect handler, the cross-call storage sharing
check and the native projection example.

## Compile an existing entry

Build the application first. On Linux x86-64, with the application on
the Lean search path, run these commands from the Sinter repository.

```sh
lake build sinterc sinter-optimize
lake env .lake/build/bin/sinter-optimize MyApp --entry MyApp.run -o app --report plan.json
```

The [driver](../../tools/SinterOptimize.lean) imports the planner and
trusted application modules together, derives a new entry when possible
and requests native verification through the same backend as `sinterc --verify`.
Add `--allow-partial` for programs that need Sinter's operational
path. A search miss uses the original entry. A failed native build of a
candidate retries the original with the same flags. `--require-change`
disallows either fallback. An elaboration or link error is reported as an
error. The output is replaced only on success. `--attempts 0` is a
useful control. The report records `plan.trials`, rejection reasons,
static scores, selected cuts, the root theorem and its axiom dependencies,
the actual entry compiled, and separate discovery and build timings. Use `--plan-only --report plan.json`
in place of `-o app` to inspect the same search without a native build.
The report sets `compiledEntry` to null in that case.
The same arguments work with `lake env lean --run tools/SinterOptimize.lean`.
The native launcher avoids elaborating the tool itself on each invocation.

Law packs are indexed by head. Eligible heads take turns, with explicit
skips and preferences applied before the attempt limit. If the limit
stops a known local candidate, `plan.nextTrial` gives its source and
strategy. A missing hint does not imply exhaustive search. Other limits,
early successes and proof refusals have different causes.

The optimizer checks reachable project definitions for executable overrides.
An equality about a Lean definition can leave its `implemented_by` or
foreign implementation unconstrained. When that happens, automatic
planning keeps the original entry and records the reason in `plan.refused`.
The check also applies to replacements and alternative links. Lean's
generated constructor-index readers are recognized by the structure of
both implementations. See the [override tests](../ObservationOverride.lean).

## Build from source

On Linux x86-64, run the [source launcher](../../tools/SinterBuild.lean)
on a trusted project. Supply the source root and the module containing
the entry. Source files can execute arbitrary elaborators and initializers.

```sh
lake build sinterc sinter-build
lake env .lake/build/bin/sinter-build . tests.observations.Dispatch \
  --entry Dispatch.run -o app --report plan.json
./app 180003
```

This command builds every reachable local source module afresh and
resolves external dependencies on the Lean search path. It expects the
ordinary directory layout for dotted module names. Projects requiring
Lake-specific plugins, setup files or custom build steps can use
`sinter-optimize` with their own prebuilt modules.

The launcher shares identical import prefixes within this invocation.
Every file receives a separate environment. A module-system dependency
group runs in its own process so the legacy importer can map the
private views of its libraries independently. When the two processes
can safely resolve the same package roots, the parent reads the
planner's fixed import prefix while the child compiles these modules.
Initializers still run serially in each process. Use `--jobs 1` to
disable the overlap.

The launcher may defer
interpreter code generation for the last legacy file when there are no
extra law modules. Pass `--full-ir` immediately after the module name to
disable that optimization.

Alternatively, pass `--defer-imports` in that position to request
postponement of runtime code for local dependencies that use Lean's
`module` system. **Use this only when elaboration never executes imported
runtime definitions.** The launcher checks for a legacy application over
local module-system dependencies, ordinary toolchain imports and no
extra laws. Known uses of the interpreter, including `#eval` and
initializers, can cause it to use regular compilation instead.
The check can miss commands generated by macros. If a build needs those
definitions, leave the flag off.

All local oleans are temporary. Their paths in the report expire at exit.
In `plan.json`, `source.modules` shows import, elaboration and serialization
times for each file. Its `deferredDecls` field counts local declarations
still postponed at the end of the file. `source.requestedDeferral` records
the request even when the dependencies needed full compilation.
`source.totalMs` includes any overlapped work reported in `source.prefixMs`.
`source.plannerLoadMs` measures the remaining planner load. The overall
`totalMs` includes all these phases.

### Native handoff

The built `sinter-build` and `sinter-optimize` launchers link the planner
and native backend. [NativeJob](../../Sinter/NativeJob.lean) carries the
entry, ordered file and library lists, output, job count and operational
options. The normal path avoids launching another compiler and writing an
intermediate file of library paths. It still writes the checked plan module
when a replacement needs one. [The compiler](../../Sinter/Cli.lean) follows
the normal dependency selection and verification path.

With multiple jobs the host may read the public headers of the immutable
Init prefix while other work runs. A later request can use those rows only
when the exact ordered path prefix and file stamps still agree. Supplied
file contents take precedence. A mismatch takes the regular reader.
Prepared rows belong to this invocation and contain no project decisions.

For a separate worker, set `SINTERC` or pass `--sinterc PATH`. The
`lean --run` entry points also use the external path. For a Lake
executable the paired planner recognizes its bundled compiler by resolved
path. Lake uses at most one speculative planner per process for a fresh
target with several jobs. `LAKE_SINTER_PRELOAD=off` disables that early
start. `LAKE_SINTER_PLANNER=off` skips the planner altogether.

The brief and full reports expose `nativeHost`. With `--compare-native`,
inspect `nativeBuilds[].counts.publicModules` for the number of public
headers actually reused. A missing count means that no prepared input was
reported. The public index timer measures remaining work after the
handoff. Use the whole fresh build clock for comparisons.

### Check what reached the executable

Both launchers accept `--compare-native`. This runs the checked backend on
the original entry and on the proposed replacement, when one exists.
It does not run either program unless you also request tuning.

```sh
lake env .lake/build/bin/sinter-build . tests.observations.Dispatch \
  --entry Dispatch.run --compare-native --require-change --brief \
  --report comparison.json -o app
```

The summary gives `originalBytes`, `selectedBytes` and `sameText` under
`comparison`. Equality compares every byte in the ELF `.text` sections.
Two different instruction streams can have the same length. Identical
code can also use different data. Use `--require-change` with this flag
to reject an unchanged instruction stream before publishing the image.

The full report has one `nativeBuilds` row per attempt, including any
failed build or split dispatcher. `counts` includes erasure workers,
ANF slots, reachable functions and lowered procedures when the compiler
reports them. `phasesNs` contains the timings printed by `sinterc --profile`.
These can overlap, for example `publicIndex` is part of `decodeOlean`.
Use `buildMs` for the whole subprocess. The extra baseline work counts
toward total elapsed time. Leave comparison off for throughput benchmarks.

For indexed compilation, `counts` also records how the eraser handled
requests with fixed arguments. The same counters appear on the
`SPECIALIZE` line of `sinterc --profile`.

| Counter | What happened to the requested worker |
|---|---|
| `workerBuilds` | The compiler requested a specialized signature and body. |
| `workerReuses` | An exact worker key already existed in this compilation. |
| `workerImports` | A matching saved erasure unit supplied the worker. |
| `workerDeferrals` | The compiler retained the generic call during active recursion. |

The [worker request](../../Sinter/Frontend/WorkerRequest.lean) checks the
binder spine first. Only fresh builds need the full substitution. A reuse
count measures avoided substitutions, not their cost. For example, compare
the `LeanExpr->ANF` phase, the final text and execution on the same input
before crediting a change to specialization.

### Learn which experiments deserve measurement first

Collect one JSON summary per line from `sinter-optimize --brief --tune N`
on trusted workloads. Use comparable CPU budgets and inputs. Run
`lean --run tools/ObservationPriority.lean summaries.jsonl --budget 3` on the build host.
The [priority tool](../../tools/ObservationPriority.lean) compares each
plan's original and selected images even when another image won tuning.
It skips absent and byte-identical replacements.

The tool learns a ranking by minimizing pairwise regret. Each pair represents
a choice of which experiment to try first assuming equal experiment costs.
Getting the order wrong costs the difference in CPU savings. Ties cost half
that difference. The sum measures ranking errors across the input file.
Repeated workloads contribute repeated comparisons. The budget objective
measures the gain missed when only the first K experiments can run. K
defaults to one. It can favor a different ranking from the pairwise objective.

The first group can use counts available after planning, including the
strategy tags in the brief report (up to eight). The second uses emitted
text sizes. When all records contain tuning inputs, the tool also compares
workload features. A collision means **all** available scores agree. The
best possible fit assigns one score to each such class, its mean measured
gain. Ties are broken uniformly. Even classes with different means may
overlap in their gains, so the minimum loss can exceed the loss from ties
alone. The result is an offline fit.
It never authorizes a rewrite, skips a proof or overrides measured tuning.

### Compare fresh compilation with stock Lean

See [Making a fresh Sinter build cheaper](FreshCompilation.md) for the
compiler stages, reuse conditions and measurement plan.

From a source root, supply the entry, a test input and the application's
modules in dependency order. The last module must provide a standalone
`main` whose output matches the one-argument Sinter entry.

```sh
lake build sinterc sinter-optimize sinter-build
lake env lean --run tests/BenchFresh.lean --source --explore Dispatch.run 180003 tests.observations.Dispatch
```

[BenchFresh](../BenchFresh.lean) rotates build order across three
rounds in fresh directories. Each round emits a JSON record. Compare
`directMs` (verified compilation from oleans, no catalog) with
`stock.buildMs` (all generated C units through `leanc -O3 -DNDEBUG`
and link). Compare `source.totalMs` with `stock.totalMs` for the complete
build from Lean source. The `--source` flag adds this measurement to the
separate-process workflow measured by `auto.totalMs`. Both include search, native
verification and linking. The direct backend clock excludes source
processing and planning. All outputs must agree at 0, 1, 17 and the
specified input. Output checks are outside the clocks. This harness
assumes a Linux host with `timeout`, trusted sources, and all application
dependencies supplied as source. Pass `--allow-partial` for the operational
path. Use `SINTER_BUILD` and `SINTER_OPTIMIZE` to override the launchers.
Setting `SINTERC` requests a separate backend process for both. Look at
`nativeHost` and `source.nativeHost` to confirm which route the harness timed.

For runtime differences that may depend on executable placement, compare
the original files with three independent, byte-checked copies of each.
[BenchCopies](../BenchCopies.lean) measures six fresh processes per file,
alternates launch order, and checks both output streams. It needs GNU
`cp`, `cc` and an executable temporary directory.

```sh
lake env lean --run tests/BenchCopies.lean 180003 ./stock ./app
```

### Optimize in the elaborator

The command is also available inside a Lean module.

```lean
import Sinter.Elab.ObservationAuto

def cost (n : Nat) := ((List.range n).map Nat.succ).reverse.length
def invoice (n : Nat) := cost n + 11
optimize_observations invoice as fast
example : invoice = fast := fast_link
```

The [planner](../../Sinter/Elab/ObservationAuto.lean) follows up to 512
project definitions with at most 96 attempts and 16 selected changes.
After a local replacement it follows the *remaining* callees for up to
48 more definitions within those bounds. This can expose [literal
character lookups](../../Sinter/Elab/ObservationLookup.lean), [folds over
concatenations](../../Sinter/Elab/ObservationConcat.lean) or [adjacent
run compression](../../Sinter/Elab/ObservationRuns.lean). The `_compose`
trial checks the new body against the original and records the constituent
proofs. A failure leaves the first replacement available. Use `--skip
_compose` for a control. Tuning can also reopen the original dependencies
and try removing a winning change to make room for another.
[Preparation and dispatch](Search.md#prepare-once-for-a-family-of-questions)
shows how to share work across an enclosing loop and compare implementations
at multiple input sizes. The planner can follow retained calls through a
replacement, rebuilding the proof on that path as well. This matters when
two callers reach the same helper but only one caller was rewritten.

Several local strategies target the point where work becomes necessary.

| Tag | Opportunity | Boundary |
|---|---|---|
| [`_context`](../../Sinter/Elab/ObservationContext.lean) | Specialize a question inside a tail loop using the fixed data supplied by the caller. | Bounded residue and Boolean decisions, with checked base and step equations. Leaves the changing state and iteration count dynamic. |
| [`_concatLoop`](../../Sinter/Elab/ObservationConcat.lean) | Prepare string-fold transitions outside a countdown, then apply them to the changing state. | Checked tail recursion and a bounded set of tables. An unsupported loop leaves the ordinary fold route available. |
| [`_index`](../../Sinter/Elab/ObservationIndex.lean) | Convert a captured list to an array once for changing indices. | All uses must admit replacement. Out-of-range reads retain the original fallback. |
| [`_unique`](../../Sinter/Elab/ObservationUnique.lean) | Use the proof of ascending order to remove adjacent duplicates in one pass. | Requires the standard Nat sort and equality operations. |
| [`_sort`](../../Sinter/Elab/ObservationSort.lean) | Try a bounded stable insertion pass before merge sort. | Ascending Nat keys or their projections. Exhausting the budget resumes the original sort on its original input. |
| [`_parse`](../../Sinter/Elab/ObservationParse.lean) | Replace a character traversal observed at its terminal continuation by a cursor walk. | Checks the actual parser's empty, exhaustion, hit and mismatch equations, plus reset for ordered alternatives. |
| [`_stringMap`](../../Sinter/Elab/ObservationLowercase.lean) | Map characters into a fresh string using a fold and `String.push`. | Ordinary `String.map`, `toLower` or `toUpper`, including callbacks that change UTF-8 width. |
| [`_replace`](../../Sinter/Elab/ObservationReplace.lean) | Specialize singleton string patterns and fuse compatible substitutions. | Checks the actual searcher and replacement rules, including Unicode. |
| [`_ownership`](../../Sinter/Elab/ObservationOwnership.lean) | Pull a caller's choice through a conditional buffer update. | Both failure paths retain their original answers. The native ownership pass still decides whether storage can be reused. |
| [`_streamRuns`](../../Sinter/Elab/ObservationPrepared.lean) | Fold adjacent runs of a mapped range even when the initial seed is the number of runs. | Requires a checked producer and modular affine update. |
| [`_bank`](../../Sinter/Elab/ObservationBank.lean) | Share a bounded family of prefix answers across calls. | Requires a proved class index and upper bound. Small batches can use the direct scan. |

[Caller retries](Search.md#let-a-caller-supply-the-missing-premise)
can revisit an earlier definition when a callee yields conditional
proofs. A caller can discharge a different premise from the one ranked
first, even through a forwarding wrapper. The alternatives share the
attempt budget. The ranking is a heuristic. A lower score does not guarantee a faster
executable. [Relinking](../../Sinter/Elab/ObservationRelink.lean)
abstracts changed callees, applies congruence, and rebuilds affected
callers including structural recursion helpers. The root must be safe and
monomorphic. Opaque or polymorphic intermediate bodies can stop the walk.
On a miss the Lean command creates no declarations. Generated recursive
callers target Sinter's olean reader and may lack code for stock `#eval`.

This path selects an explicit entry with an ordinary checked theorem.
It does not register a csimp override. If the root depends on
`Classical.choice`, its concrete link can inherit that axiom. The link
concerns Lean values. Claims about execution additionally require the
usual purity, termination and native ABI assumptions. Use the ordinary
compiler for programs whose observable behavior depends on tracing,
foreign effects or evaluation of discarded partial computations.

### Adding knowledge once

Import an equation module with `--laws MyApp.Laws`, or import it in
the compilation module. In the equation module use
`register_observation_laws [expose, step]`. The head of the first
equation indexes the entire group. An applicable group can answer a
finite case or simplify a call on arbitrary inputs. For example the
[parser rules](parseit/AutoLaws.lean) and [slice rule](parseit/AutoDynamic.lean)
do not import the benchmark loop. Their proofs are written by hand.
The optimizer chooses applications and checks the resulting program.
A program generator can use the trial report to propose such lemmas
in a new Lean module. No language model or external service runs during
compilation.

[Bounded guards](../../Sinter/Elab/ObservationGuard.lean) handle
families such as `fun i => (i+x)%7` using a proved modular rewrite.
Search is limited to five axes and 128 joint rows. Each emitted affine
run or decision is checked at every covered row, including exceptional
inputs. This is separate from the 32-case selector strategy.
[List observations](../../Sinter/Elab/ObservationSpine.lean) propagate
length, emptiness and head requests into pure producer pipelines,
including short-circuit searches and variable-size flat maps. Tests
exercise closed wrappers and unsupported callbacks.

[Finite iterator laws](../../Sinter/Core/ObservationIterator.lean) let
the [planner](../../Sinter/Elab/ObservationIterator.lean) turn standard
folds and lengths into numeric loops or array folds. Use
`specialize_iterator src as dst` to try only that strategy. For a
custom iterator, `using [myStream]` can expose its stream. The
[tests](../ObservationIterator.lean) include a nonstandard loop that
returns its seed and must be refused. For a materialized `Array.range`,
the planner transports a function equality through the original body.
Simplifying unrelated bindings can extend the lifetime of an array
across a write and turn a linear loop into a quadratic one.

[Constructor reduction](../../Sinter/Elab/ObservationConstructors.lean)
evaluates a bounded scalar observation of a visible constructor while
leaving inputs symbolic. For example, an interpreter applied to a known
syntax tree can reduce to arithmetic on its dynamic operands. The kernel
checks definitional equality. The pass leaves ordinary record projections
to ownership analysis and declines opaque residuals and open callbacks.

### From single observations to repeated transitions

A checked scalar implementation may expose structure in its caller.
[Period inference](../../Sinter/Elab/ObservationPeriod.lean) proves that
the caller can use a residue of the state, including cases involving
a quotient, an offset or a constant multiplier. The argument is about
all natural inputs. An uncovered use prevents this step.

For a countdown whose next state is a nonnegative increment followed
by reduction modulo a fixed cap, the [block planner](../../Sinter/Elab/ObservationBlock.lean)
can tabulate the cumulative advance over multiple iterations. The
[transition law](../../Sinter/Core/ObservationBlock.lean) accounts for
the change in the counter and the state at every step. The implementation
checks the final unreduced value against the cap. Below the cap,
monotonicity rules out any intervening wrap. Otherwise it runs the original
steps for that block. A wrap can change which question is asked next.
Reducing an unchecked block total only once would be incorrect.

The default block size is 64. Use `--block-width 0` to turn off this
strategy, or a width from 2 through 64 to compare plans. A power of two
allows the compiler to reuse the previous proof when doubling the
block size. The table has at most 128 entries. An estimated advance
of a quarter of the cap or more at any entry declines the plan.

For finite questions that resist reduction, [first-use memoization](../../Sinter/Elab/ObservationReduce.lean)
can retain the answers requested during this invocation. It recognizes
strict occurrences and never precomputes an unrequested case.
[The trace theorem](../../Sinter/Core/ObservationReduce.lean) bounds the
number of misses even if each answer affects the next question.
`plan.loop` distinguishes the two techniques.

Other strategies include [known-shape data](../../Sinter/Elab/ObservationShape.lean),
[byte folds and read-back](../../Sinter/Elab/ObservationBytes.lean),
[digit reconstruction](../../Sinter/Elab/ObservationDigits.lean) and
[bit-length thresholds](../../Sinter/Elab/ObservationBounded.lean).
These strategies require checked equations for the particular body.
The relinker transports named proof arguments along a changed callee's
equality. Unsupported dependent uses can force a group of proposals to
be declined together. These are recorded in `plan.refused`. An invalid
proof still stops compilation.

### Allocation and representation

[Ownership and reclamation](Runtime.md) links specific symptoms to
passes and regression tests. [Mapped ranges](../../Sinter/Elab/ObservationMappedRange.lean)
fuse single-use intermediate lists without splitting their tuple consumer.
[Constructor regions](../../Sinter/Elab/ObservationRegion.lean) specialize
bounded builders and reduce their observations to scalar operations.
The guard planner computes the joint period before simplifying a
callback, so dependent modular questions can share a smaller table.

### Derive a vector kernel for a private word slice

```lean
import Sinter.Elab.CountedArray

def mask (xs : Array UInt64) (k : UInt64) := xs.map (fun x => x ^^^ k)
derive_counted_map mask as maskKernel
```

This opt-in command recognizes a map over 64-bit words using XOR, AND,
OR, addition or subtraction of a fixed operand. The kernel checks
conversion of the entire function. The [adapter](../../Sinter/Core/CountedArray.lean)
uses a two-word schedule with a scalar tail. Its `agrees` theorem relates
the source result to the represented words and preserves bytes outside
the slice. The caller supplies exclusive access and the initialized
length. `invoke?` checks that the range fits. The original managed
array function remains unchanged.

The [worked example](../CountedArray.lean) replays native certificates
for x86-64 and AArch64. [The native test](../run_counted_array.sh)
checks x86-64 execution, including spare capacity and odd lengths.

### Native passes

Ordinary native lowering also specializes some functions without source
search. The [projection pass](../../Sinter/Perceus/ObservationProject.lean)
can remove recursive persistent updates from answer-only clients while
keeping full-result calls. [Fold workers](../../Sinter/Perceus/ObservationFoldWorker.lean)
push a raw scalar fold into an adjacent recursive constructor where
the calling convention and use checks permit it. The virtual pass then
exposes additional field uses before result layouts are chosen.
The [frontend](../../Sinter/Frontend/LeanExpr.lean) can retain loans
through read-only field choices and specialize callbacks using a
single owned process entry's data-only arguments. These passes have
different proof coverage. Local interpreter laws and a valid native
image do not prove the entire optimizer correct.

The [state pass](../../Sinter/Perceus/ObservationState.lean) exposes
a helper and specializes recursive calls on nested known constructors.
The external entry keeps its original parameters. Its theorem relates
successful pure ANF evaluations at arbitrary inputs. The
[Sigma fixture](IteratorSigma.lean) illustrates a different obligation.
Its original partial consumer needs a step law for a source-level
closed form. Native specialization can still remove state allocation
while running the actual loop.

The [byte-fold](../run_byte_fold.sh), [wrapped swap](../run_wrapped_swap.sh)
and [sharing](../run_trace_shared.sh) gates exercise the direct full-range
byte loop, unique parent and buffer checks, and observable sharing labels.
Run each with `lake env bash` on Linux x86-64 after building `sinterc`.

## Inspect and challenge the optimizer

Use the commands in a Lean file with Sinter on the import path.

```lean
import Sinter.Elab.ObservationPlanner
import Sinter.Elab.Schedule

inductive Parcel where
  | mk (value extra : Nat)
def pack (x : Nat) := Parcel.mk x 1
def charge (k : Nat) : Parcel → Nat
  | .mk value _ => Nat.add k value
def price (x : Nat) := charge x (pack x)

#sinter_requests price
#sinter_audit price
```

* `#sinter_requests` prints individual erased calls with site numbers, named
  producers and observers, occurrence demand, aggregate demand and fallback
  reason. Two requests may be two operands of the **same** consuming call.
  The final lines group alternatives by that call.
* `#sinter_audit` compares erasure and one specialization step. At each
  stage it tries the passes independently, reports the unfiltered direct
  call population, refusal counts and changed ANF bodies, and compares
  exposing the producer, the consumer, and both. Duplicate target sets
  share one trial. A changed expression can have exactly the same cost.
  No schedule is installed. Static costs count syntactic sites in every
  arm, including unreachable code. Compare against executed code before
  drawing performance conclusions.
* In `#sinter_schedule`, use `observe`, `capture` and `virtualize` as
  opt-in ANF steps before ownership elaboration. [The scheduler test](../ObservationPlanner.lean)
  includes an end-to-end example. These steps do not change the default
  schedule. General lowering still requires the existing RC and native checks.

### What the checks mean

[Graph](../../Sinter/Perceus/ObservationGraph.lean) gives lexical identities
to calls, bindings and joins. The [backward solver](../../Sinter/Perceus/ObservationFlow.lean)
checks closure over the extracted constraints. [Forward facts](../../Sinter/Perceus/ObservationForward.lean)
can disagree at a merge. Unknown demand defaults to whole. Supply all
external entries when using these APIs for an open program. Rebuild after
every change to the table.

[Recipes](../../Sinter/Perceus/ObservationRecipe.lean) describe argument
and result layouts, shared executions and residual uses. The
[planner](../../Sinter/Perceus/ObservationPlanner.lean) groups potential
cuts at an observer. An adjacent capture still needs a valid implementation.
[Search](../../Sinter/Perceus/ObservationSearch.lean) separates admission,
ranking and the budget for exploring dominated alternatives. Opportunity
credit is a prediction. A lower score establishes no runtime bound.

* [Observe](../../Sinter/Perceus/ObservationCheck.lean) checks a canonical
  tagged binary producer and an ordered tail fold. When the children
  receive identical inputs it can reuse one recursive result. It rechecks
  the actual chosen body and current table before replacing the client.
* [Capture](../../Sinter/Perceus/ObservationOptimize.lean) tries alternative
  inlining plans at calls with available environments. It uses the existing
  verified inliner and simplifier. Large callers and recursive targets are
  bounded. The current selection compares whole tables, so a local benefit
  can be hidden by a loss elsewhere.
* [Virtualize](../../Sinter/Perceus/ObservationVirtual.lean) follows products
  and partial applications through aliases and joins. The second simplifier
  pass can expose work behind a jump. The theorem includes slot closure.
* [Ownership](../../Sinter/Perceus/ObservationOwnership.lean) tests a local
  array reborrow across a disjoint write. [Linking](../../Sinter/Perceus/ObservationLink.lean)
  validates relocation of a reachable component including its dependencies.
  Both are independent checks, outside the default pipeline.

See [the audit](../../Sinter/Perceus/ObservationAudit.lean) for exact
expression comparison and [its controls](../ObservationAudit.lean) for
unresolved calls and equal-cost unequal bodies. Site ordinals from distinct
graphs cannot be used to attribute a disappearing request to a rewrite.
Verify the resulting worker, its machine code, its dynamic reach and its
effect on the whole program separately.

## Synthesize a representation from an observation

```lean
import Sinter.Elab.ObservationFinite

def valid (n : Nat) : Bool :=
  [10,11,12,13,14,15,16,17,18,19,2000000].contains n && ![12,14].contains n

def priceIfValid (n : Nat) := if valid n then 8 else 3

synthesize_observations_for priceIfValid
#print valid_finite
#print axioms valid_finite_correct
```

The opt-in command walks the entry’s definition dependencies before
erasure. It considers up to 512 project definitions, skips existing csimp
replacements, and separates installed rules from proposals blocked by
the source axiom policy and attempts that produced no replacement.
Use `set_option trace.Sinter.observation true` to see individual
strategy refusals. A blocked proposal hasn't passed publication checks.
For a source rejected because of `Classical.choice`, inspect one chain
with `#sinter_axiom_path myFunction to Classical.choice`. The diagnostic
uses Lean's transitive axiom summaries and searches visible declarations
for up to 65,536 dependency edges. An imported summary can report a
dependency whose path is hidden. A path describes dependencies of the
declaration, including its type and proofs. It does not imply that
execution reaches those declarations.

Use `synthesize_observation valid as fastValid` instead to request one
particular replacement with diagnostics on unsupported inputs. For a
separate compilation unit, import the original program into a module
containing the command and include that module and
`Sinter/Core/ObservationFinite.olean` in the compiler inputs. The module
containing the command supplies the proof and the generated function.

The initial fragment is a monomorphic `Nat → Bool` question, optionally
preceded by a nullary enumeration of up to 16 constructors. Each branch
combines closed Nat list membership, Boolean constants, conjunction,
disjunction and negation. Each must contain a membership observation.
Custom equality is accepted only when the resulting function is
definitionally equal to the reflected question with ordinary Nat equality.

1. Derive a default answer and a finite superset of inputs where it
   might change. Evaluate the **combined** question on that support.
   Drop duplicates, holes and cancellations before choosing any encoding.
2. [Search](../../Sinter/Elab/ObservationFinite.lean) the sorted exceptions
   by dynamic programming. A single equality costs one unit and a guarded
   64-bit mask costs four. These are heuristic weights. Huge gaps between
   keys need no padding. The current budget is 256 source entries and 16
   output blocks per branch.
3. [Validate](../../Sinter/Core/ObservationFinite.lean) agreement on the
   union of the source and target supports. An extra set bit between
   source entries must fail. A single theorem covers the infinite
   complement. Lean checks the resulting equality on the original
   definition and emitted expression before csimp registration.

The search has no global profitability guarantee or profile feedback.
It cannot yet handle open sets, general recursion or an arbitrary Bool
program. [Controls](../ObservationFinite.lean) exercise true and false
defaults, sparse and dense mixtures, cancellation, unexpected equality
instances, invalid layouts, and repeated discovery. The native gate
compares rule selection, executable contents and outputs with csimp
disabled and enabled.

## Derive a loop state from its clients

```lean
import Sinter.Elab.ObservationFinite

def record (p : Nat × List Nat) (i : Nat) :=
  (p.1 + p.2.length + i, i :: p.2)

def charge (seed : Nat) (xs : List Nat) :=
  (xs.foldl record (seed, [])).1

synthesize_observations_for charge
#print charge_recurrence
#print axioms charge_recurrence_correct
```

The client asks for the total. Pulling that question through one turn
introduces the length of the old history. Pulling length through the
same turn asks only for the previous length. Discovery can stop, and
the generated worker keeps a pair of numbers starting at `(seed, 0)`.
It updates the pair to `(total + length + i, length + 1)`. No bound
on the length of the input is needed for the proof.

The recurrence planner records which questions each transition needs.
A terminal view recoverable from retained fields can be deferred until
exit when no other transition requires it. This keeps operations such
as reversing a retained list out of the loop. A permutation of all
the original fields is declined as a redundant representation.

Use `synthesize_recurrence charge as fast` to request this strategy
directly. Use `set_option trace.Sinter.observation true` to see misses
during entry discovery. Both commands are opt-in. Native consumers must
include the Core modules referenced by the witness. See the
[paired native gate](../run_observations.sh) for the full input list.

### How a discovery becomes reusable

The [shared discovery code](../../Sinter/Elab/ObservationSynthesis.lean)
takes a list of strategies, each with a candidate filter and a generator
of a replacement expression and an equality proof. The first successful
proposal is checked and installed. This source-level choice does not
yet use profile feedback or the ANF cost frontier.

* Add a reusable local equation with `@[sinter_observation]` when a new
  view can cross an operation. [The volume example](../ObservationRecurrence.lean)
  gives rules only for empty and nonempty lists. The compiler discovers
  a closed expression for the repeated operation itself.
* [Loop synthesis](../../Sinter/Elab/ObservationRecurrence.lean) collects
  questions about fields, unary views, or whole folds over segments.
  It adds new questions until all next values can be expressed from
  the summary and current input. It tries at most 12 visible sites per
  definition, one successful region, up to 16 coordinates. A summary
  that requires the original state or a future input can be declined.
  Discovery is syntactic and makes no minimality guarantee.
* [The induction laws](../../Sinter/Core/ObservationRecurrence.lean)
  check the initial state, one turn and the final reader. The same
  obligation covers left and right list folds, counted iteration and
  [array folds with arbitrary slice bounds](../../Sinter/Core/ObservationArray.lean).
  [Conditional laws](../../Sinter/Core/ObservationBranch.lean) move
  the question inside the selected arm and group fields with one guard.
* If the state is already appropriate, the compiler can still transport
  an input through map, filter or indexing. A small
  [arithmetic generator](../../Sinter/Elab/ObservationAffine.lean)
  factors weighted offsets of a symbolic base and proves the new
  expression incrementally. The fallback shares repeated strict Nat
  operations. Both are bounded.
* [Preview and resume](../../Sinter/Core/ObservationResume.lean) are
  separate semantic tools. [The checked example](../ObservationResume.lean)
  distinguishes all three coordinates of a generated summary by
  future requests. For reachable states a smaller checkpoint suffices,
  with reconstruction only at resume. The compiler does not currently
  discover these reachability invariants.

The theorem concerns pure Lean values. A proof alone cannot prevent
added work or stack use. Preserve enclosing lets and branch boundaries,
share the final projected loop, and inspect the actual generated code.
The native gate compares public calls with csimp enabled and disabled,
including a large untaken branch. A newly introduced right fold can use
linear stack. The input-only route declines that case. Counted residuals
use tail recursion and projected right folds use a reversed left fold,
which can cost temporary storage.

## Finite decisions with dynamic payloads

The selector strategy specializes decisions such as `x % 4` while
retaining arbitrary natural input values in the leaves. The
[selector fixture](../ObservationSelector.lean) covers repeated keys,
noncommuting updates, independent selectors and large payloads. Selectors on the same syntactic dividend that share factors can use
one common period. For example, `x % 8` and `x % 12` have 24 reachable
pairs. The other 72 pairs need no proof. Independent inputs remain
separate, as do coprime periods. For a supported two-axis layout,
`trial_selector_layouts f as plan` compares the flat and nested
implementations without installing either. Both use the same reachable
cases. A smaller proof need not mean a shallower decision tree.

The current search allows up to eight distinct selectors and 32 joint
cases after coalescing. It recognizes standard Nat remainder with a
literal modulus from 2 to 32 inside a Nat client containing a conditional,
list constructor or list fold. The dividend can be an argument or a
quotient of an argument by a positive constant, such as `(x / 10) % 10`.
Moving an arbitrary function call ahead of a branch could introduce
expensive work on an untaken path. It accepts branches reducible
to literals or inputs plus limited offsets. Each case must pass kernel
conversion and the assembled theorem must pass the ordinary csimp check.
See [proof scheme](../../Sinter/Core/ObservationSelector.lean) and
[generator](../../Sinter/Elab/ObservationSelector.lean).

Use `synthesize_selector f as fast` for a named proposal or
`synthesize_observations_for entry` for ordinary discovery. When
investigating the search space, keep distinct implementations even if
they solve the same proof goal.

```lean
import Sinter.Elab.ObservationFinite

def priced (x : Nat) :=
  (([3,2,7,1] : List Nat).zipIdx (x % 4)).foldl (fun a p => a + p.2 * p.1) 0

trial_observations priced as plan
#print plan_selector
#print plan_recurrence
example : plan_recurrence = plan_selector :=
  plan_recurrence_correct.symm.trans plan_selector_correct
```

[Trials](../ObservationChoices.lean) build one proposal per successful
strategy, including proofs and named functions, without installing a
replacement. Compare them with the original on the actual workload.
An explicit client can call its preferred implementation. The older
`synthesize_observations_for` command still stops at the first checked strategy. The strategy
order is abduction, recurrence, finite predicates, then selectors.

## Parser observations and the staged ParseIt bridge

The [parser laws](../../Sinter/Core/ObservationParser.lean) factor a
common prefix through ordered choice and fuse predicates on the next
token. A client observing merged errors can distinguish one failure
from two. `Full.factor_iff` gives the condition on reachable failures.
`Full.factor_exact` retains the correct merged error even when that
condition fails. [Counterexamples and automatic synthesis](../ObservationParser.lean)
also show when a later read still needs the cursor.

For the upstream ParseIt example, pass the directory containing
`Driver.olean`, `Subject.olean`, the ParseIt modules and `imports.txt`
from the lean4-parseit case of `tests/community_zoo.py`.

```sh
lake env bash tests/run_observation_parseit.sh "$zoo/lean4-parseit"
```

* [ParseLaws](parseit/ParseLaws.lean) exposes the character iterator's
  actual step. [Fusion](parseit/Fusion.lean) proves equality of the full
  shared-prefix parser for this iterator and its trivial error type.
* [Dispatch](parseit/Dispatch.lean) imports the rule pack
  and requests only the original entry. The generated link covers
  every input count. [AutoClient](parseit/AutoClient.lean) requests
  dynamic and pooled entries before importing any hand-optimized
  comparison programs.
* [Dynamic](parseit/Dynamic.lean) compares four strategies on dynamic
  UTF-8 inputs. [Batch](parseit/Batch.lean) reuses a pool of inputs.
* [Sequence](parseit/Sequence.lean) proves the prefix test for a token
  list and the recovery behavior of ordered choice. Its
  [rules](parseit/SequenceRules.lean) expose the result to downstream
  folds. The [wide runner](../wide/README.md#supply-a-librarys-theorems)
  measures the additional benefit of those hand-written lemmas.
* [Ascii](parseit/Ascii.lean) proves that two byte reads suffice for an
  arbitrary UTF-8 input when all three expected tokens fit in one byte.
  It includes a counterexample for a multibyte token.

The runner uses ordinary partial-definition mode for the upstream
parser and dynamic variants, and strict mode for the generated dispatch
and the ASCII byte client. It checks outputs and the status of the
strict images. No csimp rule is installed. The bridge relies on the
private next-token equation of the staged revision and may need updating
when ParseIt changes.

## Which contract to use

[Observation.lean](../../Sinter/Core/Observation.lean) defines the common
interface over [OmniTree](../../Sinter/Core/OmniTower.lean).

* `Answers p ask q` justifies replacing “run p and ask about its result”
  with “run q”. It equates interaction trees for every downstream client,
  including silent steps and branches after arbitrary replies. A local
  equality suffices for pure code. Use `Answers.bind` across a call and
  `Answers.decode` to obtain a weaker answer from an existing one.
* `Supplies h p ask q` allows the refinements admitted by a particular
  handler. It preserves the visible trace and permits lower cost. A cheaper
  implementation may satisfy this contract even when exact equality fails.
  `Answers.lower` connects the stronger contract to a change of effect
  signature and state via `Omni.Implements`.
* `Plan source ask` packages the input projection, implementation and
  proof. By `Plan.frame`, agreeing on the retained inputs suffices for
  all continuations. `Plan.through` preserves the projection across a call.
  `Plan.select` makes the strategy decision before running either producer.
  It proves the selected answer is correct for any selector. Profitability
  and the cost of the selector are separate questions.

## When does the client choose?

An implementation that knows a question in advance can specialize to that
question. If the caller chooses later, it must save enough to handle *all*
then-legal questions. `Deferred` separates what the caller sees early from
what the implementation retains. The early value determines the type of
legal questions. The caller can issue commands to choose among them.
`Deferred.serve` preserves that interaction, even when the eventual result
does not depend on the reply.

[The flag test](../Observation.lean) proves that a one-bit answer to either
of two queries does not imply a one-bit representation that serves both.
If the early answer already tells whether the flags differ, retaining the
first flag is enough. This is a statement about the information needed to
answer a query. It makes no secrecy guarantee. A physical implementation
also owes storage lifetime, aliasing and permission to read its evidence.

## Worked integrations

| Boundary | What the test checks |
|---|---|
| [Lean source](Client.lean) and [plans](../Observation.lean) | An opt-in source splice produces a unary count function. The plan uses its checked equality, ignores seed and shift, and preserves a later visible command. |
| [Recursive folds](../ObservationFold.lean) | A reply selects the remaining traversal. Pairing folds or retaining the original tree preserves one execution of each command. Swapping or sharing visible requests can change the trace. |
| [Stream ANF](../StreamObservation.lean) | The recognizer installs the fused loop. Its result controls the first system call and the reply controls the next. A failed pure execution cannot start the client. The grade covers the client's effects. |
| [Ordered bins](Bins.lean) | Independently derived summaries share a traversal. Adjacent chunks may regroup while retaining order. A later background request can depend on the draw count. Physical offsets cannot be recovered from bin contents. |
| [Compositor](../../Sinter/Ui/PixelObservation.lean) | For a valid frame the pixel answer is independent of legal reservation order. Direct scanning may redo work across pixels. |

## When paths meet again

A useful way to review an optimization is to draw its information flow
before choosing the representation. At a split, ask which facts each
path can see. At a join, ask which answers have to come from the **same
execution**. At a back edge, ask what must still be true next time.

```mermaid
flowchart LR
  X[Input] --> P[Producer]
  P --> L[Left view]
  P --> R[Right view]
  L --> J[Joint answer]
  R --> J
  J --> K[Continuation]
  J --> S[Projected successor]
  S -->|next input| P
```

### One reply, two answers

[Fan-out](../../Sinter/Core/ObservationFanout.lean) pairs two exact
`Answers` by running them in lockstep. Only one copy of each command
is sent and its reply drives both continuations. The proof that their
interaction trees have the same shape is erased. A paired input is
formed by applying both projections to the same source input.

This rule does **not** extend to arbitrary pairs of `Supplies`. Resolving
one nondeterministic choice to 0 is legal. So is resolving it to 1.
Returning both answers as observations of a single draw is impossible.
`supplies_pair_iff` states the exact additional obligation, including
safety, final state and bill. `Supplies.fanout` gives one construction by
resolving choices in a common implementation before deriving both views.
[Tests](../ObservationFanout.lean) include a command with a dependent
reply type and two overlapping views of a stateful component.

### What survives the boundary?

| Shape | Condition to check | Executable example |
|---|---|---|
| [Feedback](../../Sinter/Core/ObservationFeedback.lean) | Each step must deliver both the observation and a compatible successor summary. | [Rotating flags](../ObservationFeedback.lean) require both bits for repeated first-bit queries. Parity alone stays sufficient forever for a parity query. |
| [Receiver context](../../Sinter/Core/ObservationSideInfo.lean) | The sender may use only the revealed part of the context. A message must answer every question still permitted to the receiver. | [Pentagon](../ObservationSideInfo.lean) has two optimal encodings whose permitted merges cannot be combined. |
| [Dispatch](../../Sinter/Core/ObservationDispatch.lean) | To reproduce the exact route after erasure, preserve the tag and the payload of the selected arm. | [Conditional inputs](../ObservationDispatch.lean) suffice even when neither payload can be recovered globally. |
| [Mutation](../../Sinter/Core/ObservationWorld.lean) | Prove a byte survives the allowed writes, or preserve a snapshot before the callback. | [Overwriting a byte](../ObservationWorld.lean) can restore the same invariant while losing its old value. |
| [Delayed crossing](../../Sinter/Core/ObservationCrossing.lean) | Account for the allowed advance and the history needed to report an earlier value. Resumption has its own authority and budget. | [Saturating counter](../ObservationCrossing.lean) needs three possible records for a delay of two attempts. |

These tests distinguish two regimes. For deterministic feedback with
all future inputs legal, equality of all finite reply sequences gives
the coarsest stable partition. The full reply function need not be an
economical implementation. With receiver-only information, contextual
agreement may fail transitivity. For finite inputs with decidable
agreement and liveness, `SideInfo.coarsest_iff` characterizes exactly
when a coarsest executable encoding exists. A smallest alphabet alone
does not settle the question. The finite diagnostic procedures require
coverage to certify success. A single valid collision suffices to refute
a proposed representation.

### Two ways to apply the laws

* [A retained tree and an independent fold](../ObservationFold.lean).
  Thread a suffix through the tree to build a reassociated result. The
  second consumer can still observe the original bracketing. Only the
  append operation must associate. A subtraction test distinguishes 4
  from 6. The pure worker may evaluate right first. The effectful version
  returns a function on suffixes while preserving command order.
* [Repeated tile queries](../../Sinter/Gpu/TilePlan.lean). Given N hits,
  M in the selected tile and K consumers, direct scanning costs K·N
  visits. Selecting once costs N visits, M pushes and K·M replay visits.
  The planner selects sharing only when it strictly wins and M hits
  fit. Certified counts are inputs. Computing them is extra work.
  [Tests](TilePlan.lean) include an actual compositor frame and a reduced
  storage budget. If the device supplies capacity later, one optional
  threshold exactly characterizes all future decisions. The threshold
  saves the selector's decision procedure, not the task payload. These
  are logical counts, not hardware timings or a GPU allocation model.

Run on a configured Lean build host from the repository root.

```sh
lake build Sinter.Core.Observation{Crossing,Dispatch,Fanout,Feedback,Fold,SideInfo,World} \
  Sinter.Assurance.ShellObservation \
  Sinter.Perceus.StreamObservation Sinter.Gpu.TilePlan Sinter.Elab.Observation \
  Sinter.Perceus.Observation{Link,Ownership} Sinter.Elab.{ObservationFinite,ObservationPlanner,Schedule} \
  Sinter.Core.{ObservationDifference,ObservationResume,ObservationParser} \
  Sinter.Elab.ObservationAuto Sinter.Core.NatRange Sinter.Perceus.Observation{FoldWorker,Project} Sinter.Perceus.RcSound Sinter.Frontend.LeanExpr \
  Sinter.Jit.Open{Query,Boolean,Decision,Network,Evidence,Deadline,Invalidation}
lake env bash tests/run_observation_contracts.sh
lake build sinterc sinter-optimize
lake env bash tests/run_observation_auto.sh
lake env bash tests/run_observation_spines.sh
lake env bash tests/run_observation_blocks.sh
lake env bash tests/run_nat_range.sh
lake env bash tests/run_nat_extrema.sh
```

The separate native source-splice check is `tests/run_observations.sh`
after building `sinterc`.

## Open integration work

1. Broaden validation beyond canonical tail folds. Measure which case
   scrutinees, aliases and jump arguments admit a worker that supplies the
   next observation directly. Track the cost of preserving other uses.
2. Extend the declared-store model to inferred call footprints and ownership.
   If a write invalidates a witness, find another realization or fall back.
3. Carry the ordered chunk law to generated shader instructions, capacity
   bounds and Vulkan publication barriers. Measure the direct path against
   materialization with multiple consumers before selecting a default.
4. Generate history collectors for the permitted advances between observation points.
   A decoder for a past answer alone cannot authorize resuming a past state.
