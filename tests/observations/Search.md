# Asking what would make an implementation legal

Start with a candidate equation, and let search work backwards from its
premises. A caller can meet them, propagate them as a new conditional
equation, or keep its original code. Two useful boundaries are the
source theorem library and the suspended conversion evaluator.

## Try a source query

```lean
import Sinter.Elab.ObservationAbduction

namespace Demo
def fee (limit n : Nat) := if n < limit then n else 0

@[sinter_offer] theorem below (limit n : Nat) (h : n < limit) :
    fee limit n = n := ite_eq_left h

@[sinter_supply] theorem bound (n k : Nat) : n % (k+1) < k+1 :=
  Nat.mod_lt _ (Nat.succ_pos _)

def quoteFee (limit n : Nat) := 3 + fee limit n
#sinter_search quoteFee
abduce_observation quoteFee as cheap
#print cheap_sufficient

def bill (k n : Nat) := quoteFee (k+1) (n % (k+1))
#sinter_search bill
synthesize_abductively bill as direct
#print direct_correct
end Demo
```

The first query needs `n < limit`. The generated theorem is universally
quantified over both arguments and conditional on that proposition.
The next client can discharge it with `bound`. Use the opt-in
`synthesize_observations_for` command from `Sinter.Elab.ObservationFinite`
for entry-driven discovery, including the conditional strategy.

[The library](../../Sinter/Elab/ObservationLibrary.lean) indexes checked
theorems in Lean's environment. Offers match the left side of an equality
by head and application arity. Supplies match the conclusion by head.
Imports restore the index, local registrations disappear with their scope
and scoped ones require their namespace. Normal theorem dependencies,
including the generated witness and any source declarations it cites,
must be available when compiling an olean. Only propext and Quot.sound
are allowed axioms for these registrations. There is no global store of
local assumptions or assignments to metavariables.

See [the checkpoint offer](Difference.lean), [derived theorem](Derived.lean)
and [separate consumer](Consumer.lean). Two applications of the reachability
rule turn `Fits (push (push s i) j)` into `Fits s`. Another module can
reuse this exact theorem given a known seed. The original entry still
works on all states. In this example the
[open-continuation theorem](../../Sinter/Core/ObservationDifference.lean)
also proves necessity. With zero remaining steps the guard is unnecessary.
The general search procedure makes no claim of finding weakest conditions.

## What the result means

| Status | Meaning |
|---|---|
| solved | Search constructed a proof for this caller. Publication separately checks the generated definition and theorem. |
| conditional | One route works under the reported conjunction. Its satisfiability and cost remain separate questions. |
| refuted | Every matched route had a provably false closed premise. This says nothing about other implementations of the function. |
| exhausted | The structural, proof-depth or reduction budget was insufficient. Any partial diagnostics are advisory. |
| no_match | No route in the supported fragment succeeded. Other implementations may exist. |

`#sinter_search bill with_budget 32` bounds the search. A normal query
starts with 128 units, and the limit is 4096. Syntax nodes, indexed
offers, goals, attempted proof edges and replay of inferred hypotheses
consume the same per-query budget. Provider depth is capped at 32.
Reduction guards use Lean heartbeats, independently of the unit count.
These bounds are not hard real-time guarantees. In particular pretty
printing, parsing imports, publication and kernel checking are separate
costs. The entry walker can start a separate query for each candidate.

[Discharge](../../Sinter/Elab/ObservationDischarge.lean) maintains a
per-solve table of fully instantiated propositions in one local context.
A provider waits on all its prerequisites. When the last one acquires
evidence, it can wake the parent. Recursive consumers can subscribe to
an unfinished goal. A cycle without a base fact supplies no proof.
A separate pass over the waiting graph finds potential missing facts.
Only the winning proof is reconstructed, with explicit lets for shared
subproofs. Temporary theorem assignments never enter the table.
See [cycle, diamond and late fact tests](../ObservationTabling.lean).
The current implementation has no enumeration of general higher-order
answer substitutions. Unknowns and exhaustion are inconclusive.

[Abduction](../../Sinter/Elab/ObservationAbduction.lean) can lift a matched
application into its consumer by congruence. It checks the top-level
ordinary if arms independently with their local hypotheses, and can
rewrite one arm via `ite_congr`. A failed scoped search retries without
the local assumptions if budget remains. Terms containing loose bound
variables are excluded from direct matching. The first solved route
wins. Conditional alternatives prefer fewer missing premises. Neither
rule measures profitability. The explicit conditional export command
registers a theorem in the library, never an unconditional csimp rule.

## Let a caller supply the missing premise

The [entry planner](../../Sinter/Elab/ObservationAuto.lean) can use a
conditional equation without a separate derivation command. Suppose a
library offers a cheaper implementation of `resume s n` under `Fits s`.
A helper first pushes twice and then resumes. A second function calls
the helper on a fresh seed. Only the second function knows the starting
state.

1. Import the [offer and supply rules](Difference.lean). They describe
   `resume`, `push` and `seed`. There is no rule for the helper.
2. When a premise remains open, search constructs an implication over the
   helper's arguments. It checks scope and type and keeps that proof in
   memory for this planning request.
3. The planner retries direct callers already seen during discovery.
   The seed rule can close the remaining condition. A caller that still
   lacks evidence can propagate its own condition to the next caller.
4. The ordinary publication and relinking checks must accept a closed
   result. A sibling taking an arbitrary state can keep the original
   implementation. The temporary implications never enter the global
   rule or csimp tables.

In a JSON plan, `needs` lists remaining premises and `suppliedBy` identifies
the callee that triggered a `_wake` trial. The expressions in the report
are for inspection. Proof terms stay within the elaborator. Use
`--wakeups 0` to compare the same imports with caller retries disabled.
By default up to 32 caller retries share the overall 96-attempt budget.
A compiler invocation can set a lower total with `--attempts`. The
planner retains one conditional result per source, protects earlier
cuts and skips callers hidden by a selected replacement. This policy
can miss a better combination. Conditional propagation conservatively
requires a source without axioms beyond propext and Quot.sound.

See the [Lean regressions](../ObservationPropagation.lean) and
[paired executable gate](../run_observation_auto.sh). A module imported
through `--laws` can register offers and supplies or simplification
equations. Only the former participate in this search. The independent
read-only inspection command still answers one local query.

## A read-only loop for tools

Start a single-snapshot worker from the project root after compiling
`Sinter.Elab.ObservationSession` and a trusted module containing the
declarations to inspect.

```sh
lake build sinter-observe
lake env .lake/build/bin/sinter-observe MyProject.Queries
```

The ready line includes protocol version 1. Write one JSON object per
line on stdin. The original inspect request still works. Use fully
qualified names. The id and budget are optional.

```json
{"id":1,"name":"Demo.bill","budget":128}
{"op":"capabilities"}
{"op":"rules","name":"Demo.fee","offset":0,"limit":16}
{"op":"rule","name":"Demo.below"}
{"op":"batch","items":[{"name":"Demo.bill"},{"name":"Demo.bill","budget":1}]}
```

A success has an id, `ok=true`, a cache disposition and a result.
An inspection reports status, attempts, visits and spent budget.
A route adds the site, offer, premises, local guards, residual, missing
facts and supply trace. Expression text is for display only.

* `capabilities` lists the supported operations, limits and library totals.
* `intervene` compares a baseline with one to six variants. Each starts
  from the same imported environment. The sum of the attempt budgets
  across all plans is limited to 192. The reply uses indices into a shared
  contribution table to show what each intervention lost or gained.
  Include both single omissions and their combination to isolate changes
  unique to the pair. Incomplete comparisons omit that attribution.
* `rules` pages the rules indexed by one head, offers then supplies,
  each sorted by theorem name. Use the returned `next` offset until null.
  Each page contains up to 64 entries.
* `rule` returns the full declared type and registrations for one theorem.
* `batch` accepts 1–32 inspect requests with independent budgets and ids.
  The result contains ordered `items` and a parallel `changedFields` array.
  Each list names result fields that differ from the **first** item.
  Null means the comparison includes an error. On the next batch, adjust
  one item to rerun just that search while its peers remain cached.

One process retains up to 128 completed inspections in FIFO order.
Matching uses the entire JSON object except id, including explicit
defaults. `cache=hit` replays the original result and work counters.
`cache=miss` reports fresh search and insertion. `cache=bypass` covers
queries with `"cache":false`, exhaustion, results over 32 KiB and
non-inspection operations. Errors are never cached. The cache contains
no metavariable assignments or live proof state.

The worker accepts no source input and cannot install rules. Startup
runs ordinary Lean module initializers. Only load trusted modules.
The launcher uses Unix pipes and limits lines to 8192 bytes. Close
stdin to exit and restart after changing imports.

## From a live question to a measured executable

The session and the build tool share [one entry planner](../../Sinter/Elab/ObservationAuto.lean).
For example, build the [dispatch fixture](Dispatch.lean) and open a session on it.

```sh
lake build Sinter.Elab.ObservationDriver Sinter.Elab.ObservationSession Sinter.Core.ObservationDifference sinterc
lake env lean -o tests/observations/Dispatch.olean tests/observations/Dispatch.lean
LEAN_PATH=. lake env lean --run tools/ObservationSession.lean tests.observations.Dispatch
```

Send one line at a time. The first request lets the planner choose.
The second asks what other implementations of the price computation
survive if the enclosing loop stays intact. The third tries a particular
implementation first.

```json
{"op":"plan","name":"Dispatch.run"}
{"op":"plan","name":"Dispatch.run","explore":true,"skip":["block"],"detail":true}
{"op":"plan","name":"Dispatch.run","prefer":"_recurrence","skip":["block"]}
{"op":"plan","name":"Dispatch.run","attempts":12,"blockWidth":8,"wakeups":0}
{"op":"intervene","name":"Dispatch.run","attempts":32,"explore":true,"variants":[{"skip":["block"]},{"skip":["_guard"]},{"skip":["block","_guard"]}]}
```

The session spends up to 12 attempts by default, with a maximum of 96.
Use `wakeups` (0–4,096) and `blockWidth` (0 or 2–64) to control caller
retries and block search. Intervention variants inherit these controls
and `explore` unless overridden. Keep these values fixed across the
controls when comparing joint effects.

The session discards temporary declarations after each request.
`winners` includes components of the cuts surviving the entry link.
The short reply shows up to six. `exposedBy` distinguishes a helper
exposed by two separate cuts. `alternatives` reports locally checked
terms. Their scores estimate source expression cost. The counts include
rows omitted from the short reply. `missing` gives the first unresolved
premise for each displayed conditional offer. `detail` expands the
sample and includes the entry theorem and its axioms. A truncated result
can already contain a working implementation. The flag also covers
residual definitions left unvisited and loop trials skipped for budget.

Pass `replayFlags` as argv items to `lean --run tools/SinterOptimize.lean` after the
module name. Keep the same imports, including extra law modules via
`--laws`. Each build checks the proofs anew. The flags express a search
policy, so changing the environment can change the winning plan.
Use `--brief` to get a single JSON summary on success.

```sh
LEAN_PATH=. lake env lean --run tools/SinterOptimize.lean tests.observations.Dispatch \
  --entry Dispatch.run --attempts 12 --skip block --prefer _recurrence \
  --brief --report forced.json -o forced
LEAN_PATH=. lake env lean --run tools/SinterOptimize.lean tests.observations.Dispatch \
  --entry Dispatch.run --tune 180000 --brief --report tuned.json -o tuned
```

* The ordinary entry search keeps its early exits. `--explore` compares
  further proposals within the same budget, including flat and nested
  selector layouts. `--prefer TAG` prioritizes an applicable local strategy.
  If it fails, search continues. `--skip TAG` excludes that exact strategy,
  even when preferred. Later `block` or `memo` stages can subsume a local
  choice. Skip those stages to isolate a change.
* **Only tune trusted, deterministic, standalone Nat programs.** Tuning runs
  the executables locally on Linux x86-64. It requires `cc`, executable temporary storage and
  accepts up to 16 natural inputs via repeated `--tune N`. It enables
  exploration. With a checked source replacement, the tool builds the
  original, the automatic plan and up to four further linked variants
  (`--alternatives 0` through `8`). A variant can change several cuts,
  revert one to expose a hidden callee, or compare with a plan from
  before a loop rewrite. The report lists all edits per variant.
  Every generated entry gets its own Lean equality theorem. Native
  compilation checks each image with `--verify`. Rejected links and
  compiler refusals are recorded. The full report separates the planner's
  `plan.selected` from the emitted `compiledEntry`.
* Six alternating rounds measure total child CPU per input list, including
  process startup. A timeout (15 seconds per invocation), failed execution
  or stdout/stderr disagreement stops installation. Identical instruction
  streams are still tested, but only the first of each participates in
  selection. `sameTextAs` compares exact bytes of the ELF `.text` section.
  It says nothing about equality of data sections. Lowest median wins,
  including the original unless `--require-change` requires distinct code.
  These are workload-specific samples. Small differences can be noise.
  The [native test](../run_observation_steer.sh) separately checks stock Lean.

The [Lean driver](../../Sinter/Elab/ObservationDriver.lean) receives the
planner's typed manifest directly and writes the generated Lean module.
The [meter](../../Sinter/Elab/ObservationMeter.lean) uses a small
[host helper](../../host/sinter_meter.c) for per-child `wait4` measurements.
[Selection](../../Sinter/Elab/ObservationTuning.lean) compares the middle
two samples as integers. `choose_spec` proves the result minimizes this
quantity among eligible rows. This theorem assumes the supplied rows.
It says nothing about measurement accuracy or future inputs.

## Prepare once for a family of questions

[Queries.lean](Queries.lean) is a standalone example. A generator produces
repeated values, a consumer collapses adjacent runs and a final fold uses
the output length as its initial state. The next query can depend on the
previous answer.

* The [stream rule](../../Sinter/Elab/ObservationPrepared.lean) carries
  a run count and an affine map on the unknown starting value. At the end
  it applies the map to the count. When the index only occurs through a
  common quotient, the scan visits one element per bucket and still
  checks for equal neighbors across bucket boundaries.
* The [family rule](../../Sinter/Elab/ObservationBank.lean) tries to prove
  that the query selects a generator class and a stopping point. One pass
  per class computes the answer for every prefix, including the empty
  prefix. The bounds are 64 classes, length 1,024 and 8,192 cells in
  total. The planner compares the transitions and writes needed to
  prepare the table with the lengths of the requested prefixes. It
  first checks lower and upper bounds. For queries independent of the
  state, the remaining test sums lengths until preparation is covered
  or the batch ends. For state-dependent queries, the direct scan
  accounts for work as it runs and may switch once for the remaining
  calls. A hidden or unrecognized query can prevent discovery. This
  model counts structural work and can mispredict elapsed time.
  Use `--skip _bank` to investigate the direct plan.
* The [proofs](../../Sinter/Core/ObservationPrepared.lean) justify all
  legal stopping points independently of the choice of query. The
  implementation currently discovers these patterns in a limited
  arithmetic fragment under range folds and repetition.

To try a measured alternative to the static schedule, build the tools
as above and supply input sizes that exercise different amounts of work.

```sh
lake env lean -o tests/observations/Queries.olean tests/observations/Queries.lean
LEAN_PATH=. lake env lean --run tools/SinterOptimize.lean tests.observations.Queries \
  --entry Queries.queryLoop --tune 16 --tune 260 --tune 4096 --tune-split \
  --brief --report profile.json -o measured
```

Ordinary `--tune` minimizes median total CPU. With `--tune-split`, each
distinct instruction stream is compared with the fastest measured
Sinter implementation at **each** input. The objective minimizes the
worst such ratio. `worstBasisPoints` is 10,000 for parity, using integer
division with a half-microsecond floor. The original participates unless
`--require-change` excludes it from selection.

If using different implementations on either side of one threshold could
improve that objective, the [tuner](../../Sinter/Elab/ObservationSplit.lean)
estimates a crossover between adjacent measured sizes. It interpolates
when the two costs reverse and otherwise uses the midpoint. Both branches
must have links to the same Nat → Nat entry for all inputs. The planner
checks the combined theorem, compiles the switch and times the whole panel
again. The report keeps the initial screen, the proposed switch and the
actual measurements. A refused switch leaves the first panel intact.
No performance bound follows for other inputs. This mode can take
substantially longer than a single build. [Native gate](../run_observation_split.sh).

### Nested observations in ordinary compilation

`#sinter_requests` displays paths with one-based field numbers and
`.tag` for a constructor test. The internal [path solver](../../Sinter/Perceus/ObservationPaths.lean)
uses zero-based indices. A whole subtree covers all its descendants,
including their tags. Only irredundant questions count toward the limit
of sixteen per vertex. The solver checks propagation across the original
graph, including back edges, after widening above six fields deep or
exceeding this limit. The [continuation theorem](../../Sinter/Perceus/ObservationPathAnswers.lean)
requires a worker that already satisfies the chosen subtree contract.

The [native pass](../../Sinter/Perceus/ObservationNarrow.lean) tries small
builders and their immediate readers together. It selects individual
calls, even when another call to the same producer in the same function
needs the entire result. It checks residual edge counts and limits growth.
Each proposal uses a graph local to a caller and its direct readers.
Unknown readers conservatively require the whole argument. The pass
replays the selected call ordinals against the original module.
`ObservationNarrow.inspect` reports the work spent and refusals.
`planWith` can select a specific set of callers to investigate omissions
from the default ranking. The default search reserves part of a crowded
queue for distinct producers that expose a constructor without nested
calls, partial applications or dynamic dispatch. The downstream order
planner may still prefer another candidate. Check its selected order
before attributing any executable change to a successful local trial.

[Record reconstruction](../../Sinter/Perceus/ObservationEta.lean)
uses the fields of a boxed match to recognize rebuilding the same
constructor. It leaves the match in place, so malformed inputs still
reach the same fallback. The proof equates pure evaluation at the
same fuel. [Regression tests](../ObservationEta.lean) also check the effect
on ownership inference.
[Dictionary projection](../../Sinter/Perceus/ObservationDictionary.lean)
uses local evidence on large programs. Closed nullary builders can
expand on a straight path without creating a join. If simplifying a
batch would leave extra allocations, a bounded retry can retain a
successful subset of that caller's reads.

`#sinter_orders f` shows the search on a reflected snapshot. The
[order planner](../../Sinter/Perceus/ObservationOrder.lean) tries state
specialization, narrowing and dictionary projection in different orders
with nine attempts. It distinguishes lost or enabled transformations
from untried ones. Ranking uses the reachable static footprint after
constructed-result lowering. It weights incoming uses and work downstream
of cycles. This heuristic can mispredict speed. The retained result is
the exact artifact that was scored. The proof covers pure ANF equivalence
before this continuation and can transport an independently supplied
downstream correctness theorem.
`#sinter_schedule` also accepts `narrow` as an explicit ANF step.
Source trials include a separate [sharing analysis](../../Sinter/Elab/ObservationSharing.lean)
for newly duplicated calls, work moved inside a callback and uses of
an old array after an update. This is a bounded ranking signal. Later
optimizations can remove costs that it reports.

## OpenNbe as a second search interface

For a family of `List.all` lower-bound tests on the same named prefix,
the [conversion worker](../../Sinter/Jit/OpenDecision.lean) can share
the minimum across different thresholds within a comparison spine.
An empty prefix has a distinct summary. Each query still checks the
actual tail and the conversion evidence. A passing threshold can leave
an open tail stuck even when a source-level proposition about it is
provable. See [family tests](../OpenFamily.lean).

[OpenSpine](../../Sinter/Jit/OpenSpine.lean) transports a known constructor
count and the exact unresolved suffix through maps and appends. Both
`List.length` and a left fold with a literal initial count and an explicit
successor step can consume this evidence. Payload functions can stay
unevaluated. Matching counts alone cannot discharge distinct open tails.
The worker falls back to ordinary conversion when the segment derivation
cannot establish equality. See [positive and negative cases](../OpenTransport.lean).

[OpenNbe](../../Sinter/Jit/OpenNbe.lean) already separates a concrete
answer from a neutral with pending eliminations. In particular a positive
staged prefix can leave a single `all` frame over a rigid suffix. Reopening
that demand now preserves the frame. The old direct suffix route blocked
the whole application, losing the cut while preserving its readback.

* [OpenResume](../../Sinter/Jit/OpenResume.lean) exposes the spine once.
  A task can be extended by a new client or resumed under the same
  environment. A conversion of the head needs a real derivation. Each
  available frame rule offers a sufficient local conversion.
* [OpenQuery](../../Sinter/Jit/OpenQuery.lean) runs that interface backwards.
  `t.ask target cut fuel` checks candidate answers in their **outer**
  contexts. A retained demand explains which inner conversion would
  justify that result. `d.expand` can replace one demand with a stronger
  one. `d.try?` attempts to discharge it. A missing route is inconclusive.
  A cut is a count from the neutral head. The caller chooses how many
  cuts and expansions to attempt. Fuel bounds depth per comparison.
* [The example](../OpenQuery.lean) asks why a nested client could return
  11. One sufficient obligation is a true list predicate. An empty
  suffix suffices for that obligation. The second condition is stronger
  than the first. Neither binds the caller's rigid input to an empty list.
* For a genuinely variable future input, `Family` instead stores a
  residual function and a derivation quantified over the future input.
  `NatPrefix.prepare` scans the constant prefix once. Different tails
  can then give opposite answers or leave a new neutral.

These two interfaces have different judgments. The source bridge needs
a Lean equality theorem approved for csimp. OpenNbe gives an internal
`CicDefEq` derivation. It is not a way to bypass the source checker.
No new constructor has been added to serialized kernel syntax.

### From a demand to a network

[OpenFrontier](../../Sinter/Jit/OpenFrontier.lean) interleaves attempts
to answer a goal with the remaining cuts and the generated subgoals.
A report can be resumed with more turns. The turn count is additive up
to the configured ceilings. These are alternative sufficient goals,
whereas a source rule's premises form a conjunction. Merging equivalent
goals here does not imply that their implementations cost the same.

[OpenHoles](../../Sinter/Jit/OpenHoles.lean) keeps assignable slots
outside KExpr. An assignment can mention only the declaration's
allowed free variables. At another occurrence, an explicit substitution
permits weakening and renaming under binders. [OpenPattern](../../Sinter/Jit/OpenPattern.lean)
checks an inverse for distinct local arguments. A successful inversion
reconstructs the right side at that occurrence. Scope and syntactic
agreement alone cannot establish typing, conversion or ownership.

[OpenNetwork](../../Sinter/Jit/OpenNetwork.lean) stores immutable snapshots.
Declare inputs with `declare?`, submit an oriented equation with `submitEq`
and a conversion client with `submit?`, provide an input with `set?`, and
give `run` a turn budget. Each query uses a uniformly certified family.
The network wakes just the jobs registered on changed keys. A ready
conversion gets one turn before rejoining the FIFO. An assignment can
also wake an equation which in turn wakes further clients. Keep an
earlier network value to explore another branch. An assignment receipt
checks both current sides. A conversion certificate checks the job and
current arguments before composing its original family law with the
answer proof. A certificate is indexed by its snapshot.

The [integration test](../OpenNetwork.lean) consumes a known prefix of
1,024 elements, binds one slot via another and feeds two clients of the
same predicate. The old snapshot remains unresolved. Passing and failing
suffixes solve opposite queries. A rigid suffix leaves pending questions.
A third client stays asleep. A cycle with no external input stops consuming
turns. Rejected orientation does not imply that no solution exists.

### Only subscribe to necessary inputs

`Family.Support` supplies a list of slot keys, a projection of any full
input onto those keys, and a residual reader. Its proof must recover the
family's residual for **every** input. The reader and its support can be
extended with fixed outer frames.

For a lower bound of 1, the fixed prefix `[5,0,7]` already makes
`List.all` false. A job made from
`(NatPrefix.schedule {} 1 [5,0,7] 9).job (bool false)` can run even
before slot 9 is declared. The prefix `[5,7]` still needs slot 9.
The original `Job.one` always requests its slot. No guess about the
unknown tail is necessary.

Use `Network.supported?` to lift an answer back to the original
question. `Certificate.lift?` checks the keys, the question at the actual
values and the target. The `sound` theorem covers every completion agreeing
on those values. The `uniform` theorem handles the empty projection.
[Evidence replay](../OpenEvidence.lean) can supply the same certificate.
This API does not change the kernel worker protocol or automatically
compute a minimum support for arbitrary programs.

### Operational limits on reuse

* [OpenDeadline](../../Sinter/Jit/OpenDeadline.lean) separates a receipt
  for a past question from permission to act at the current point. It
  requires an actual machine run, a still-authorized observation, trace
  silence and a grade within the limit. Search turns are not machine
  time. A remembered answer cannot undo a successful advance. This is
  a proof interface, not an atomic commit protocol.
* [OpenInvalidation](../../Sinter/Jit/OpenInvalidation.lean) uses a
  separate instance of the [same subscription index](../../Sinter/Jit/OpenWake.lean)
  for prior observations. The keys are possible starting addresses of
  overlapping eight-byte writes. A window with width w may need w+7 keys.
  It requires complete write information in one arena. The
  [regression](../OpenInvalidation.lean) distinguishes current bytes from
  a saved historical value. No automatic runtime write barrier is installed.
* [OpenBoolean](../../Sinter/Jit/OpenBoolean.lean) handles a positive
  conversion to either Boolean constructor with one left normalization.
  An unknown stays unknown, even when comparison to true failed.
  This API does not change the external Lean worker protocol.

## Verification

Run `tests/run_abduction.sh` after building sinterc, Sinter.Core.ObservationDifference and Sinter.Elab.ObservationSession on Linux x86-64.
It builds the library and clients in separate processes, checks that a
conditional theorem becomes a rule only in the eligible caller, compares
both strict native executables to a closed oracle and exercises the
interactive protocol. The wider `tests/run_observation_contracts.sh`
includes the OpenNbe tests and entry-driven strategy composition.

After building `Sinter.Jit.OpenNetwork` and `sinterc`, run
`lake env bash tests/run_open_network.sh` on Linux x86-64. It builds
and runs the scheduler with Sinter itself. It exercises concrete and
unresolved clients, rollback and dynamic cut selection. It also compiles
[dependent and polymorphic callbacks](../PartialProof.lean). A named
worker can erase a proof argument whose position the closure must still
consume. A generic worker can also expect a box where its specialized
caller passes a full-width word. The native checks exercise both
directions of the conversion across an indirect call.

### Sharing evidence between suspended clients

[OpenEvidence](../../Sinter/Jit/OpenEvidence.lean) indexes ordered pairs of
expressions in one environment and one immutable network snapshot.
Use `subscribe?` for an existing job with a frontier or `attach?` for a
standalone report. A client can request further exploration with `resume?`.
`supply?` accepts a proof of the exact requested conversion. `probe?` can
try to construct that proof. `propagate n` processes at most n arrivals.
An answer to one client's request may become evidence for a second
client. Cyclic subscriptions need an outside fact.

Each root retains its own proof of how a sufficient premise answers
its question. `certificate?` checks the original family, arguments and
job against the network. Hashes accelerate lookup. They have no role in
the proof. The [tests](../OpenEvidence.lean) deliberately collide two
different terms and independently replay a chain in the kernel.

## Separating the local theorem from the concrete link

These two commands create explicit implementations and ordinary Lean
theorems. Neither installs a replacement. The distinction matters even
when `#sinter_axiom_path` locates a forbidden dependency several modules
away. A link to the original program may still use `Classical.choice`.
It does not gain permission to serve as a Sinter compiler rule.

```lean
import Sinter.Elab.ObservationFactor

def price (x n : Nat) :=
  let chosen := if x % 2 == 0 then some (n+1) else none
  chosen.getD 7

factor_observation price as quotePrice
#check quotePrice_transport
#check quotePrice_link
```

[Factoring](../../Sinter/Elab/ObservationFactor.lean) derives a statement
that applies to any producer `p` with `p 0 = n+1` and `p 1 = 7`. It proves
`p (x % 2) = quotePrice x n`. Nothing is required at 2 or above.
`quotePrice_link` names the original implementation and instantiates the
transport theorem. The generated code and transport theorem must pass
the constructive axiom check. Concrete equations can be supplied with
`using [lemma₁, lemma₂]`. Only the link may inherit choice, and only if the
source already depends on it. See [the alternate producer and refusal
tests](../ObservationFactor.lean).

Within the finite selector fragment, equal specialized requests share
one concrete answer. The planner tries each selector first, ranking
the resulting trees by the number of remaining tests and bindings.
The order can change without asking the producer again. The generated
tests use ordinary Nat Boolean equality even inside a client with a
custom local instance. This is a bounded heuristic.

[Proof abstraction](../../Sinter/Elab/ObservationAbstract.lean) takes
a different route. With `abstract_observation tariff as dispatch`, it
opens the source's transparent definitions and projects class fields.
It turns inherited theorem references into explicit proof parameters.
`dispatch_local` must be valid for every choice of those proofs.
`dispatch_link` supplies the originals. The target may itself inherit
choice in this mode. Inspect it separately before choosing a runtime
path. A new use of choice in the proposed proof cannot be hidden behind
the source's dependencies. Choice-bearing inductive signatures can
prevent abstraction. [Adversarial controls](../ObservationAbstract.lean)
exercise these boundaries and instantiate the same local theorem with
a constructive witness.
