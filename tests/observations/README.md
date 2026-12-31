# Observable continuations

A producer returns a value. Its caller may need only a question answered
about that value. A pass can change the representation if it can deliver
that answer with the required effects for every admitted continuation.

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
  Sinter.Perceus.StreamObservation Sinter.Gpu.TilePlan Sinter.Elab.Observation
lake env bash tests/run_observation_contracts.sh
```

The separate native source-splice check is `tests/run_observations.sh`
after building `sinterc`.

## Open integration work

1. Derive and validate observation summaries from actual ANF callers, including
   aliases and escaped values. Compare a single retained traversal against
   recomputation, and report rejected candidates as well as successful ones.
2. Extend the declared-store model to inferred call footprints and ownership.
   If a write invalidates a witness, find another realization or fall back.
3. Carry the ordered chunk law to generated shader instructions, capacity
   bounds and Vulkan publication barriers. Measure the direct path against
   materialization with multiple consumers before selecting a default.
4. Generate history collectors for the permitted advances between observation points.
   A decoder for a past answer alone cannot authorize resuming a past state.
