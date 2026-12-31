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

Run on a configured Lean build host from the repository root.

```sh
lake build Sinter.Core.ObservationFold Sinter.Perceus.StreamObservation Sinter.Ui.PixelObservation Sinter.Elab.Observation
lake env bash tests/run_observation_contracts.sh
```

The separate native source-splice check is `tests/run_observations.sh`
after building `sinterc`.

## Open integration work

1. Derive and validate observation summaries from actual ANF callers, including
   aliases and escaped values. Compare a single retained traversal against
   recomputation, and report rejected candidates as well as successful ones.
2. Tie each retained input to physical locations and ownership across calls.
   If a write invalidates a witness, find another realization or fall back.
3. Carry the ordered chunk law to generated shader instructions, capacity
   bounds and Vulkan publication barriers. Measure the direct path against
   materialization with multiple consumers before selecting a default.
4. Extend the time model to permitted advances between observation points.
   A decoder for a past answer alone cannot authorize resuming a past state.
