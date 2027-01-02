# Source observations at machine exits

Suppose the caller only tests whether the answer is zero. A compiler may keep a Boolean for that caller, while a different client needs the entire word. If the same result also escapes to an unknown client, that second use can rule out the Boolean representation. The unit of reasoning is the computation together with its permitted continuations.

## Two directions across a boundary

Let R(x,y) say that target answer y represents a permitted observation of source answer x. Think of P as a set of possible source outcomes and Q as a set of acceptable target outcomes. Temporarily omit the final state, event trace and cost from the notation.

| Direction | Predicate |
|---|---|
| Push P forward | F(P)(y) = ∃ x, P(x) ∧ R(x,y) |
| Pull Q backward | B(Q)(x) = ∀ y, R(x,y) → Q(y) |

The key equivalence is **F(P) ⊆ Q iff P ⊆ B(Q)**. For a function R(x,y) given by f(x) = y, the backward test is just Q(f(x)). A relation also accommodates a choice of representation.

[Post.adjunction](../../Sinter/Core/OmniTower.lean#L397) proves the equivalence with the state and bill restored. Each related outcome has the same final handler state and event trace, and the target's cost cannot exceed the source's cost in the specified model. Forward transport follows the order of the passes. Backward transport reverses it. Both composition equations and the resulting rule for composing refinements are in the same module.

[refines_iff_post](../../Sinter/Core/OmniTower.lean) specializes P to the actual source execution relation. From every safe initial state, the target must satisfy a **total** weakest precondition whose result is explained by a source execution. This rules out justifying a stuck target by the absence of any bad return. [refines_iff_backward](../../Sinter/Core/OmniTower.lean) expresses the same obligation through all pulled-back client tests.

A target may resolve nondeterminism. These directions are equivalent ways of proving refinement. They do not assert that the target realizes every possible source behavior.

## Changing the effects and the representation together

[Transport.adjunction](../../Sinter/Core/Transport.lean) is shared by the executable demand analysis and [Boundary](../../Sinter/Core/EffectBoundary.lean). A boundary specifies a relation between two worlds and a relation on bills that respects idle and sequencing. The source and target can use different handlers, state types, effect signatures and result types. The result relation takes **both final states**. This allows a reference to be interpreted in the heap where it was allocated.

* `At` checks a pair of initial states. A caller must choose the admitted pairs. `iff_post` gives the equivalent total target obligation conditional on a safe source.
* `At.bind` sequences two operations. The second pair of continuations must work on related replies in the worlds established by the first pair.
* `At.trans` composes two changes of implementation. A single middle outcome supplies the result, state and bill. The final relation may hide that witness.
* `exact_iff` recovers the previous same-handler rule. `observing` permits selected private probes to disappear. It retains every syscall and reply, preserves visible order and bounds target cost by source cost. An arbitrary custom bill relation needs its own justification for what clients can observe.

## When equal objects can share storage

Consider two allocations of the same record passed in either order to a join. Adding the two first fields is independent of storage identity. Comparing their addresses can distinguish one allocation from two. Both programs compute on equal mathematical values. The second can return a wrong answer after unrestricted common subexpression elimination.

[Structured.plan](../../Sinter/Perceus/Structured.lean) classifies the module once. A closed process without identity or ownership observers can use the simpler unrestricted pass. Ownership observers such as linear sends and sharing diagnostics block aggregate sharing throughout the module.

In an open library or in the presence of identity observations, the compiler first finishes the rewrites preceding sharing. The resulting table is the input to a single lazy [observation flow](../../Sinter/Perceus/ObservationFlow.lean) analysis. Direct argument uses flow through the actual formal parameters. A record can pass through several helpers whose final consumer needs only one field. All returns are public, since an external caller could compare their identities. Unknown consumers, captures and whole uses block the affected permissions. Binding keys include the function name. Duplicate names combine restrictions. A failed graph check denies the optimization.

One subtlety arises at joins. Jumping out of a nested scope can give an older continuation the current binding of a captured variable. The lexical graph alone can miss that use. The sharing check rejects active name and label shadowing. [Adversarial tests](../SharingAdversary.lean) reproduce the wrong comparison under a blind merge and test a producer whose client is linked later.

[permitted_across_calls](../../Sinter/Assurance/ShellObservation.lean) connects the actual table permission to a common checked solution in which both abstract probes may disappear. Visibility is defined by paths to whole demands independently of the solver's upper bound. The isolated checker and its theorem `permitted_pair` keep all calls opaque. [Call sharing](../ObservationCallSharing.lean) exercises the difference through two calls. The proofs cover the graph and probe semantics. Connecting concrete RC heap executions to the graph still requires a simulation.

## Which distinctions survive?

[Answers](../../Sinter/Core/Observation.lean) gives a strong handler-independent criterion over continuations. Its composition, binding and decoding rules transport observations. [Supplies](../../Sinter/Core/Observation.lean#L90) permits handler-specific refinement. For a pair of answers, [supplies_pair_iff](../../Sinter/Core/ObservationFanout.lean#L108) requires **one** source execution explaining both. Choosing a fresh source execution for each test would incorrectly allow combinations the source can never produce.

[Deferred](../../Sinter/Core/Deferred.lean) lets the next question depend on an early answer. A saved value has to support every allowed later choice. The [worker selector](../../Sinter/Frontend/WorkerRequest.lean) uses this interface before deciding whether to materialize a signature and body.

## From a continuation test to registers

[Orthogonal and TT](../../Sinter/Cert/LogicalRelation.lean#L622) pair a source test with a machine test that can see a returned word and a future heap. A distinguishing continuation recovers word equality in [observe_word](../../Sinter/Cert/LogicalRelation.lean#L768). [ArmClient.run](../../Sinter/Assurance/Arm64LinkTest.lean#L44) uses this fact in the execution proof for a linked ARM64 caller.

[Package.observeExit](../../Sinter/Assurance/ObservationExit.lean) connects the decoded source event to the exit of both emitted images for a recognized projection with one live argument. The same source natural explains the tagged bits in x86-64 RAX and ARM64 X0. A caller can select any predicate of those bits after the package has been installed. Return address, stack, preserved registers and arena contents remain part of the exit conditions. The proof uses the unbounded-stack case of the execution contracts, the formatted heap, small natural inputs below 2^62 and the x86 quiet-oracle condition. It starts at function entry. The native exit predicate alone does not assert a complete observation log.

Run `bash tests/run_olean_replay.sh` in the full proof workspace. It checks actual modules including an erased binder and rejects nonprojections. It also launches the resulting Linux executables.

The general mathematical equivalence does not supply a decision procedure for arbitrary source programs or machine code. The source-to-image example has a specific recognizer and checked execution certificates. General use still needs a checker connecting each accepted transformation to its observable result, ownership, machine representation and exit behavior. The [whole-system theorem](../../Sinter/Assurance/WholeSystemSpec.lean#L318) exposes its remaining premises explicitly.
