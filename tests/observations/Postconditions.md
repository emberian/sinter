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

## Which distinctions survive?

[Answers](../../Sinter/Core/Observation.lean) gives a strong handler-independent criterion over continuations. Its composition, binding and decoding rules transport observations. [Supplies](../../Sinter/Core/Observation.lean#L90) permits handler-specific refinement. For a pair of answers, [supplies_pair_iff](../../Sinter/Core/ObservationFanout.lean#L108) requires **one** source execution explaining both. Choosing a fresh source execution for each test would incorrectly allow combinations the source can never produce.

[Deferred](../../Sinter/Core/Deferred.lean) lets the next question depend on an early answer. A saved value has to support every allowed later choice. The [worker selector](../../Sinter/Frontend/WorkerRequest.lean) uses this interface before deciding whether to materialize a signature and body.

## From a continuation test to registers

[Orthogonal and TT](../../Sinter/Cert/LogicalRelation.lean#L622) pair a source test with a machine test that can see a returned word and a future heap. A distinguishing continuation recovers word equality in [observe_word](../../Sinter/Cert/LogicalRelation.lean#L768). [ArmClient.run](../../Sinter/Assurance/Arm64LinkTest.lean#L44) uses this fact in the execution proof for a linked ARM64 caller.

[Package.observeExit](../../Sinter/Assurance/ObservationExit.lean) connects the decoded source event to the exit of both emitted images for a recognized projection with one live argument. The same source natural explains the tagged bits in x86-64 RAX and ARM64 X0. A caller can select any predicate of those bits after the package has been installed. Return address, stack, preserved registers and arena contents remain part of the exit conditions. The proof uses the unbounded-stack case of the execution contracts, the formatted heap, small natural inputs below 2^62 and the x86 quiet-oracle condition. It starts at function entry. The native exit predicate alone does not assert a complete observation log.

Run `bash tests/run_olean_replay.sh` in the full proof workspace. It checks actual modules including an erased binder and rejects nonprojections. It also launches the resulting Linux executables.

The general mathematical equivalence does not supply a decision procedure for arbitrary source programs or machine code. The source-to-image example has a specific recognizer and checked execution certificates. General use still needs a checker connecting each accepted transformation to its observable result, ownership, machine representation and exit behavior. The [whole-system theorem](../../Sinter/Assurance/WholeSystemSpec.lean#L318) exposes its remaining premises explicitly.
