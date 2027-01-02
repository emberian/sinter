# Ownership and reclamation

A temporary object's cost depends on three separate choices. Does an
observable result require building it? Which operations need to know
whether it has another owner? When can we reclaim the storage?

Perceus answers part of the second question. Sinter uses its annotations
to preserve shared values and reuse unique cells. The Incinerator runtime
already participates in allocation and reclamation. It also handles traced
objects, promotion and cycle collection. Replacing every count by a tracing
operation would lose the information that allows many updates in place.

## Investigate at the point where the cost first appears

| Observation | What to inspect | Current intervention |
|---|---|---|
| A traversal builds a tree, consumes it, then returns a scalar. | Which constructor fields can reach the answer? Is construction depth bounded? | [Region elimination](../../Sinter/Elab/ObservationRegion.lean) unfolds bounded producers and their consumers under binders. The kernel checks the resulting equality. |
| Two projections repeat the same producer. | Which rewrite removed the original binding? | [Mapped ranges](../../Sinter/Elab/ObservationMappedRange.lean) transport the single-use producer through its original context. [Spine](../../Sinter/Elab/ObservationSpine.lean) limits wrapper exposure to supported result types. |
| A sparse graph traversal copies an entire heap on each edge. | Find the last use of the old heap after the update. Inspect packet reads, including the empty arm. | [Pre-RC scheduling](../../Sinter/Perceus/Anf.lean) can reuse an earlier size and place a consuming call in both arms after independent result reads. [Alias tests](../ArraySnapshot.lean) keep the old array observable. |
| A read-only search resets every visited node and retains its children. | Does its join duplicate the function body under renaming? Can the loop exit on a populated node? | [Traversal loans](../../Sinter/Frontend/LeanExpr.lean) recover such self-tail calls and borrow the cursor. Exhaustive folds keep incremental release. [Controls](../TraversalLoan.lean) include changing keys and captures. |
| A high share of instructions falls in retain and release helpers. | How many change an ordinary shared count? Which must handle the last owner, promotion, overflow or a traced object? | Inline the common header change in small rows, preserving the existing helpers for exceptional counts. Check register pressure and emitted text as well as time. [Tests](../LocalCountTest.lean) exercise the guards. |

The first two transformations have checked source links. The last three
include structural checks and native regressions. These are different
levels of assurance. A checked instruction stream also needs correct
runtime and representation assumptions.

## Native release capacity

A single array can enqueue every distinct child before the next pop.
The [native launchers](../../Sinter/Object/NativePorts.lean) reserve a
1 GiB heap and a 512 MiB work view using demand-paged mappings. This
changes the virtual address space required by a process. Physical use
depends on which pages it touches. Allow additional address space for
code, the stack and other mappings.

The capacity argument assumes distinct pending shells occupying at least
16 bytes each. Each queue entry uses eight bytes. The first 128 reserved
heap bytes leave enough room for the 48-byte return area in the work view.
The runtime retains its overflow trap for undersized or invalid views.
The [fanout regression](../run_release_fanout.sh) checks process exit
status as well as output for both shared and distinct children. These
arena sizes apply to the native launchers. Wasm has its own memory layout.

## Counting work

Use [the wide suite](../wide/README.md) to compare matched inputs and
native text. Inspect function-level instruction counts for
`mach_array_prepare`, `mach_dup_val`, `__sinter_release`, `mach_drop_lazy`,
`mach_drain_drops`, `mach_incin_local_free` and the allocating callers.
A reduction in helper calls can mean that the compiler inlined the same
work. Count all instructions and check bytes, peak RSS and wall time.
Double the workload size to distinguish a constant-factor issue from a
copy proportional to the current collection at every step.

The `--profile-heap` variant changes code generation. In particular
`LowerM.Trace.plan` declines traced leaf placement under heap profiling.
A tick can also come from a reference write. Count calls from specific
user sites in the ordinary image before inferring whether a policy ran.
Use `--fip-stats` for the static unique-input credit analysis and
`inspect --json` for sites, ownership decisions and loops.

## Proposed runtime experiment

The most useful alternative to test is a bounded private allocation
region with logical counts and reset/reuse intact. The physical allocator
can withhold individual frees and return the region as a unit. A test
should include a counting implementation, an implementation without counts,
the private region with reuse, and a fused producer/consumer when possible.
Measure live and committed memory separately. A speedup on a sealed,
one-shot heap says little about repeated calls under a live parent.

A candidate for the first implementation is an immutable, first-order
worker with immediate inputs, one immediate result and a closed call graph.

1. Check the transitive call graph, value layouts, stack bound and a
   conservative allocation bound. Refuse unknown callbacks, publication,
   mutable references, external effects, escaping boxes and finalizers.
2. Reserve a disjoint worker-private bank, result slots and drop worklist
   within the normal memory budget before entry. Fall back before executing
   the worker if there is no lease or the bound does not fit.
3. Keep count changes and reuse decisions local. A physical free inside
   the bank must leave the ordinary allocator and its queues untouched.
4. Check exit values and discharge the local obligations. Reset only the
   private bank once no continuation can refer to it. Faults, interruption,
   cancellation and collection require a scheduler handshake before reuse.

[Scratch lifetime checks](../../Sinter/Hints/Regime.lean) include
`ScratchPhase.check_valRel`, which relates values before and after clearing
a segment given the reachability check. That lemma alone does not cover
the worker ABI, the reservation bound, or scheduler interference.
The private-region allocator remains experimental.
