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

[Discharge](../../Sinter/Elab/ObservationDischarge.lean) uses fresh theorem
metavariables, a fixed caller context and a per-solve table of completed
subproofs. A table hit costs a visit. A cycle alone cannot justify a
proof. Unknowns, failed alternatives and exhausted searches are not
memoized as negative facts. Unconstrained non-proof parameters and
dependent premises with outstanding metavariables decline. This is
bounded backward chaining with successful-subgoal memoization. It does
not implement general recursive tabling or completeness.

[Abduction](../../Sinter/Elab/ObservationAbduction.lean) can lift a matched
application into its consumer by congruence. It checks the top-level
ordinary if arms independently with their local hypotheses, and can
rewrite one arm via `ite_congr`. A failed scoped search retries without
the local assumptions if budget remains. Terms containing loose bound
variables are excluded from direct matching. The first solved route
wins. Conditional alternatives prefer fewer missing premises. Neither
rule measures profitability. The explicit conditional export command
registers a theorem in the library, never an unconditional csimp rule.

## A read-only loop for tools

After compiling trusted project modules and `Sinter.Elab.ObservationSession`,
start a single-snapshot worker from the project root.

```sh
lake env python3 tools/observation_session.py MyProject.Queries
```

The ready line includes protocol version 1. Write one JSON object per
line, with a fully qualified declaration name and optional id and budget.

```json
{"id":1,"name":"Demo.bill","budget":128}
```

Each success has an id, ok=true and a result object. Inspect status,
attempts, visited and spent first. A route adds the selected site,
offer, instantiated premises, local guards, residual, missing facts and
supply trace. Text fields describe expressions for inspection only.
The worker takes no source input and cannot publish rewrites. Close stdin
to exit. Restart after changing imports. Startup runs ordinary Lean module
initializers. Only load trusted modules. The launcher uses Unix pipes
and bounds lines at 8192 bytes.

## OpenNbe as a second search interface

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

## Verification

Run `tests/run_abduction.sh` after building sinterc on Linux x86-64.
It builds the library and clients in separate processes, checks that a
conditional theorem becomes a rule only in the eligible caller, compares
both strict native executables to a closed oracle and exercises the
interactive protocol. The wider `tests/run_observation_contracts.sh`
includes the OpenNbe tests and entry-driven strategy composition.
