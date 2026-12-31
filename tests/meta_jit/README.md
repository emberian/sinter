# Sinter metaprogram JIT

On Linux x86-64 the Lean v4.37.1 interpreter hook compiles hot λRC functions
with 1–16 word parameters, including the implicit context, state and world
parameters of Lean metaprograms. The plugin is optional. Unsupported
declarations continue in the interpreter.

## Build and run

Use the Lean v4.37.1 release toolchain to build the provider. The shared
runtime test supplies the host API and runs with stock Lean.

```sh
lake build Sinter.Jit.MetaClosuresRefTest libsinter_meta_jit
bash tests/meta_jit/shared.sh
```

For the differential checks, set `LEAN_SINTER` to a Lean v4.37.1 executable
with the matching v2 interpreter hook and put `strace` on PATH.

```sh
python3 tests/meta_jit/bench.py --stock "$(lean --print-prefix)/bin/lean" \
  --patched "$LEAN_SINTER" --plugin "$PWD/.lake/build/lib/libsinter_meta_jit.so" \
  --proof-only --runs 10
```

The runner builds the tactic dependencies once with stock Lean and no native
precompilation. It checks the trace for native calls, compares output and
SHA-256 of each fresh `.olean` to stock, and checks for unexpected child
processes. Timed samples run without tracing. The proof timings alternate
stock-first and JIT-first in fresh processes, including startup, elaboration,
checking and serialization. The disabled mode provides an untimed control.

Omit `--proof-only` for the full suite, including timings for the disabled
mode, model counter and rewriter. Use `--runs 0` for differential checks
alone. Optional arguments include `--plugin PATH` for the library override,
`--baseline-plugin PATH` for an older provider, and `--control PATH` for a
stock relink produced by `relink.sh lean-control` in a v4.37.1 source tree.

## Workloads

* `Subset.lean` searches for a subset of 22 weights in `MetaM`. The
  nine-parameter search calls a proof-building continuation through
  `lean_apply_n` and supplies a kernel-checked chain of `CanSum` constructors.
* `Proof.lean` lifts a local equality through 16,383 additions using
  `mkCongrArg` and `mkCongr` in an eight-parameter `MetaM` recursion.
* `Addition.lean` rewrites 65,536 leaves with a reverse local equality.
  Its nine-parameter traversal constructs the rewritten term and a proof
  using a specialized congruence theorem.
* `GoalChecks.lean` elaborates a local hypothesis in `TermElabM` and
  closes eight goals in `TacticM`.
* `Module.lean` counts models of a 22-variable CNF and emits a checked
  declaration. `Rewrite.lean` renames loose bound variables in a shared
  `Expr` tree in `StateRefT Nat BaseIO` and verifies counts and sums.
* Untimed probes cover every arity, overflow, a 16-word rotating tail
  call, mutual recursion, closures escaping across commands, references,
  randomized CNFs and a deliberately failing diagnostic.

## Calling conventions and lifetime

The v2 provider returns both an owning adapter and a raw entry in a single
compilation. Raw entries reserve RDI for the arena table and use five
integer registers plus stack words for IR values. Interpreter slots pass
directly with the IR's ownership conventions. The boxed adapter and Lean C
imports use six registers plus stack words. The adapter unboxes scalars,
then releases borrowed arguments and heap scalar boxes after the raw call.
A v1 host or provider can still use the boxed interface.

Groups of up to 128 functions and 512 KiB of code share one immutable
executable image. Direct calls can also link to earlier images. Native
imports resolve Lean-mangled functions in the process. Unresolved symbols,
data references and ambiguous interior world tokens cause fallback.

Partial applications transfer their captures to a Lean closure with two
additional fixed slots for an owning entry and a pin on the executable
pages. Lean passes a vector for total arities above 16, hence the special
stubs for 15 and 16 user arguments. Permanent host code drops the pin
after the entry returns. The shared-runtime test counts external
finalizers, checks heap scalar ownership and verifies that escaped code
stays mapped until the last closure call returns.
