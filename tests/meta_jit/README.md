# Sinter metaprogram JIT

The plugin requires Linux x86-64 and Lean v4.37.1 with the matching
`ir_interpreter.cpp` hook. Build `lake build Sinter.Jit.MetaClosuresRefTest libsinter_meta_jit` from
the Sinter workspace. Load it at startup with
`--plugin=/absolute/path/to/libsinter_meta_jit.so`. The initializer
registers the provider only if the executable exports
`lean_register_sinter_meta_v1`. Set `SINTER_META_TRACE=1` for per-interpreter
native entry and fallback counts.

For a standalone check on Linux with the stock shared library, run
`bash tests/meta_jit/shared.sh` from the workspace root after building the
plugin. The test supplies the v1 host API, checks that the expression
constructor resolves into `libleanshared.so`, and counts finalizer calls on
a captured value and eight arguments after destroying the host context.

On an unmodified v4.37.1 source tree in a disposable Linux scratch directory,
put the release toolchain's `bin` first on PATH and set `LIBCXX_HEADERS` to
the libc++ `include/c++/v1` directory. Run `relink.sh lean-control` from that
directory, apply the Lean patch, then run `relink.sh lean`. The script
recompiles the interpreter and shell against the release archives. It creates
`lib` and `include` symlinks to the release and leaves the release unchanged.

From the Sinter workspace, with `$scratch` set to that Linux directory, run

```sh
python3 tests/meta_jit/bench.py \
  --stock "$(lean --print-prefix)/bin/lean" \
  --control "$scratch/bin/lean-control" --patched "$scratch/bin/lean" \
  --plugin .lake/build/lib/libsinter_meta_jit.so
```

The runner uses `strace` for separate process checks. It shares stock-built,
IR-only dependencies across modes and checks stdout and the SHA-256 of each
output module against stock, including every timed run. Each sample starts a
fresh Lean process. Mode order rotates between rounds. Pass `--runs 0` for
just the differential checks or `--baseline-plugin PATH` to time an older
provider on the same patched executable.

## Workloads

* `Module.lean` counts models of a 22-variable CNF, emits `chainModels`, and
  checks the result by definitional equality.
* `Rewrite.lean` runs a command implemented in `Rewriter.lean`. A recursive
  `StateRefT Nat BaseIO` pass rewrites every occurrence of a loose bound
  variable in a shared `Lean.Expr` tree. Each round captures a new renaming
  offset, starts a fresh counter, rebuilds the tree, and visits the output
  again to check the sum of the indices. The command checks each count and
  sum independently and emits a declaration checked by a theorem.
* Untimed probes exercise the register and stack ABIs, mutual recursion,
  partial application, shared heap captures, ref updates, and a closure
  passed between two separate `#eval` commands through an `IO.Ref`. The
  runner requires positive native hits for the paths under test. It also
  checks randomized CNFs and a deliberately failing diagnostic.

## Calling conventions and lifetime

The v1 hook supplies hot, well-typed λRC declarations of one to five word
parameters. A raw entry follows Sinter's register convention. Its adapter
accepts owning boxed arguments, unboxes scalars, and releases borrowed
arguments and heap scalar boxes after the raw call. Tail recursion uses a
parallel copy and jump. Other calls can link to an earlier image or to a
declaration in the current group. The provider retains bounded IR misses
so a later compilation can link mutually recursive helpers together.

Direct native calls resolve Lean-mangled functions through
`dlsym(RTLD_DEFAULT, ...)`, including symbols supplied by the executable or
`libleanshared.so`. They use the raw SysV word ABI with up to 16 arguments.
Unknown symbols, data references, ambiguous interior erased arguments,
and unsupported IR cause whole-declaration fallback. Lean 4.37.1 lowers
`Ref.set` to swap followed by a drop. `Ref.modify` uses take and put.

A `pap` needs a known declaration for its arity. Its captures transfer to
a Lean closure. Two hidden fixed arguments hold the owning entry and a
reference-counted token for the interpreter's executable pages. A permanent
host stub releases the token after the entry returns, so a closure can
outlive its interpreter. Only pages survive an escape, while the interpreter
drops its IR cache on teardown. `ap` transfers the closure and arguments
to `lean_apply_1` through `lean_apply_4` or `lean_apply_n` with a stack
vector. Trace hit counts measure interpreter-to-native transitions. Direct
calls and internal recursion do not increment them.
