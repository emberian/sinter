# Sinter metaprogram JIT

The plugin requires Linux x86-64 and Lean v4.37.1 with the matching
`ir_interpreter.cpp` hook. Build `lake build libsinter_meta_jit` from
the Sinter workspace. Load it at startup with
`--plugin=/absolute/path/to/libsinter_meta_jit.so`. The initializer
registers the provider only if the executable exports
`lean_register_sinter_meta_v1`. Set `SINTER_META_TRACE=1` for per-interpreter
native entry and fallback counts.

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

The runner needs `strace` for separate process checks. It gives all four
modes the same IR-only `Checker.olean`, compares outputs and module bytes,
and reports wall time and peak RSS for fresh Lean processes. Only elaboration
of `Module.lean` is timed. The command checks a CNF model count and emits
`chainModels`, which the following theorem uses.

The compiler accepts a subset of well-typed Lean IR. Its raw entry follows
Sinter's register convention and its boxed entry follows Lean's owning
closure convention. The cache belongs to one interpreter. Only earlier
successful compilations in that cache can be linked into a new image.
An unsupported body stays interpreted. When a callee becomes native, its
active caller can retry a previous miss on the next call or tail iteration.
