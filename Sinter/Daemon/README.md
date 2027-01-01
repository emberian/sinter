# Editing a resident native graph

Use a Linux x86-64 build of `sinterc`. It starts a separate copy of
itself to run the compiled code. The child receives fixed slot boundaries
at startup and checks each update against its assigned slot. Pass the
project's import closure in dependency order, with the application last.
For example, for a file declaring `def bump (x : Nat) := Nat.add x 1` run

```sh
.lake/build/bin/sinterc daemon "$(lean --print-prefix)/lib/lean/Init/Prelude.olean" Bump.olean --entry bump
```

Repeat `--entry` for additional roots. Without it the last file's scalar
definitions are selected. Use only trusted Lean inputs and clients. The
daemon can read paths and execute the supplied code. It does no kernel
type checking of incoming ASTs. The optional `--no-csimp` flag keeps the
original definitions when an import's optimization theorem cannot be
verified. This option installs no csimp rewrites.

The daemon reads newline-terminated requests on stdin and flushes a
single response on stdout. Wait for `READY` before the first request.
For example, the two executions below return 8 and 49.

```text
PING
INSPECT bump
RUN bump 7
PATCH_DECL bump mul=7 RUN bump 7
ADD_RULE 0 RUN bump 7
CHECK
QUIT
```

* `INSPECT name` returns the slot's byte offset, current decimal CAM mask,
  emitted length and startup SCC rank.
* `PATCH_DECL name path` takes one definition from a new `.olean` or
  MACHKENV file. Paths cannot contain spaces. For a diskless delta send
  `PATCH_DECL name @N` followed by a newline, then exactly N bytes of
  MACHKENV, up to 64 MiB. The next header starts immediately after those
  bytes. Inline `nat=N`, `add=N` and `mul=N` build Nat expressions
  returning N or adding/multiplying the last argument by N.
* `ADD_RULE mask` enables native region optimization for procedures whose
  summaries contain every bit of the unsigned decimal mask. Bits 0 through
  6 indicate constants, arithmetic, calls, conditional/table branches,
  loads, stores and SIMD/FP. Bits 16 through 63 come from the name hash.
  A mask can select multiple rows, including collisions. Each match is
  compiled from its own current SSA. Zero selects all rows.
  At load time the daemon prepares an optimized SSA variant for each
  initial row. A proof ties it to that row's body. Replacing a declaration
  discards the variant. The cold comparison recomputes it independently.
* `RUN name [args...]` invokes a scalar export with zero to five unboxed
  decimal Nat inputs below 2^63. Results with 200 limbs or more are
  printed in hexadecimal. Append RUN to either edit for execution in
  the same transaction.
* `CHECK` recompiles every row using the final graph and compares the CAM
  array, the resident image and the live executable bytes. This full pass
  is outside the edit path. EOF and `QUIT` close the worker.

A successful request starts with `OK`. A rejected edit starts with `ERR`
and leaves the previous graph in place. Treat worker loss or transport
failure as fatal and restart. A native fault can kill the separate worker.

## Compilation boundary

Startup keeps the cursor forest and an indexed kernel view. Perceus uses
a fixed call table. The daemon avoids cross-slot inlining and constant
interning. The native compiler checks SSA and obtains each stencil from
DeclCache with local branches resolved. Page-aligned slots retain their
addresses. Only direct rel32 calls and jumps remain to be bound. The
embedded worker loads the initial image once, then receives binary updates.
It only writes while execution is disabled and restores RX before calling.

Binary replacements can use monomorphic scalar signatures over Nat,
Int, Bool, UInt8/16/32/64, USize and Float. Exports other than Nat functions
need explicit `--entry` flags. Higher-order dispatch tables are built once
on load. Only Nat exports can be invoked with `RUN`.
A replacement may call resident scalar exports within the fixed SCC order.
New helpers, changed signatures, an enlarged slot or a new edge that
violates this order require a reload. A caller depends on the callee's
address and ABI, so replacing a body only writes that slot, including in
a recursive component. No code is read from a previous process.

`Sinter.Daemon.liveDaemon_batch_equiv` is equality of the compiler state
after a list of decoded edits with independent rematerialization of the
final SSA graph at the same layout. It covers the relocated byte arrays
and summaries. The proof boundary excludes kernel erasure, instruction
semantics, IPC, permissions and the host execution environment. This live
path does not run the standalone ELF certificate checker.

Run `tests/run_live_daemon_gate.sh` after building `sinterc` to exercise
the line and binary inputs, an unchanged caller, invalid edits, mask
selection, cold comparisons and the 1,000-edit round-trip benchmark.
