# Lean 4 compiler benchmark gate

The benchmark sources, argument initializers, and expected output come from
[leanprover/lean4, tests/compile_bench](https://github.com/leanprover/lean4/tree/master/tests/compile_bench).
The upstream material retains its Apache 2.0 license (see LICENSE.upstream).
The only additions to those Lean files are two license and provenance lines.
The Sinter entry adapters, driver, and runner are AGPL-3.0-only.

Run `tests/run_lean4_compile_bench.sh compile build/lean4_compile_bench` on
a Linux x86-64 builder with the pinned toolchain. The separate `reference`
and `sinter` phases can also populate the same directory. Copy the directory
to the Linux measurement host and run
`tests/run_lean4_compile_bench.sh run build/lean4_compile_bench`. Copy the
resulting directory including the .stdout files to Apple Silicon for the
same `run` command. The Darwin branch uses only the C host driver and pulled
libraries. Each phase also accepts an explicit program list after the output
directory. The output directory used during compilation must be under the
project root.

Each build sample includes both processes. Sinter elaborates the source
with appended entry declarations into an olean, then compiles it with
`sinterc compile-olean --allow-partial` and writes both library formats.
The reference runs `lean --c` and `leanc -O3 -DNDEBUG` on the upstream source
alone. Building Sinter itself, directory setup, concatenation, code signing,
and building the driver are outside those samples. Execution includes
process startup, dlopen, arena setup, final drop drain, and stdout capture
on the Sinter side. The reference timing includes its runtime startup.
Every timed execution must match the byte oracle. The JSON files give all
seven samples and the median in nanoseconds. Setting `SINTER_PROFILE=1` on
the builder adds separate seven-sample CLI timings and phase profiles.
The qsort profile also includes a run with Init/Prelude.olean. The
individual backend timers are included in the RegAlloc+Emit total.
Set `SINTER_ALLOC_STATS=1` when running the host directly for untimed
arena, allocation, reuse and drain counters on stderr.

The default uses upstream test arguments. With TEST_BENCH=1 the larger
arguments use a fresh leanc oracle, since the upstream expected files apply
only to test sizes. The fixed driver arenas and host stack may be insufficient
for the larger cases. A trap or output mismatch fails the gate. The qsort
reference has no expected output file, so it must exit successfully with
empty stdout. The driver checks the size and order of each sorted array.
For binarytrees.st the host orchestrates make/check/sumT and retains the
long-lived tree. For deriv it prints each returned count. For nat_lit the
adapter expresses the IO range as an ascending tail-recursive accumulator.
For unionfind the adapter returns the upstream Except value. The driver
verifies the success tag before printing the result. The other adapters
return numeric results or pairs from upstream functions.

The compiler's machine Int path is limited to signed 64-bit values and
intermediates. Tagged natural numbers are limited to 63 bits. The additional
arbitrary-precision sources are kept for coverage diagnostics.
An executable artifact with containsPartialDefs=true uses operational
implementations and makes no claim of total kernel erasure.

Three additional checks run outside the timing tables. The primitives fixture
checks scalar representations, shared and unique arrays, reference counts,
a queued parent with repeated references, Option eliminators and the
distinction between kernel and executable compilation. The structural
fixture checks polymorphic tree and list recursion with Prelude available
in total mode. Its allocation limit rules out a history pair per node. The
lia_arithmetic fixture compiles the upstream liasolver file and exports
only Int.roundedDiv and Int.mod'. The driver compares their outputs to
an independent nearest-integer calculation for positive, negative and
zero divisors. This does not measure the complete solver. The qsort
preflight counts physical buffers of the final capacity on an isolated
length-79 call and compares every distinct size to an independent C sort
before the seven timed sortedness checks.
