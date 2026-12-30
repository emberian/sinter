<!-- SPDX-License-Identifier: AGPL-3.0-only -->
# Standalone Lean applications

Run from the package root on x86-64 Linux with the pinned Lean 4.37.1
toolchain, a built sinterc, Python 3.10+, procfs, pidfd support, GNU
readelf and ldd. The driver never invokes Lake. It runs the executables
directly, with no adapter, C host or resident process.

```sh
python3 -B tests/real_apps_bench/run_real_apps.py --sinterc .lake/build/bin/sinterc
python3 -B tests/real_apps_bench/run_real_apps.py --phase build --build-samples 3 --out build/apps
python3 -B tests/real_apps_bench/run_real_apps.py --phase run --samples 5 --quiet-pin 3 --out build/apps
```

Append application names to select a subset. Use a separate output
directory per selection. By default both phases run, with three builds
and five fresh process samples per backend. The default destination is
`build/real_apps`. Pinning selects an allowed logical CPU for the driver
and its children and suppresses progress messages. It does not isolate a
CPU from unrelated tasks. The execution timeout is 120 seconds per
process and can be changed with `--timeout`.

Each application directory in the destination retains a build manifest
and successful executables. Preserve these directories for a separate
run phase. That phase checks source and executable SHA-256 values and
uses no compilers. Each invocation replaces `results.json` and
`results.md`. A rejected build, timeout, mismatch, panic or bad fixture
answer fails the suite with status 1. Other cases still run. A build
rejection stops sampling that backend. Run the second phase even after
a rejection to measure the available binaries. The JSON retains the
compiler diagnostic and elapsed time to rejection. A failed link does
not contribute a successful build time.

## Measurements

* Each build starts with a fresh intermediate directory. Each frontend
  includes all application modules in dependency order. Lean uses
  `lean -c -Dcompiler.postponeCompile=false` with `-o` for local imports,
  followed by one `leanc -O3 -DNDEBUG` link of all generated C units.
  Sinter uses `lean -o` and then `sinterc compile-olean` with the public
  library oleans, local oleans, `--entry main --allow-partial --exe -o`.
  Recursive programs use executable partial bodies. These measurements
  make no claim about totality.
* The library closure comes from Lean's module import tables via
  `Imports.lean`, starting with `Init.Prelude`. Dependency discovery,
  hashing and file inspection are outside the timers. Installed public
  oleans can expose a signature without an implementation. The runner
  keeps compiler refusals visible, including missing library bodies.
* Build time spans the first frontend launch through link completion.
  Backend time starts from C or oleans. ELF bytes include the entire
  file. The Sinter ELF must satisfy both the ldd static check and readelf
  checks for absence of an interpreter, dynamic segment and dependencies.
* Both build and run order alternate. Every run receives a private copy
  of deterministic fixtures. Wall time starts before process creation
  and ends after wait4. It includes loader startup, disk IO, stdout
  redirection to a file and exit. Cold means a fresh process. OS page
  caches are left intact. The IQR is the difference between inclusive
  interpolated quartiles and is omitted with a single sample. S/L is
  the Sinter median divided by the Lean median.
* RSS is the largest observed process VmHWM in KiB across samples.
  The parent samples procfs about every millisecond, checking the
  executable name to exclude pre-exec Python memory. The last interval
  before exit may be missed. A missing measurement fails the run.
  The separate raw wait4 figure can include the Python parent. A pidfd
  wakes the driver on exit without waiting for another polling period.
* The first successful result must pass independent workload checks.
  Every measured process must return zero, match stdout and all declared
  file bytes exactly, and avoid panics. SHA-256 values for inputs, stdout
  and outputs are retained. Fixture creation, verification and hashing
  are outside runtime. No ratio is reported for a missing or failed side.

## Applications

The argument lists below also work directly with the executables in a
directory populated by `fixtures.make_inputs`. These are original Lean
implementations inspired by classic functional and Benchmarks Game tasks.

| Program | Arguments | Work and checks |
|---|---|---|
| jsonl_log_analytics | log.jsonl summary.csv | 50,000 flat JSON records, 29 services, UTC minute ranges, error basis points, mean and nearest-rank p50/p95/p99. Check all rows and FNV-1a. |
| huffman_lz_archiver | roundtrip mixed noise runs empty | 32 KiB blocks, 4 KiB LZ77 window, canonical Huffman symbols, CRC32. Reread the archives and restored files. Also accepts compress or decompress followed by source and destination. |
| dimacs_cdcl_lrat_cli | yes.cnf model no.cnf proof.lrat | Satisfiable and unsatisfiable pigeonhole instances. First-UIP learning, backjumping, model checks and a separate checker for addition-only LRAT using positive RUP hints. Use verify CNF PROOF to check an existing proof. |
| csv_relational_join | orders.csv customers.csv top.csv 40 | Parse quoted fields, filter 60,000 orders and 4,096 customers, inner hash join, aggregate and compare the top 40 groups against Python CSV results. |
| markdown_to_html_toc | manual.md manual.html | Two streaming passes over 20,000 lines. Check TOC anchors, heading IDs, nested lists, entities, emphasis and code. |
| pidigits_bignat_spigot | 3000 | Exact signed arbitrary-precision linear fractional transformations. Compare every digit and row boundary with a decimal Gauss-Legendre calculation. |
| fannkuch_redux_perm | 10 | All 3,628,800 permutations, alternating checksum 73196 and maximum 38 flips. |
| fasta_knucleotide | stream.fa 50000 | Write three records. Count 1, 2, 3, 4, 6 and 12-base windows in the 250,000-base third record. Check frequency leaders and totals against substring counts. |
| ir_pathology_linter | program.ir findings.json | 1,024 CFGs with nested loops and call cycles. Check 2,048 ordered findings for loop depth, code and recursion. |
| merkle_cas_pack | tree store | Walk 256 files, deduplicate, hash blob and tree records in Lean and verify 128 seeded lookups. Independently reconstruct all objects with hashlib and check fanout, sorted keys and pack offsets. |

The workloads target specific formats. Telemetry uses an unescaped flat
schema and a January 2025 epoch. CSV has one physical line per row.
Markdown covers the constructs exercised by the fixture. The archive
and pack formats are local to this suite. The linter uses dense block
numbers, one instruction per line and function-local pattern matching.
