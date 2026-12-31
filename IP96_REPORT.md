# IP96 · Incremental Sinter builds in Lake

**Only L4YAML met the 50 ms link target.** Its fresh link took 41.09 ms and its resident rebuild took 23.89 ms. A caller edit with the full con-leche dependency graph took 7.85 s compared with 21.26 s for whole-program compilation. Editing the con-leche root itself cost 52.08 s because all the provider code had to be lowered again. Use whole-program compilation for those root edits.

The Lake implementation is in [deba14b](https://github.com/emberian/lean4-sinter/commit/deba14bfcadd2dd572e53c1b631709ad61496f79). Sinter commits `6f9593d` and `89476ec` add the benchmark, checked closed objects, parallel process validation and the Linux installer update. Lake uses the per-module path for eligible executables when all modules have suitable interfaces.

## Linux x86-64 results

All times are in milliseconds. The link column measures `link-mods` alone. Check both link and rebuild against 50 ms to distinguish a fast link from a fast edit. The rebuild columns include `compile-mod` for the edited module. These are CLI measurements. Lake launches fresh commands.

| Client edit | Worker | Samples | Compile | Link | Rebuild | Rebuild p95 | Whole |
|---|---|---:|---:|---:|---:|---:|---:|
| con-leche | Fresh | 4 | 16.44 | 7,829.69 | 7,846.91 | 8,091.44 | 21,258.42 |
| con-leche | Resident | 2 | 3.27 | 8,226.51 | 8,229.78 | 8,336.92 | 22,535.59 |
| lean4-parseit | Fresh | 20 | 14.51 | 179.24 | 194.01 | 220.97 | 591.97 |
| lean4-parseit | Resident | 20 | 1.69 | 176.31 | 177.99 | 195.59 | 636.04 |
| L4YAML | Fresh | 20 | 14.37 | 41.09 | 55.57 | 57.75 | 247.98 |
| L4YAML | Resident | 20 | 1.43 | 22.25 | 23.89 | 26.92 | 244.48 |

Preparing the reusable object once cost 48.23 s for con-leche, 788 ms for ParseIt and 270 ms for L4YAML in the fresh runs. The con-leche provider has 5,178 procedures in 52,397,908 bytes. The changed client is just 2,469 bytes. Every link still reads the provider, resolves reachable code, applies relocations and checks the final native image. The link dominates this workload. Keeping a worker alive helps most on small inputs.

| Root edit | Samples | Compile including imports | Link | Rebuild | Whole |
|---|---:|---:|---:|---:|---:|
| con-leche | 2 | 44,241.28 | 7,842.88 | 52,084.16 | 23,220.83 |
| lean4-parseit | 6 | 776.05 | 181.82 | 960.05 | 571.84 |
| L4YAML | 6 | 262.75 | 40.48 | 303.04 | 259.45 |

Zoo samples follow four warmups for clients and two for roots. Con-leche has no warmups. Its small samples show the magnitude and observed range only. The two measured con-leche root rebuilds took 53.50 and 50.67 seconds. With two or four samples the reported p95 is the maximum. The two con-leche worker modes ran on different hosts, so small differences between them cannot be attributed to residency.

## What an edit costs

The starting point was IP82 at `85362c6`. On the 2,670-file con-leche manifest, a fresh, verified `compile-olean` took **25.57 s** and 1,328,316 KiB peak RSS. It decoded 191,087 constants, demanded 7,414 and produced an 11,513,136-byte ELF. Its SHA-256 was `29582f7f583b99f204c9e100dea1de63721fa520498a072e62eb0a7fd855ae63`. It agreed with the stock native executable on 43 stdout and exit-status checks.

The IP82 interface carries function signatures and optional small unfoldings. Some erasures also need upstream inductive types and reductions. Direct compilation of `OleanCompare.olean` stopped at `ConLeche.Name.brecOn`. The Zoo driver stopped at `Nat.brecOn`. Across 20 timed attempts after two warmups, the median times to **refusal** were 23.49 and 14.40 ms. No executable came out of either attempt.

To measure successful rebuilds, `compile-mod --bundle` can now read the upstream oleans from a manifest, lower one exported entry with its dependencies and write a closed SINTMOD1 object. A consumer needs just the object header. An edit anywhere inside that provider invalidates the entire bundle. This is an explicit CLI option. Lake tries the ordinary per-module route, then uses its existing whole-program path when the interfaces are insufficient. These timings do not imply that all 2,670 inputs compiled independently.

* **Client edit** prepares the provider once. A one-module caller imports the unmodified project. For con-leche the caller delegates to `main`, changing the empty-argument exit status between 3 and 4. For the Zoo it calls `zooBench` at `n` or `n + 1`. Whole-program compilation reads the same original closure plus this caller.
* **Root edit** changes the last usage exit code directly in `OleanCompare.lean`, or the argument to `zooLoop` in the project's `Driver.lean`. In each sample `compile-mod` rebuilds the closed provider and `link-mods` links it. This measures how much work remains when the existing module needs its full environment.
* Timings start with two different, pre-elaborated oleans. They alternate by version. Run order follows a repeating whole-first, separate-first, separate-first, whole-first schedule. Both paths write a new executable. Columns are wall-clock medians. Rebuild is the median of the two times summed for each sample. p95 uses the nearest rank. Worker startup is included for fresh commands. Resident runs include the request and reply on one `batch --stdin` worker. Reference runs, output comparisons and reverse-order relinks are outside the timer.
* The whole-program command uses `--no-catalog --allow-partial --jobs 6 --fuel 2048 --exe --verify`. The machine is shared, so the measurements include scheduling noise. The Lake test below measures editing source through the build command, including elaboration.

## What Lake caches

Fork commit `deba14b` on `emberian/lean4-sinter-v4.37.1` adds the `sinter.o` module facet, available as `lake build +Name:sinter.o`. The facet writes `.lake/build/ir/Name.sinter.o` and its Lake trace. The type mapping is definitional. Each build hashes the worker once and tracks the module olean, present server and private companions, toolchain, platform and transitive objects. Dependencies are conservative. A changed provider can invalidate consumers even when its external signature stays the same. Jobs share the dependency graph and discard repeated dependency logs. The temporary sidecar is unnecessary because the object contains the same header.

An eligible static Linux x86-64 executable tries `link-mods --entry main` after the executable trace misses. A failed module or link routes to `compile-olean`. A second refusal preserves the normal C build. Shared libraries use the existing whole-program library handling. Interpreter support, backend opt-out and unsupported flags retain the prior selection rules. Separate temporary paths prevent a failed link from publishing a partial result. A successful fallback also has a cacheable trace.

The installer builds `Data`, `Module`, `Executable` and `Run` in dependency order against a private Lake import tree. It replaces the matching archive members without modifying stock Lean. The fork tests cover a cache hit, explicit facet lookup, a changed main, worker replacement, refused compilation, refused linking and fallback reuse. The combined installation included the startup changes in `c4b485d` and its follow-up `1702e5b`.

In a three-module project using the published installer and fork at `1702e5b`, Base multiplied its input by 3, Middle added 7, and Main returned the result as an exit status. Eight source edits alternated inputs 9 and 10. Both imported objects kept their timestamps. The median source-to-executable time was **361.77 ms**, including Lake startup and Lean elaboration. Every Lake executable matched the direct link byte for byte. The separately linked ELF was 26,331 bytes and the whole-program ELF was 23,432 bytes. All runs returned the expected 34 or 37. Changing Base to multiply by 4 relinked the unchanged Main and returned 47.

A recursive replacement for Main triggered the ordinary whole-program fallback, returned 33 and passed a subsequent `--no-build`. Replaying Lake's exact arguments produced the same 24,424-byte executable. Using relative input paths for the manual build had changed the size of the debug information and the ELF hash. Debug paths matter for byte comparisons.

For the two Zoo source projects I generated Lake targets for the upstream library, Subject, Driver and the executable. With the `c4b485d` installation, a clean build and three subsequent Driver edits all selected `compile-olean` automatically. The median edit took **1,011.85 ms for ParseIt** and **1,646.21 ms for L4YAML**, including elaboration. Each build matched the stock executable at 0, 31, 6,000 and 12,000 iterations. Both final `--no-build` checks succeeded.

## Parity and validation

* The two Zoo revisions were `fgdorais/lean4-parseit@2a82a7870d698043364dfaa83c5ccc0fdee7505a` and `nasa-jpl/L4YAML@d5cf364dd623863b4c4ccae06bb6753e2c12df72`. The former includes four upstream support modules and the latter three. Each also includes the selected subject and driver. The closures had 808 and 2,489 oleans respectively. For both edits, both compilers matched the stock native checksums and exit statuses at 0, 1, 31, 256, 6,000 and 12,000 iterations, with the reference input shifted by the edit.
* GNU `strip --strip-all` moved the load address of `.text` from `0x4000b0` to `0x400120` on these Sinter ELFs. Reprocessing working files reproduced the crashes and the exact hashes from the original Zoo harness. `tests/community_zoo.py` now measures stripped size on a temporary copy and hashes and executes the compiler output. The original Zoo benchmark then passed with checksums 561982 and 278789. The stripped size remains a size measurement only.
* The con-leche cases cover both input directories as groups and 19 modules individually in each, two alternative modes and a missing module. Both edits add an empty-argument test. The fresh client run uses the pre-existing fixture set. The con-leche root and resident runs use 19 freshly elaborated modules and aliases on a second runner with the same source project. Comparisons include stdout and exit status. Diagnostic text on stderr is outside the comparison.
* Link order did not change the output bytes. Both edit versions have distinct hashes. Repeated builds of the same version were stable in each timing run. Separate linking and whole-program compilation produced different ELF bytes. They choose different code layouts, procedure sets and metadata. The parity claim is limited to the checks above.
* A closed object reader now decodes byte ranges directly to avoid expanding all text and evidence into byte lists. The original codec round-tripped both new Zoo objects byte for byte. The two objects contain 1,403,514 and 59,900 bytes. The parallel process checker is proved equal to the original `Image.native` decision. On the same con-leche object and a caller incrementing the returned status, the initial 131.66 s link fell to 10.09 s with both improvements. Peak RSS went from 2,397,572 to 885,924 KiB. Both 12,868,066-byte outputs had SHA-256 `f7c2abf6c4623b1dd13a37dcfa010273115284fab6425216a520d6f85c1bdf3c`.
* `tests/run_module_objects.sh` exercises object permutation, native replay, corruption, stale summaries, dependency replacement, missing and duplicate symbols, ABI and ISA mismatches, and malformed bundle arguments. The existing link certificate still requires native acceptance, ELF checks, launch and procedure bounds and exact relocation displacements. No stage contract changed in this work.

## Build provenance

I used Linux runners with the Lean 4.37.1 release at `6be762c4573d467cf3159beda61a8e74cc269a36`. The fresh con-leche client series used the IP96 object changes over `d5387e1` (compiler SHA-256 `95eb1dbda4b544694e5908ef7427916253a32d4791595b2dc9a5d3c99116a6a5`). The remaining paired series used the same object changes over `d5a60a5` (compiler `317293d9ede2a5ec0f692bc3f1243a2b827d42e64594e1fa81bbd6b9673cd30c`). This isolated the measurements from concurrent edits. The unmodified con-leche entry olean was identical on both runners, with SHA-256 `99834ec9f5543347a02cdb14144c1814d81d5a9bbfedec3456d009cf8b93ee47`. A later argument guard also prevents overwriting the manifest.

The published Sinter code at `89476ec` built all 704 jobs for the CLI, checker and installed providers, including concurrent backend updates. The resulting compiler SHA-256 was `cff7ed7ceb58772edb8a920318faed2f0cb1f479ba5a1dfad3a656f9dcaa084f`. The environment audit of the two object modules and CLI covered 68,776 declarations across 221 modules with zero P0 findings. The final build peaked at 2,208,600 KiB. The combined install took 81.56 s and peaked at 1,541,668 KiB. Fresh kernel replay, the Lake Sinter tests including native plugins, and the real object reuse and fallback checks passed. No measured process exceeded 3 GB. The hygiene check found zero matches in the Sinter tree, the changed fork files and these commit messages. The fork as a whole had 69 matching files both before and after the Lake change. I left those inherited files alone.

## Reproduction

Run on Linux x86-64 with Lean 4.37.1. `CON` contains the con-leche checkout, `leche/imports` ending in `OleanCompare.olean`, `leche/leanc` and the `oleans` and `alias` fixtures. `ZOO` contains the two upstream checkouts. Use absolute paths. The script prints individual samples, hashes, sizes, peak child RSS and summary statistics.

```sh
lake build sinterc sinter-check-env
compiler=$PWD/.lake/build/bin/sinterc
bash tests/run_module_objects.sh "$compiler"
LEAN_PATH=.lake/build/lib/lean .lake/build/bin/sinter-check-env Sinter.Object.ModuleObject Sinter.Object.ThinLink Sinter.Cli
python3 tests/community_zoo.py --sources "$ZOO" --output "$OUT" --scale 1 --runs 2 lean4-parseit L4YAML
for case in lean4-parseit L4YAML; do
  dir="$OUT/$case"
  python3 tests/bench_incremental.py "$compiler" zoo "$dir"
  python3 tests/bench_incremental.py "$compiler" zoo "$dir" --resident
  python3 tests/bench_incremental.py "$compiler" zoo "$dir" --edit-root "$dir/Driver.lean" --samples 6 --warmups 2
done
python3 tests/bench_incremental.py "$compiler" con "$CON/leche/imports" --fixtures "$CON" --samples 4 --warmups 0
python3 tests/bench_incremental.py "$compiler" con "$CON/leche/imports" --fixtures "$CON" --samples 2 --warmups 0 --resident
python3 tests/bench_incremental.py "$compiler" con "$CON/leche/imports" --fixtures "$CON" --samples 2 --warmups 0 --edit-root "$CON/con-leche/OleanCompare.lean"
```
