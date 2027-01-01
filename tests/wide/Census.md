# Testing Sinter on external Lean code

The [registry](registry.jsonl) pins 2,451 GitHub repositories. Of these,
757 have a generated client for a public definition. Every client is available
for debugging, compiler development and regression testing. A client with a
failure stays in the registry.

## Run the generated clients

On Linux x86-64, build `sinterc` with Lean 4.37.1. The runner needs Python
3.10+, Bubblewrap, util-linux (`prlimit`), working unprivileged namespaces
and a merged `/usr` filesystem. From the repository root, list the available
definitions, stage the original modules and compare native results.

```sh
python3 tests/wide/census.py
python3 tests/wide/census.py --fetch --sources .lake/survey-src --output .lake/survey-stage
lake env python3 tests/wide/census.py --sources .lake/survey-src --run --output .lake/survey --jobs 3
```

Add `--repo owner/project` to select a specific client. The option is
repeatable. For example, a single command can fetch and run the UTF-16 case.

```sh
lake env python3 tests/wide/census.py --fetch --sources .lake/survey-src \
  --repo abreheret/lzstring-lean --run --output .lake/survey-one
```

Each invocation writes `results.jsonl` under the specified output. Failures
give a nonzero exit after all selected clients have been attempted. Compare
`stock.answers` and `sinter.answers` to the recorded `reference` at input
counts 0, 1, 3, 7, 17 and 31, respectively. The ledger separates source,
compiler, execution, reference and output errors. Treat a stock panic as an
input or oracle problem even if a number is printed.

Each program runs in its own disposable directory. The sandbox exposes the
selected source file, the Lean toolchain, the compiler and system tools.
It has no network access. External builds can execute elaborators. Review
inputs and run on an isolated worker. No package scripts or prebuilt project
modules are needed. The [worker](probe.py) builds the subject and generated
client once, links stock Lean with `leanc -O3 -DNDEBUG` and the shared Lean
runtime, then runs ordinary Sinter with `--allow-partial --verify`. A
[small stock launcher](probe.c) calls only the generated function. The
subject can define its own main. Use [the performance packs](README.md) for
paired timing. The short generated runs test observable values and exercise
the compiler. Their start-up costs and shared driver are poor estimates
of whole-application speed.

## Reconstruct the source collection

```sh
python3 tests/wide/harvest.py .lake/lean-sources --fetch
python3 tests/wide/harvest.py .lake/lean-sources
```

[Harvest](harvest.py) needs only Python. It does not build or import upstream
code. It verifies a digest of the sorted relative names and individual file
hashes, the file count and the sum of source bytes before installing a missing
snapshot. It also verifies existing snapshots. On a conflict, use a fresh
directory or investigate the local files. Names that collide on a
case-insensitive filesystem are preserved in `LeanSources.zip`.

The initial inventory combined [Reservoir's index](https://github.com/leanprover/reservoir-index/tree/2706c4e02f48b232463cba84fca2e26e00942d21)
with public GitHub Lean projects found by topic. The unit of coverage is a
distinct repository, with the revision recorded in `rev`. Two repositories
can contain the same code. Snapshot totals cover 227,922 Lean files. These
are bounded source selections. They omit package manifests, vendor/build
directories and files over 500,000 bytes. The collector reads at most 5 MiB
of compressed archive and 6 MiB of accepted source per repository. Projects
needing extra dependencies may have no standalone module here. The license
field records discovery metadata, sometimes unknown. Consult the original
project for its terms. Only pins, hashes and generated clients are stored
in this checkout.

## How the functions were selected

The first pass ranked independent files by the presence of executable
definitions and common argument types, prioritized first choices across
repositories, and skipped repeated file digests. It tried up to three
module candidates per repository. The `units` list records attempted paths
and SHA-256 hashes. There were 1,651 attempts in 1,219 repositories.
The active `unit` is staged byte for byte as `Subject.lean`, in isolation
from sibling modules. For an existing trusted module, inspect the same
candidate generator with

```sh
lake env lean --run tests/wide/Discover.lean MyModule 4
```

[Discover](Discover.lean) reads serialized declarations, identifies public
definitions with supported signatures and synthesizes input builders and
result observations. It can supply common instances and callbacks. It
rejects unhandled signatures and direct partial or unsafe definitions.
This cannot establish the semantic preconditions of an arbitrary function.
The first client with a nonconstant six-count Lean reference was kept.
The generator freezes the call, checksum and target in the registry before
the Sinter comparison. A changing checksum alone does not imply that the
target result varies, or that the compiler retained a particular call.

## Open failures on the first native census

On x86-64 with Lean 4.37.1, the compiler containing a648fae and 3500e94
matched 742 clients at all six counts. The table tracks the other 15.
Keep them in the replay as their supporting paths change. Use the
`--repo` selector above to reproduce any individual result. In particular,
the generated inputs do not always satisfy an application's preconditions.

| Programs | Status | Where to investigate |
|---:|---|---|
| 3 | Unregistered `Float.scaleB` | Julian/Melpomene, jgetzel/lua-lean, leanprover/sos |
| 3 | Unregistered `String.Pos.set` | dak2/lydite, lean-utils/lean-files, oOo0oOo/LeanRPC |
| 5 | Other unsupported externals | `Float.frExp`, `Float.atan2`, `Float.pow`, `Float.log`, `Int64.add` |
| 1 | Native trap | WorldTreeNetwork/homoiconic, first nonempty input |
| 1 | Bit-sensitive floating-point disagreement | LakoreAI/unsolvedmath-opg-36311, first different checksum at 3 iterations |
| 1 | Stock panic | mdr/aoc-2024, generated arguments reach an invalid decimal conversion |
| 1 | Resource stop | paulbutcher/lean-markdown, guarded process reached the sampled memory limit |

The project count is broader than the number of distinct algorithms.
The 757 probes have different source file hashes and 566 distinct vectors
of six reference answers. These numbers describe the scope of the
differential checks. Do not infer whole-package compatibility from them.
