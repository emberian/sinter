# SPDX-License-Identifier: AGPL-3.0-only
"""Input-scaled stateful workloads. Each file exports a single Nat → Nat bench.

Small independent reference computations live in mixed_reference.py.
The input size selects both the data and the amount of work.
"""

from pathlib import Path


def _case(name, family, n, expected, description):
    path = Path(__file__).with_name("mixed") / (name + ".lean")
    return {"source": path.read_text(encoding="utf-8"), "family": family,
            "n": n, "small": 17, "expected": expected, "description": description}


_ROWS = [
    ("sliding-distinct", "streaming", 2_400_000, 153,
     "Maintain exact distinct counts over a moving 257-element window."),
    ("stream-median", "streaming", 900_000, 1791,
     "Sum running medians using a two-level histogram."),
    ("interval-union", "intervals", 720_000, 78341,
     "Build and coalesce sorted half-open intervals, scoring covered length and groups."),
    ("order-book", "mutable-state", 820_000, 19781,
     "Match price-limited buys against a ladder of asks with partial fills."),
    ("calendar-overlap", "intervals", 3_000_000, 1324,
     "Sweep booking starts and stops and accumulate squared occupancy."),
    ("row-edit-distance", "dynamic-programming", 2900, 28,
     "Compute unit-cost edit distance with one overwritten row and a carried diagonal."),
    ("grid-path", "dynamic-programming", 63_000, 66130,
     "Trace minimum-energy vertical seams through an image with rolling row buffers."),
    ("histogram-area", "stack", 1_100_000, 3276,
     "Find the largest rectangle under a histogram using a monotone stack."),
    ("disjoint-sets", "graph", 610_000, 48,
     "Merge components by size and accumulate the sizes of newly joined components."),
    ("frontier-bfs", "graph", 650_000, 332,
     "Traverse a cyclic graph with generated shortcuts and accumulate weighted distances."),
    ("column-runs", "builders", 900_000, 4229,
     "Compress a categorical column then intersect its runs with an aggregate query."),
    ("tokenize-numbers", "parsing", 2_500_000, 36397,
     "Build and scan a decimal byte stream with variable token lengths and empty fields."),
    ("nested-comments", "parsing", 1_250_000, 1313,
     "Skip nested block comments while counting visible bytes and unfinished nesting."),
    ("path-normalize", "stack", 1_600_000, 340110,
     "Resolve tokenized absolute paths with parent components clamped at the root."),
    ("sparse-polynomial", "numerics", 2850, 32449,
     "Convolve sparse polynomials into a dense array and evaluate the resulting polynomial."),
    ("zipper-history", "persistent-state", 1_100_000, 723,
     "Edit tokens with a persistent zipper and undo snapshots, observing the cursor."),
]
CASES = {row[0]: _case(*row) for row in _ROWS}
