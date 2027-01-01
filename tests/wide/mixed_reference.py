#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Independent small-input checks for the mixed family.

Run with a directory of executables named by case id. These reference
algorithms favor direct definitions and can take quadratic time or space.
Keep them outside timed sections.
"""

from collections import deque
import heapq
from pathlib import Path
import re
import subprocess
import sys


def _draw(n, seed, multiplier=48271, increment=1):
    for _ in range(n):
        seed = (seed * multiplier + increment) % 2147483647
        yield seed


def _score(values, multiplier):
    result = 0
    for v in values:
        result = (result * multiplier + v) % 1000003
    return result


def reference(name, n):
    """Return the expected integer for a nonnegative small input."""
    if not 0 <= n <= 1024:
        raise ValueError("expected a small test input in 0..1024")

    if name == "sliding-distinct":
        xs = [v % 1021 for v in _draw(n, n + 3)]
        return sum(len(set(xs[max(i - 257, 0):i])) for i in range(1, n + 1))

    if name == "stream-median":
        xs = [v % 256 for v in _draw(n, n + 7, 16807)]
        return sum(sorted(xs[:i + 1])[i // 2] for i in range(n))

    if name == "interval-union":
        covered = set()
        start = 0
        for v in _draw(n, n + 11, increment=13):
            start += v % 67
            covered.update(range(start, start + 1 + v // 67 % 93))
        return 131 * len(covered) + sum(i - 1 not in covered for i in covered)

    if name == "order-book":
        asks = []
        cost = 0
        for v in _draw(n, n + 13, increment=17):
            price, qty = v % 64, 1 + v // 64 % 17
            if v // 1088 % 5 < 3:
                for _ in range(qty):
                    heapq.heappush(asks, price)
            else:
                for _ in range(2 * qty):
                    if not asks or asks[0] > price:
                        break
                    cost += heapq.heappop(asks) + 1
        return cost * 31 + len(asks)

    if name == "calendar-overlap":
        slots = [0] * (2003 + n // 13)
        for v in _draw(n, n + 23):
            first = v % (len(slots) - 91)
            for i in range(first, first + 1 + v // 991 % 90):
                slots[i] += 1
        return sum(k * k for k in slots)

    if name == "row-edit-distance":
        a = [v % 7 for v in _draw(n, n + 31, 16807, 5)]
        b = [v % 7 for v in _draw(n + 23, n + 101, 16807, 5)]
        table = [list(range(len(b) + 1))]
        for i, x in enumerate(a, start=1):
            line = [i]
            for j, y in enumerate(b, start=1):
                line.append(min(table[-1][j] + 1, line[-1] + 1,
                                table[-1][j - 1] + int(x != y)))
            table.append(line)
        return table[-1][-1]

    if name == "grid-path":
        costs = [0] * 97
        draws = _draw(n * 97, n + 41, increment=7)
        for _ in range(n):
            costs = [next(draws) % 256 + min(costs[max(0, j - 1):j + 2]) for j in range(97)]
        return min(costs) * 113 + costs[48]

    if name == "histogram-area":
        xs = [v % 1009 for v in _draw(n, n + 53, increment=17)]
        best = 0
        for i in range(n):
            h = xs[i]
            for j in range(i, n):
                h = min(h, xs[j])
                best = max(best, h * (j + 1 - i))
        return best

    if name == "disjoint-sets":
        count = 67 + n // 2
        groups = list(range(count))
        total = 0
        draws = _draw(n * 2, n + 61, increment=17)
        for x, y in zip(draws, draws):
            i, j = groups[x % count], groups[y % count]
            if i != j:
                groups = [j if v == i else v for v in groups]
                total += groups.count(j)
        return total

    if name == "frontier-bfs":
        if n == 0:
            return 0
        todo = deque([0])
        distance = {0: 0}
        while todo:
            v = todo.popleft()
            for k in (v + 1, v * 47 + 13, v * 131 + 97):
                w = k % n
                if w not in distance:
                    distance[w] = distance[v] + 1
                    todo.append(w)
        return sum(d * (k % 101 + 1) for k, d in distance.items())

    if name == "column-runs":
        values = []
        for v in _draw(n, n + 73, increment=7):
            values.extend([v % 16] * (v // 16 % 70 + 1))
        return sum(values[3 * n:29 * n])

    if name == "tokenize-numbers":
        text = "".join("0123456789,,,,"[v % 14] for v in _draw(n, n + 83, 16807, 11))
        return sum(int(s) % 1000003 for s in text.split(",") if s)

    if name == "nested-comments":
        parts = ["/*", "/*", "*/", "*/", "*/"]
        text = "".join(parts[v % 11] if v % 11 < len(parts) else chr(97 + v % 26)
                       for v in _draw(n, n + 89, 16807, 23))
        level = visible = 0
        # A close outside a comment is ordinary text. Its slash may
        # start a new delimiter, so only consume the first character.
        i = 0
        while i < len(text):
            token = re.match(r"/\*|\*/" if level else r"/\*", text[i:i + 2])
            if token:
                level += 1 if token.group() == "/*" else -1
                i += 2
            else:
                visible += int(level == 0)
                i += 1
        return visible * 131 + level

    if name == "path-normalize":
        path = []
        for v in _draw(n, n + 103, increment=11):
            if v % 8 >= 4:
                path.append(1 + v % 65521)
            elif v % 8 >= 2 and path:
                path.pop()
        return _score(path, 257)

    if name == "sparse-polynomial":
        x = n % 71 + 3
        def evaluate(seed):
            return sum(pow(x, v % 8192, 1000003) * (v // 8192 % 127 + 1)
                       for v in _draw(n, seed, increment=7))
        return evaluate(n + 107) * evaluate(n + 139) % 1000003

    if name == "zipper-history":
        history = []
        text = []
        cursor = score = 0
        for v in _draw(n, n + 127, increment=19):
            k = v % 10
            if k == 0:
                history.append((text.copy(), cursor))
            elif k == 1:
                if history:
                    text, cursor = history.pop()
            elif k < 4:
                cursor = max(0, cursor - 1)
            elif k < 6:
                cursor = min(len(text), cursor + 1)
            elif k == 6:
                del text[cursor:cursor + 1]
            else:
                text.insert(cursor, v % 257)
                cursor += 1
            if cursor:
                score += text[cursor - 1]
        return score + cursor * 11 + (len(text) - cursor) * 7

    raise KeyError(name)


if __name__ == "__main__":
    from mixed import CASES

    root = Path(sys.argv[1])
    sizes = [0, 1, 2, 17, 53, 256, 257, 258, 411, 911]
    for case, spec in CASES.items():
        for n in sizes:
            expected = reference(case, n)
            if n == spec["small"] and expected != spec["expected"]:
                raise ValueError(f"{case} has inconsistent smoke answer")
            got = subprocess.check_output([root / case, str(n)], timeout=15)
            if got != f"{expected}\n".encode():
                raise ValueError(f"{case} {n} returned {got!r}, expected {expected}")
        print(f"PASS {case} at {len(sizes)} input sizes")
