# SPDX-License-Identifier: AGPL-3.0-only
"""Independent small-input reference values for tests/wide/upstream.py.

Run on a materialized manifest, e.g. python3 tests/wide/upstream_reference.py /tmp/upstream.json.
Avoid full sizes: these references use unbounded integers and ordinary Python containers.
"""
from functools import lru_cache
import argparse
import json
from pathlib import Path


def _unicode_sample(seed):
    alphabet = (0, 97, 127, 128, 233, 2047, 2048, 8364, 55295, 57344, 65535, 65536, 128512, 1114111)
    while True:
        seed = (1103515245 * seed + 12345) % (1 << 31)
        r = seed >> 16
        yield r, chr(alphabet[r % len(alphabet)]).encode()


def _lossy(data):
    # Lean groups a malformed leading byte with every following continuation byte.
    out = []
    while data:
        for k in range(1, min(4, len(data)) + 1):
            try:
                out.append(data[:k].decode())
                data = data[k:]
                break
            except UnicodeDecodeError:
                pass
        else:
            out.append("\ufffd")
            data = data[1:]
            while data and 128 <= data[0] < 192:
                data = data[1:]
    return "".join(out)


def _mixed(n):
    boundaries = bytes.fromhex("00 7f 80 8f 90 9f a0 bf c0 c1 c2 df e0 e1 ec ed ee ef f0 f1 f3 f4 f5 f7 f8 ff")
    stream = _unicode_sample(12345)
    for _ in range(n):
        data = bytearray()
        for _ in range(17):
            r, c = next(stream)
            if (r // 256) % 3 == 0:
                data.extend(c)
            elif (r // 256) % 3 == 1:
                data.extend(c[:(r // 1024) % len(c)])
            else:
                data.append(boundaries[(r // 1024) % len(boundaries)])
        yield _lossy(data)


@lru_cache(maxsize=None)
def _tree(depth, v):
    if depth == 0:
        return v
    return _tree(depth-1, v+1) + _tree(depth-1, max(0, v-1))


def reference(n=17):
    sample = _unicode_sample(12345)
    trie = ("", "h", "hello", "helloo", "hellooo", "helloooooo",
            "hella", "hellx", "hö", "hü", "hä", "💩")
    lazysum = 0
    byteorder = 0
    words = []
    state = 42
    mask = (1 << 64) - 1
    sorted_words = []
    q = n
    lookup = {}
    for i in range(n):
        lazysum = (17*lazysum + (i+2 if i%2 == 0 else i)) % 1000003
        a, b = i%256, (19*i)%256
        byteorder += (1 if a < b else 2 if a == b else 3) + min(a,b) + 7*max(a,b)
        state ^= state >> 12
        state ^= (state << 25) & mask
        state ^= state >> 27
        words.append((state * 0x2545f4914f6cdd1d) & mask)
        sorted_words.append(q)
        q = (1664525*q + 1013904223) & 0xffffffff
        lookup[(i*6180339)%10000019] = i*7
    wordio = 0
    for w in reversed(words):
        wordio = (31*wordio + w) & mask
    ordered = sum(lookup[(i*6180339)%10000019] for i in range(n))
    for k,v in sorted(lookup.items()):
        ordered = (19*ordered + k + v) % 1000000007
    sort = 0
    for v in sorted(sorted_words):
        sort = (31*sort + v) % 1000000007
    return {
        "up_sigma": n*(n-1)//2,
        "up_rbmap": sum(i+1 for i in range(0,n,10)),
        "up_hamt": sum(10*i + 3*(2 if i%2 else 10*i) +
                       7*(3 if i%2 or i < n//3 else 10*i) for i in range(n)),
        "up_matrix": 11*n,
        "up_vector": 10*n + 3*n*(n-1),
        "up_lazy": lazysum,
        "up_utf8push": 3 + 2*sum(len(next(sample)[1]) for _ in range(n)),
        "up_utf8loss": sum(11*len(s)+len(s.encode()) for s in _mixed(n)),
        "up_byteorder": byteorder,
        "up_trie": sum(1+len((trie[i%12]+str(i)).encode()) for i in range(n)),
        "up_wordio": wordio % 1000000007,
        "up_trees": sum(_tree(8+i%4, i%17) for i in range(n)),
        "up_transform": sum(496+i+33*(i%31) for i in range(n)),
        "up_interpreter": sum(abs(i-13) for i in range(n)),
        "up_ordered": ordered,
        "up_sort": sort,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    rows = json.loads(parser.parse_args().manifest.read_text())
    for name, expected in reference().items():
        row = rows[name]
        if row["small"] != 17 or row["expected"] != expected:
            raise SystemExit(f"{name} wrong small oracle, expected {expected}")
    print("PASS 16 independent upstream checks")
