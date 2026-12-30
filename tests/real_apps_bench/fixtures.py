# SPDX-License-Identifier: AGPL-3.0-only
"""All generation and independent checks run outside the measured interval."""
from collections import Counter, defaultdict
import csv
from decimal import Decimal, localcontext
import hashlib
import json
import struct
import zlib


def pseudo_bytes(n, seed):
    return hashlib.shake_256(str(seed).encode()).digest(n)


def pigeonholes(holes, birds):
    def var(b, h):
        return 1 + b * holes + h

    clauses = [[var(b, h) for h in range(holes)] for b in range(birds)]
    clauses += [[-var(b, h), -var(c, h)] for h in range(holes)
                for b in range(birds) for c in range(b)]
    header = f"c pigeonhole\np cnf {holes*birds} {len(clauses)}\n"
    return header + "".join(" ".join(map(str, row)) + " 0\n" for row in clauses)


def ir_function(i):
    # Outer loop 1..5, inner loop 2..3. Half the functions are recursive.
    target = (i // 8) * 8 + (i+1) % 8 if i % 16 < 8 else 0
    return f"""func f{i}
block 0 1
alloc tmp
block 1 2 6
append out
block 2 3 4
call f{target}
block 3 2
copy out
alloc kept
share kept
block 4 5
alloc scratch
use scratch
block 5 1
block 6
use out
end
"""


def make_inputs(name, root):
    if name == "jsonl_log_analytics":
        with (root / "log.jsonl").open("w") as f:
            for i in range(50000):
                t = i * 37
                ts = f"2025-01-{1+t//86400:02}T{t//3600%24:02}:{t//60%60:02}:{t%60:02}Z"
                row = dict(ts=ts, service=f"svc-{i*13%29:02}", ms=(i*i+7919*i+7) % 4096,
                           status=503 if i % 17 == 0 else 404 if i % 23 == 0 else 200)
                print(json.dumps(row, separators=(",", ":")), file=f)
        return ["log.jsonl", "summary.csv"], ["summary.csv"]
    if name == "huffman_lz_archiver":
        corpus = {"mixed": b"".join(b"one two one two\n"*9 + pseudo_bytes(41, i)
                                    for i in range(1024)),
                  "noise": pseudo_bytes(98317, 357), "runs": b"\xff"*66000, "empty": b""}
        for path, data in corpus.items():
            (root / path).write_bytes(data)
        return ["roundtrip", *corpus], [p+s for p in corpus for s in (".hlz", ".restored")]
    if name == "dimacs_cdcl_lrat_cli":
        (root / "yes.cnf").write_text(pigeonholes(6, 6))
        (root / "no.cnf").write_text(pigeonholes(5, 6))
        return ["yes.cnf", "model", "no.cnf", "proof.lrat"], ["model", "proof.lrat"]
    if name == "csv_relational_join":
        with (root / "customers.csv").open("w") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["id", "name", "region", "tier"])
            for i in range(4096):
                w.writerow([i, f'Agent, "{i}"', f"R,{i%31}", "trial" if i % 7 == 0 else "pro"])
        with (root / "orders.csv").open("w") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["order_id", "customer_id", "category", "cents", "state"])
            for i in range(60000):
                w.writerow([i, i*7919 % 4200, f'item"{i%19}', i*337 % 80000,
                            "void" if i % 11 == 0 else "paid"])
        return ["orders.csv", "customers.csv", "top.csv", "40"], ["top.csv"]
    if name == "markdown_to_html_toc":
        (root / "manual.md").write_text("".join(
            f"{'#'*(i%4+1)} Chapter {i}\nSee *notes* & [docs](https://example.org/{i})\n"
            "- list\n  - nested\n    - deeper\n\x60\x60\x60lean\na < b && b > c\n\x60\x60\x60\n"
            "Use \x60x<y\x60 here.\n" for i in range(2000)))
        return ["manual.md", "manual.html"], ["manual.html"]
    if name == "pidigits_bignat_spigot":
        return ["3000"], []
    if name == "fannkuch_redux_perm":
        return ["10"], []
    if name == "fasta_knucleotide":
        return ["stream.fa", "50000"], ["stream.fa"]
    if name == "ir_pathology_linter":
        (root / "program.ir").write_text("".join(map(ir_function, range(1024))))
        return ["program.ir", "findings.json"], ["findings.json"]
    if name == "merkle_cas_pack":
        for i in range(256):
            d = root / "tree" / f"dir{i%8}" / f"sub{i//8%4}"
            d.mkdir(parents=True, exist_ok=True)
            (d / f"file{i}").write_bytes(pseudo_bytes(1024+i*97 % 4096, i) if i % 9 else b"copy")
        return ["tree", "store"], ["store.pack", "store.idx"]
    raise KeyError(name)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_pack(d, stdout):
    objects = {}

    def walk(p):
        if p.is_dir():
            body = b"".join(q.name.encode()+b"\0"+walk(q) for q in sorted(p.iterdir()))
            kind = "tree"
        else:
            body, kind = p.read_bytes(), "blob"
        obj = f"{kind} {len(body)}\0".encode()+body
        key = hashlib.sha256(obj).digest()
        objects[key] = obj
        return key

    root = walk(d / "tree")
    pack = (d / "store.pack").read_bytes()
    idx = (d / "store.idx").read_bytes()
    require(stdout == f"{root.hex()} {len(objects)} {len(pack)}\n".encode(), "bad CAS root")
    require(pack.startswith(b"CAS1") and len(idx) == 1024+36*len(objects), "bad pack header")
    counts = Counter(k[0] for k in objects)
    total = 0
    for i in range(256):
        total += counts[i]
        require(struct.unpack_from(">I", idx, i*4)[0] == total, "incorrect fanout")
    for i, key in enumerate(sorted(objects)):
        k, off = struct.unpack_from(">32sI", idx, 1024+i*36)
        size, = struct.unpack_from(">I", pack, off)
        require(k == key and pack[off+4:off+4+size] == objects[key], "incorrect packed object")


def check_logs(d, stdout):
    hist = defaultdict(list)
    for line in (d / "log.jsonl").read_text().splitlines():
        e = json.loads(line)
        ts = e["ts"]
        minute = (int(ts[8:10])-1)*1440+int(ts[11:13])*60+int(ts[14:16])
        hist[e["service"]].append((e["ms"], minute, e["status"] >= 500))
    path = d / "summary.csv"
    rows = path.read_text().splitlines()[1:]
    require(len(rows) == len(hist), "missing service")
    for row, key in zip(rows, sorted(hist)):
        ms, minutes, errors = zip(*sorted(hist[key]))
        n = len(ms)
        stats = [n, max(minutes)-min(minutes)+1, sum(errors)*10000//n, sum(ms)//n]
        stats += [ms[(p*n+99)//100-1] for p in (50, 95, 99)]
        require(row == key+","+",".join(map(str, stats)), f"wrong histogram for {key}")
    h = 14695981039346656037
    for byte in path.read_bytes():
        h = ((h ^ byte) * 1099511628211) & (2**64-1)
    require(stdout == f"{h}\n".encode(), "wrong summary checksum")


def check_join(d):
    with (d / "customers.csv").open() as f:
        table = {x["id"]: x["region"] for x in csv.DictReader(f) if x["tier"] != "trial"}
    groups = defaultdict(list)
    with (d / "orders.csv").open() as f:
        for x in csv.DictReader(f):
            region = table.get(x["customer_id"])
            if region and x["state"] == "paid" and int(x["cents"]) >= 1000:
                groups[region, x["category"]].append(int(x["cents"]))
    expected = []
    for key in sorted(groups, key=lambda k: (-sum(groups[k]), k))[:40]:
        g = groups[key]
        expected.append(list(key)+list(map(str, [len(g), sum(g), sum(g)//len(g), max(g)])))
    with (d / "top.csv").open() as f:
        require(list(csv.reader(f))[1:] == expected, "top-K mismatch")


def check_pi(stdout):
    # Gauss-Legendre iteration, independent of the digit spigot.
    with localcontext() as ctx:
        ctx.prec = 3050
        a, b, t, p = Decimal(1), Decimal("0.5").sqrt(), Decimal("0.25"), 1
        for _ in range(13):
            x = (a+b)/2
            t -= p*(a-x)**2
            a, b, p = x, (a*b).sqrt(), 2*p
        digits = str((a+b)**2/(4*t)).replace(".", "")
    rows = "".join(f"{digits[i:i+10]}\t:{i+10}\n" for i in range(0, 3000, 10))
    require(stdout == rows.encode(), "incorrect pi digits or formatting")


def validate(name, d, stdout):
    if name == "jsonl_log_analytics":
        check_logs(d, stdout)
    elif name == "csv_relational_join":
        check_join(d)
    elif name == "merkle_cas_pack":
        check_pack(d, stdout)
    elif name == "pidigits_bignat_spigot":
        check_pi(stdout)
    elif name == "fannkuch_redux_perm":
        require(stdout == b"73196\nPfannkuchen(10) = 38\n", "incorrect fannkuch score")
    elif name == "huffman_lz_archiver":
        expected = ""
        for p in ("mixed", "noise", "runs", "empty"):
            data = (d / p).read_bytes()
            require((d / (p+".restored")).read_bytes() == data, "round trip failure")
            expected += f"{len(data)} {(d / (p+'.hlz')).stat().st_size} {zlib.crc32(data)}\n"
        require(stdout == expected.encode(), "CRC mismatch")
    elif name == "dimacs_cdcl_lrat_cli":
        model = set(map(int, (d / "model").read_text().split()[1:-1]))
        for line in (d / "yes.cnf").read_text().splitlines()[2:]:
            require(model.intersection(map(int, line.split()[:-1])), "unsatisfied clause")
        proof = (d / "proof.lrat").read_text().splitlines()
        require(len(proof) > 1 and proof[-1].split()[1] == "0", "missing empty clause")
        require(stdout.startswith(b"SAT 36\nUNSAT verified "), "solver status")
    elif name == "markdown_to_html_toc":
        html = (d / "manual.html").read_text()
        for needle in ('href="#section-', 'id="section-', '<em>notes</em>',
                       'a &lt; b &amp;&amp; b &gt; c', '<code>x&lt;y</code>', '<li>nested<ul>'):
            require(html.count(needle) == 2000, "missing HTML "+needle)
    elif name == "ir_pathology_linter":
        rows = json.loads((d / "findings.json").read_text())
        require(len(rows) == 2048, "wrong finding count")
        for i, r in enumerate(rows):
            code = ["quadratic-array-copy", "unshared-allocation"][i % 2]
            require(r["function"] == f"f{i//2}" and r["loopDepth"] == 2-i%2 and
                    r["code"] == code and r["recursive"] == (i//2 % 16 < 8), "bad finding")
    elif name == "fasta_knucleotide":
        seq = "".join((d / "stream.fa").read_text().split(">THREE random\n")[1].split()).upper()
        require(len(seq) == 250000, "wrong sequence length")
        for k, row in zip([1, 2, 3, 4, 6, 12], stdout.decode().splitlines(), strict=True):
            freq = Counter(seq[i:i+k] for i in range(len(seq)-k+1))
            best = min(freq, key=lambda word: (-freq[word], word))
            require(row.split()[:5] == [str(k), str(len(seq)-k+1), str(len(freq)),
                                        best, str(freq[best])], "wrong k-mer frequency")
