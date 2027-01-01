#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Materialize or verify the Lean source snapshots recorded in registry.jsonl."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import sys
import tarfile
import tempfile
import unicodedata
from zipfile import ZipFile, ZIP_DEFLATED, BadZipFile
from urllib.request import urlopen


def files(row):
    """Read regular Lean sources only, without unpacking archive paths or links."""
    url = f"https://codeload.github.com/{row['repo']}/tar.gz/{row['rev']}"
    with urlopen(url, timeout=45) as response:
        chunk = response.read(5*1024*1024)
    size = 0
    with tarfile.open(fileobj=io.BytesIO(chunk), mode='r:gz') as archive:
        for item in archive:
            path = PurePosixPath(item.name)
            if (not item.isreg() or item.size > 500000 or path.suffix != '.lean'
                    or len(path.parts) < 2 or path.is_absolute() or '\\' in item.name
                    or {'..','.git','.lake','vendor','node_modules','lakefile.lean'}.intersection(path.parts)):
                continue
            if size + item.size > 6*1024*1024:
                break
            blob = archive.extractfile(item).read()
            size += len(blob)
            yield Path(*path.parts[1:]), blob


def check(row, entries):
    hashes = {}
    size = 0
    for path, blob in entries:
        hashes[path.as_posix()] = hashlib.sha256(blob).hexdigest()
        size += len(blob)
    tree = hashlib.sha256(json.dumps(sorted(hashes.items())).encode()).hexdigest()
    if (tree,len(hashes),size) != (row['sha256'],row['files'],row['size']):
        raise ValueError('source manifest mismatch')


def materialize(row, dest, fetch):
    repo = row['repo']
    if not re.fullmatch(r'[\w.-]+/[\w.-]+',repo) or any(n in ('.','..') for n in repo.split('/')):
        raise ValueError('invalid repository')
    if not re.fullmatch('[0-9a-f]{40}',row['rev']):
        raise ValueError('invalid revision')
    folder = dest / repo
    if (folder/'LeanSources.zip').is_file():
        with ZipFile(folder/'LeanSources.zip') as z:
            check(row, ((PurePosixPath(k),z.read(k)) for k in z.namelist()))
        return
    if folder.exists() or not fetch:
        check(row, ((p.relative_to(folder),p.read_bytes()) for p in folder.rglob('*.lean')
                    if p.is_file() and not p.is_symlink()))
        return
    contents = list(files(row))
    check(row, contents)
    folder.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=folder.parent) as tmp:
        distinct = {unicodedata.normalize('NFC',str(p).casefold()) for p,_ in contents}
        if len(distinct) != len(contents):
            # Avoid losing one of two modules on case-insensitive filesystems.
            with ZipFile(Path(tmp)/'LeanSources.zip', 'x', compression=ZIP_DEFLATED) as z:
                for path, blob in contents:
                    z.writestr(path.as_posix(),blob)
        else:
            for path, blob in contents:
                out = Path(tmp) / path
                out.parent.mkdir(exist_ok=True,parents=True)
                with out.open('xb') as f:
                    f.write(blob)
        Path(tmp).rename(folder)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--fetch', action='store_true', help='fetch missing snapshots')
    parser.add_argument('--repo', action='append', help='owner/repository, repeatable')
    parser.add_argument('--jobs', type=int, choices=range(1,9), default=4)
    args = parser.parse_args()
    index = Path(__file__).with_name('registry.jsonl')
    rows = [r for r in map(json.loads,index.read_text().splitlines())
            if not args.repo or r['repo'] in args.repo]
    if args.repo and set(args.repo) != {r['repo'] for r in rows}:
        parser.error('unknown repository')
    failures = 0
    with ThreadPoolExecutor(args.jobs) as pool:
        jobs = [(r, pool.submit(materialize,r,args.directory,args.fetch)) for r in rows]
        for row, job in jobs:
            try:
                job.result()
            except (ValueError, OSError, tarfile.TarError, BadZipFile, EOFError) as exc:
                print(row['repo'], str(exc), file=sys.stderr, flush=True)
                failures += 1
    print(f'{len(rows)-failures}/{len(rows)} verified snapshots')
    if failures:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
