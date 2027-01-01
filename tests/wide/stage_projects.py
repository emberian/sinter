#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""List, fetch or verify pinned source files. Never invokes a build system."""
import argparse
import hashlib
import sys
import urllib.parse
import urllib.request
from pathlib import Path

from projects import CASES, checked, pins


def fetch(file, url, expected):
    with urllib.request.urlopen(url, timeout=45) as response:
        data = response.read()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f'source hash mismatch at {url}')
    file.parent.mkdir(exist_ok=True, parents=True)
    with file.open('xb') as dest:
        dest.write(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--list', action='store_true')
    mode.add_argument('--fetch', type=Path)
    mode.add_argument('--verify', type=Path)
    args = parser.parse_args()
    files = {}
    for case in CASES.values():
        for path, expected in pins(case).items():
            if files.setdefault(path, expected) != expected:
                parser.error(f'conflicting digests for {path}')
    failed = 0
    for path, expected in sorted(files.items()):
        url = 'https://raw.githubusercontent.com/' + urllib.parse.quote(path)
        if args.list:
            print(expected, url)
            continue
        file = (args.fetch or args.verify) / path
        try:
            if args.fetch and not file.exists():
                fetch(file, url, expected)
            checked(file, expected)
        except (OSError, ValueError) as exc:
            print(f'{path} · {exc}', file=sys.stderr)
            failed += 1
    if not args.list:
        print(f'{len(files)-failed}/{len(files)} verified files · {len(CASES)} cases')
    if failed:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
