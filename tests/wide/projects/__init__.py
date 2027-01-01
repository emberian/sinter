# SPDX-License-Identifier: AGPL-3.0-only
"""Source pins for third-party Lean applications. No fetched code is imported here."""
import hashlib
import importlib
import re
from pathlib import Path


def path_for(case, unit):
    """Name a single source under the local mirror. Reject ambiguous paths."""
    repo, rev, root = case['repo'], case['rev'], case.get('root', '')
    if not re.fullmatch(r'[\w.-]+/[\w.-]+', repo) or not re.fullmatch('[0-9a-f]{40}', rev):
        raise ValueError(f'expected GitHub owner/project and full commit for {repo}')
    parts = '/'.join([repo, rev, *([root] if root else []), unit]).split('/')
    if any(not part or part in ('.','..') or '\\' in part for part in parts):
        raise ValueError(f'invalid path component in {parts}')
    return Path(*parts[:-1], parts[-1] + '.lean')


def validate(case):
    units = case['units']
    if (not units or len(set(units)) != len(units) or set(units) != set(case['digest'])
            or 'Work' in units):
        raise ValueError('expected distinct units and exactly one digest per source')
    for unit in units:
        path_for(case, unit)
        if not re.fullmatch('[0-9a-f]{64}', case['digest'][unit]):
            raise ValueError(f'invalid digest for {unit}')


def pins(case):
    return {str(path_for(case, u)): case['digest'][u] for u in case['units']}


def checked(file, expected):
    data = file.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f'changed source {file}')
    return data


CASES = {}
for family in ('data','puzzle','text'):
    suite = importlib.import_module(f'.{family}', __name__).CASES
    for name, case in suite.items():
        if name in CASES:
            raise ValueError(f'duplicate project case {name}')
        validate(case)
        CASES[name] = case
