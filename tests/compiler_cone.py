# SPDX-License-Identifier: AGPL-3.0-only
"""List local compiler dependencies in import order, with the entry last."""
import re
import sys
from pathlib import Path


def modules(root):
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        path = Path(*name.split("."))
        source = path.with_suffix(".lean").read_text(encoding="utf-8")
        for dep in re.findall(r"^(?:public )?import (Sinter[\w.]+)", source, re.M):
            yield from visit(dep)
        yield Path(".lake/build/lib/lean") / path.with_suffix(".olean")

    yield from visit(root)


if __name__ == "__main__":
    for module in modules(sys.argv[1]):
        print(module)
