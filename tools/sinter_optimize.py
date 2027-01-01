#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Compatibility entry point. Prefer lean --run tools/SinterOptimize.lean MODULE."""
import os
from pathlib import Path
import sys

if __name__ == "__main__":
    args = sys.argv[1:]
    lean = "lean"
    for i, token in enumerate(args):
        if token == "--lean" and i+1 < len(args):
            lean = args[i+1]
            del args[i:i+2]
            break
        if token.startswith("--lean="):
            lean = args.pop(i).split("=", 1)[1]
            break
    os.execvp(lean, [lean, "--run", str(Path(__file__).with_name("SinterOptimize.lean")), *args])
