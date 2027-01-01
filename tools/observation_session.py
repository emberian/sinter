#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Compatibility entry point. Use lean --run tools/ObservationSession.lean MODULE."""
import os
from pathlib import Path
import sys

if __name__ == "__main__":
    os.execvp("lean", ["lean", "--run", str(Path(__file__).with_name("ObservationSession.lean")), *sys.argv[1:]])
