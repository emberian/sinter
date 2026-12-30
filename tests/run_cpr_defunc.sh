#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux, after building sinterc. Slab operations are implemented in Lean.
set -euo pipefail
cd "$(dirname "$0")/.."
lake env lean --run tests/CprDefunc.lean
