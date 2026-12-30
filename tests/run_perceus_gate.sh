#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."

lake build Sinter.Perceus.RcSound Sinter.Runtime.AllocatorChecks \
  Sinter.Runtime.ArrayChecks Sinter.Runtime.RuntimeWf Sinter.Runtime.AllocatorProofs \
  Sinter.Cert.CheckNative sinterc
python3 tests/run_perceus_reuse.py
bash tests/run_cpr_defunc.sh
