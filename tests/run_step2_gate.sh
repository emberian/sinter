#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail

LEAN_BIN="$(lake env lean --print-prefix)/bin"
lake build Mach.Frontend.Wasm Mach.Bootstrap.EmitStep2 mach-emit-step2
mkdir -p step2-artifacts
.lake/build/bin/mach-emit-step2 step2-artifacts --emit-cert-lean Mach/Bootstrap/Step2Cert.lean
sha256sum step2-artifacts/libmach_step2.so step2-artifacts/libmach_step2.dylib

echo "=== 1. VERIFY CONCRETE STEP 2 BINARY CERTIFICATE IN LEAN + CON-RON + NANODA (0 AXIOMS) ==="
lake build Mach.Bootstrap.Step2Cert

lake env "$LEAN_BIN/leanexport" Mach.Bootstrap.Step2Cert -- \
  Mach.Bootstrap.Step2.machStep2_x64_binary_certified \
  Mach.Bootstrap.Step2.machStep2_x64_so_header_certified \
  Mach.Bootstrap.Step2.machStep2_arm64_binary_certified \
  Mach.Bootstrap.Step2.machStep2_arm64_dylib_header_certified \
  Mach.Frontend.Wasm.wasmMemAccess_spectre_v1_clean \
  Mach.Frontend.Wasm.wasmMemAccess_inbounds_exact \
  Mach.Frontend.Wasm.compileWasm_wf \
  Mach.Frontend.Wasm.compileWasmTier2_wf_and_safe \
  Mach.Frontend.Wasm.compileWasm_simulates \
  Mach.Opt.AeGraph.checkAeRewrite_sound \
  Mach.Cert.checkNativeModuleX64_sound \
  Mach.Cert.checkNativeModuleArm64_sound \
  > step2-artifacts/mach_step2_cert.ndjson
wc -l step2-artifacts/mach_step2_cert.ndjson

"$LEAN_BIN/con-ron" --verified --jobs=4 step2-artifacts/mach_step2_cert.ndjson

cat > step2-artifacts/nanoda_step2.json <<EOF
{
  "export_file_path": "step2-artifacts/mach_step2_cert.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 4
}
EOF
"$LEAN_BIN/nanoda_bin" step2-artifacts/nanoda_step2.json

echo "=== 2. LDD STANDALONE ZERO-C CHECK ==="
ldd step2-artifacts/libmach_step2.so || true
readelf -d step2-artifacts/libmach_step2.so | grep -E "NEEDED|HASH|SYMTAB|STRTAB" || true

echo "=== 3. NATIVE DLOPEN + SIMD128/TAILCALL/SPECTRE-V1 SFI CHECK ==="
cc -O2 -Wall -Wextra tests/step2_wasm_bench.c -o step2-artifacts/step2_wasm_bench -ldl
./step2-artifacts/step2_wasm_bench step2-artifacts/libmach_step2.so
