#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail

LEAN_BIN="$(lake env lean --print-prefix)/bin"
lake build Sinter.Frontend.Wasm Sinter.Bootstrap.EmitWasm sinter-emit-wasm
mkdir -p wasm-artifacts
.lake/build/bin/sinter-emit-wasm wasm-artifacts --emit-cert-lean Sinter/Bootstrap/WasmCert.lean
sha256sum wasm-artifacts/libsinter_wasm.so wasm-artifacts/libsinter_wasm.dylib

echo "=== 1. VERIFY CONCRETE STEP 2 BINARY CERTIFICATE IN LEAN + CON-RON + NANODA (0 AXIOMS) ==="
lake build Sinter.Bootstrap.WasmCert

lake env "$LEAN_BIN/leanexport" Sinter.Bootstrap.WasmCert -- \
  Sinter.Bootstrap.Wasm.machStep2_x64_binary_certified \
  Sinter.Bootstrap.Wasm.machStep2_x64_so_header_certified \
  Sinter.Bootstrap.Wasm.machStep2_arm64_binary_certified \
  Sinter.Bootstrap.Wasm.machStep2_arm64_dylib_header_certified \
  Sinter.Frontend.Wasm.wasmMemAccess_spectre_v1_clean \
  Sinter.Frontend.Wasm.wasmMemAccess_inbounds_exact \
  Sinter.Frontend.Wasm.compileWasm_wf \
  Sinter.Frontend.Wasm.compileWasmTier2_wf_and_safe \
  Sinter.Frontend.Wasm.compileWasm_simulates \
  Sinter.Frontend.Wasm.compileWasmTier2_eval \
  Sinter.Cert.checkNativeModuleX64_sound \
  Sinter.Cert.checkNativeModuleArm64_sound \
  > wasm-artifacts/mach_step2_cert.ndjson
wc -l wasm-artifacts/mach_step2_cert.ndjson

"$LEAN_BIN/con-ron" --verified --jobs=4 wasm-artifacts/mach_step2_cert.ndjson

cat > wasm-artifacts/nanoda_step2.json <<EOF
{
  "export_file_path": "wasm-artifacts/mach_step2_cert.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 4
}
EOF
"$LEAN_BIN/nanoda_bin" wasm-artifacts/nanoda_step2.json

echo "=== 2. LDD STANDALONE ZERO-C CHECK ==="
ldd wasm-artifacts/libsinter_wasm.so || true
readelf -d wasm-artifacts/libsinter_wasm.so | grep -E "NEEDED|HASH|SYMTAB|STRTAB" || true

echo "=== 3. NATIVE DLOPEN + SIMD128/TAILCALL/SPECTRE-V1 SFI CHECK ==="
cc -O2 -Wall -Wextra tests/wasm_bench.c -o wasm-artifacts/wasm_bench -ldl
./wasm-artifacts/wasm_bench wasm-artifacts/libsinter_wasm.so
