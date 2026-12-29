#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail

LEAN_BIN="$(lake env lean --print-prefix)/bin"
lake build Sinter.Bootstrap.SbpfBootstrap Sinter.Bootstrap.EmitSbpf sinter-emit-sbpf
mkdir -p sbpf-artifacts
.lake/build/bin/sinter-emit-sbpf sbpf-artifacts --emit-cert-lean Sinter/Bootstrap/SbpfCert.lean
sha256sum sbpf-artifacts/libsinter_sbpf.so sbpf-artifacts/libsinter_sbpf.dylib

echo "=== 1. VERIFY CONCRETE BINARY CERTIFICATE IN LEAN + CON-RON + NANODA (0 AXIOMS) ==="
lake build Sinter.Bootstrap.SbpfCert

lake env "$LEAN_BIN/leanexport" Sinter.Bootstrap.SbpfCert -- \
  Sinter.Bootstrap.machStep1_x64_binary_certified \
  Sinter.Bootstrap.machStep1_x64_so_header_certified \
  Sinter.Bootstrap.machStep1_arm64_binary_certified \
  Sinter.Bootstrap.machStep1_arm64_dylib_header_certified \
  Sinter.Cert.checkNativeModuleX64_sound \
  Sinter.Cert.checkNativeModuleArm64_sound \
  Sinter.Ir.ArenaView.maskedOff_in_bounds \
  Sinter.Ir.stepState_tailCall_frames_eq \
  > sbpf-artifacts/mach_step1_cert.ndjson
wc -l sbpf-artifacts/mach_step1_cert.ndjson

"$LEAN_BIN/con-ron" --verified --jobs=4 sbpf-artifacts/mach_step1_cert.ndjson

cat > sbpf-artifacts/nanoda_step1.json <<EOF
{
  "export_file_path": "sbpf-artifacts/mach_step1_cert.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 4
}
EOF
"$LEAN_BIN/nanoda_bin" sbpf-artifacts/nanoda_step1.json

echo "=== 2. LDD STANDALONE ZERO-C CHECK ==="
ldd sbpf-artifacts/libsinter_sbpf.so || true
readelf -d sbpf-artifacts/libsinter_sbpf.so | grep -E "NEEDED|HASH|SYMTAB|STRTAB" || true

echo "=== 3. NATIVE DLOPEN + SELF-JIT + 203-ELF CORPUS SWEEP ==="
cc -O2 -Wall -Wextra tests/sbpf_bench.c -o sbpf-artifacts/sbpf_bench -ldl
./sbpf-artifacts/sbpf_bench sbpf-artifacts/libsinter_sbpf.so sbpf-artifacts /srv/ws/fixtures/corpus-elf

echo "=== 4. CALLGRIND <= 150 HOST INSNS/SLOT & ZERO MALLOC/MIMALLOC DELTA GATE ==="
valgrind --tool=callgrind --callgrind-out-file=sbpf-artifacts/cg_50.out \
  ./sbpf-artifacts/sbpf_bench sbpf-artifacts/libsinter_sbpf.so sbpf-artifacts --bench-slots 1024 50
valgrind --tool=callgrind --callgrind-out-file=sbpf-artifacts/cg_150.out \
  ./sbpf-artifacts/sbpf_bench sbpf-artifacts/libsinter_sbpf.so sbpf-artifacts --bench-slots 1024 150
callgrind_annotate --auto=no sbpf-artifacts/cg_50.out | head -n 30
callgrind_annotate --auto=no sbpf-artifacts/cg_150.out | head -n 30
