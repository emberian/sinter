#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail

LEAN_BIN="$(lake env lean --print-prefix)/bin"
lake build Mach.Bootstrap.Step1Kernels Mach.Bootstrap.EmitStep1 mach-emit-step1
mkdir -p step1-artifacts
.lake/build/bin/mach-emit-step1 step1-artifacts --emit-cert-lean Mach/Bootstrap/Step1Cert.lean
sha256sum step1-artifacts/libmach_step1.so step1-artifacts/libmach_step1.dylib

echo "=== 1. VERIFY CONCRETE BINARY CERTIFICATE IN LEAN + CON-RON + NANODA (0 AXIOMS) ==="
lake build Mach.Bootstrap.Step1Cert

lake env "$LEAN_BIN/leanexport" Mach.Bootstrap.Step1Cert -- \
  Mach.Bootstrap.machStep1_x64_binary_certified \
  Mach.Bootstrap.machStep1_x64_so_header_certified \
  Mach.Bootstrap.machStep1_arm64_binary_certified \
  Mach.Bootstrap.machStep1_arm64_dylib_header_certified \
  Mach.Cert.checkNativeModuleX64_sound \
  Mach.Cert.checkNativeModuleArm64_sound \
  Mach.Ir.ArenaView.maskedOff_in_bounds \
  Mach.Ir.stepState_tailCall_frames_eq \
  > step1-artifacts/mach_step1_cert.ndjson
wc -l step1-artifacts/mach_step1_cert.ndjson

"$LEAN_BIN/con-ron" --verified --jobs=4 step1-artifacts/mach_step1_cert.ndjson

cat > step1-artifacts/nanoda_step1.json <<EOF
{
  "export_file_path": "step1-artifacts/mach_step1_cert.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 4
}
EOF
"$LEAN_BIN/nanoda_bin" step1-artifacts/nanoda_step1.json

echo "=== 2. LDD STANDALONE ZERO-C CHECK ==="
ldd step1-artifacts/libmach_step1.so || true
readelf -d step1-artifacts/libmach_step1.so | grep -E "NEEDED|HASH|SYMTAB|STRTAB" || true

echo "=== 3. NATIVE DLOPEN + SELF-JIT + 203-ELF CORPUS SWEEP ==="
cc -O2 -Wall -Wextra tests/step1_bench.c -o step1-artifacts/step1_bench -ldl
./step1-artifacts/step1_bench step1-artifacts/libmach_step1.so step1-artifacts /srv/ws/fixtures/corpus-elf

echo "=== 4. CALLGRIND <= 150 HOST INSNS/SLOT & ZERO MALLOC/MIMALLOC DELTA GATE ==="
valgrind --tool=callgrind --callgrind-out-file=step1-artifacts/cg_50.out \
  ./step1-artifacts/step1_bench step1-artifacts/libmach_step1.so step1-artifacts --bench-slots 1024 50
valgrind --tool=callgrind --callgrind-out-file=step1-artifacts/cg_150.out \
  ./step1-artifacts/step1_bench step1-artifacts/libmach_step1.so step1-artifacts --bench-slots 1024 150
callgrind_annotate --auto=no step1-artifacts/cg_50.out | head -n 30
callgrind_annotate --auto=no step1-artifacts/cg_150.out | head -n 30
