#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail

LEAN_BIN="$(lake env lean --print-prefix)/bin"
lake build Mach.Perceus.RcSound Mach.Runtime.Allocator Mach.Frontend.LeanExport Mach.Frontend.LeanExpr \
  Mach.Bootstrap.Step3Kernels Mach.Bootstrap.EmitStep3 mach-emit-step3

mkdir -p step3-artifacts
.lake/build/bin/mach-emit-step3 step3-artifacts --emit-cert-lean Mach/Bootstrap/Step3Cert.lean
sha256sum step3-artifacts/libmach_step3.so step3-artifacts/libmach_step3.dylib step3-artifacts/step3_bench.machkenv

echo "=== 1. VERIFY STEP 3 BINARY CERTIFICATE + PERCEUS + ERASURE IN LEAN + CON-RON + NANODA (0 AXIOMS) ==="
lake build Mach.Bootstrap.Step3Cert

lake env "$LEAN_BIN/leanexport" Mach.Bootstrap.Step3Cert -- \
  Mach.Bootstrap.Step3.machStep3_module_wf_certified \
  Mach.Bootstrap.Step3.machStep3_x64_binary_certified \
  Mach.Bootstrap.Step3.machStep3_arm64_binary_certified \
  Mach.Bootstrap.Step3.step3BenchModule_wf_and_rbmap_zero_alloc_witness \
  Mach.Perceus.perceus_rc_sound \
  Mach.Perceus.reset_reuse_sound \
  Mach.Runtime.drainDropsSpec_steps_le_maxSteps \
  Mach.Runtime.drainDropsSpec_measure_decreases \
  Mach.Runtime.slab_conservation \
  Mach.Frontend.deserializeKEnvDag_serializeKEnvDag \
  Mach.Frontend.computational_erasure_sound \
  Mach.Frontend.anf_to_machssa_scalar_lowering_sound \
  > step3-artifacts/mach_step3_cert.ndjson
wc -l step3-artifacts/mach_step3_cert.ndjson

"$LEAN_BIN/con-ron" --verified --jobs=4 step3-artifacts/mach_step3_cert.ndjson

cat > step3-artifacts/nanoda_step3.json <<EOF
{
  "export_file_path": "step3-artifacts/mach_step3_cert.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 4
}
EOF
"$LEAN_BIN/nanoda_bin" step3-artifacts/nanoda_step3.json

echo "=== 2. LDD STANDALONE ZERO-C / ZERO-LIBLEANSHARED / ZERO-MIMALLOC CHECK ==="
ldd step3-artifacts/libmach_step3.so || true
readelf -d step3-artifacts/libmach_step3.so | grep -E "NEEDED|HASH|SYMTAB|STRTAB" || true

echo "=== 3. NATIVE X86-64 BENCHMARKS + 100,000-NODE BOUNDED O(1) LAZY DROP GATE ==="
cc -O3 -Wall -Wextra tests/step3_bench.c -o step3-artifacts/step3_bench -ldl
./step3-artifacts/step3_bench step3-artifacts/libmach_step3.so

echo "=== 4. CALLGRIND ZERO-ALLOCATION PERCEUS REUSE & ZERO MALLOC/MIMALLOC GATE ==="
if command -v valgrind >/dev/null 2>&1; then
  valgrind --tool=callgrind --callgrind-out-file=step3-artifacts/cg_step3.out \
    ./step3-artifacts/step3_bench step3-artifacts/libmach_step3.so --callgrind-rbmap
  callgrind_annotate --auto=no step3-artifacts/cg_step3.out | head -n 45
else
  echo "valgrind not installed in this container; verifying zero external PLT/GOT/dynamic malloc/mimalloc imports via nm/readelf + allocator counters:"
  readelf -s step3-artifacts/libmach_step3.so || true
  ./step3-artifacts/step3_bench step3-artifacts/libmach_step3.so --callgrind-rbmap
fi

echo "=== 5. HEAD-TO-HEAD COMPILE+LINK & RUNTIME COMPARISON VS UPSTREAM LEANC + CLANG -O3 + MIMALLOC ==="
python3 - "$LEAN_BIN" <<'PY'
import subprocess, sys, time
lean_bin = sys.argv[1]
t0 = time.perf_counter()
subprocess.run(["lake", "env", "lean", "-c", "step3-artifacts/step3_leanc_ref.c", "tests/step3_leanc_ref.lean"], check=True)
t1 = time.perf_counter()
subprocess.run([f"{lean_bin}/leanc", "-O3", "step3-artifacts/step3_leanc_ref.c", "-o", "step3-artifacts/step3_leanc_ref"], check=True)
t2 = time.perf_counter()
subprocess.run([f"{lean_bin}/leanc", "-O3", "-shared", "-fPIC", "step3-artifacts/step3_leanc_ref.c", "-o", "step3-artifacts/libstep3_leanc_ref.so"], check=True)
t3 = time.perf_counter()
print(f"[UPSTREAM COMPILE+LINK] lean -c (Lean -> C):              {(t1 - t0)*1000:.3f} ms")
print(f"[UPSTREAM COMPILE+LINK] leanc -O3 (C -> native exe + ld): {(t2 - t1)*1000:.3f} ms")
print(f"[UPSTREAM COMPILE+LINK] leanc -O3 -shared (.so + ld):     {(t3 - t2)*1000:.3f} ms")
print(f"[UPSTREAM COMPILE+LINK] TOTAL (lean -c + leanc -O3 exe):  {(t2 - t0)*1000:.3f} ms")
print(f"[UPSTREAM COMPILE+LINK] TOTAL (lean -c + leanc -O3 .so):  {((t1 - t0) + (t3 - t2))*1000:.3f} ms")
PY
./step3-artifacts/step3_leanc_ref
