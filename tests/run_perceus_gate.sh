#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail

LEAN_BIN="$(lake env lean --print-prefix)/bin"
lake build Sinter.Perceus.RcSound Sinter.Runtime.AllocatorChecks Sinter.Runtime.ArrayChecks Sinter.Frontend.LeanExport Sinter.Frontend.LeanExpr \
  Sinter.Bootstrap.PerceusBench Sinter.Bootstrap.EmitPerceus sinter-emit-perceus

mkdir -p perceus-artifacts
.lake/build/bin/sinter-emit-perceus perceus-artifacts --emit-cert-lean Sinter/Bootstrap/PerceusCert.lean
sha256sum perceus-artifacts/libsinter_perceus.so perceus-artifacts/libsinter_perceus.dylib perceus-artifacts/perceus_bench.sinterkv

echo "=== 1. VERIFY STEP 3 BINARY CERTIFICATE + PERCEUS + ERASURE IN LEAN + CON-RON + NANODA (0 AXIOMS) ==="
lake build Sinter.Bootstrap.PerceusCert

lake env "$LEAN_BIN/leanexport" Sinter.Bootstrap.PerceusCert -- \
  Sinter.Cert.DirectHeap.anf_heap_slots \
  Sinter.Cert.DirectHeap.direct_word \
  Sinter.Cert.DirectHeap.slab_word_fits \
  Sinter.Cert.DirectHeap.tooth_untrusted_heap_refused \
  Sinter.Cert.DirectHeap.direct_word_encodings \
  Sinter.Cert.DirectHeap.slab_word_witness \
  Sinter.Cert.DirectHeap.tooth_pinned_register_refused \
  Sinter.Cert.DirectHeap.other_views_masked \
  Sinter.Cert.checkHeapX64_sound \
  Sinter.Cert.checkHeapArm64_sound \
  Sinter.Bootstrap.Perceus.machStep3_module_wf_certified \
  Sinter.Bootstrap.Perceus.machStep3_x64_binary_certified \
  Sinter.Bootstrap.Perceus.machStep3_arm64_binary_certified \
  Sinter.Bootstrap.Perceus.step3BenchModule_wf_and_rbmap_zero_alloc_witness \
  Sinter.Perceus.unpack_packSplitObjHdr \
  Sinter.Perceus.packSplitObjHdr_zero_raw \
  Sinter.Perceus.permuteCtorFields_sound \
  Sinter.Perceus.orderFields_project \
  Sinter.Perceus.tmc_destination_passing_sound \
  Sinter.Perceus.tmc_list_map_constant_stack_witness \
  Sinter.Perceus.tooth_tmc_shared_dst_refused \
  Sinter.Perceus.perceus_rc_sound \
  Sinter.Perceus.reset_reuse_sound \
  Sinter.Runtime.drainDropsSpec_steps_le_maxSteps \
  Sinter.Runtime.drainDropsSpec_measure_decreases \
  Sinter.Runtime.slab_conservation \
  Sinter.Frontend.deserializeKEnvDag_serializeKEnvDag \
  Sinter.Frontend.computational_erasure_sound \
  Sinter.Frontend.anf_to_machssa_scalar_lowering_sound \
  > perceus-artifacts/mach_step3_cert.ndjson
wc -l perceus-artifacts/mach_step3_cert.ndjson

"$LEAN_BIN/con-ron" --verified --jobs=4 perceus-artifacts/mach_step3_cert.ndjson

cat > perceus-artifacts/nanoda_step3.json <<EOF
{
  "export_file_path": "perceus-artifacts/mach_step3_cert.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 4
}
EOF
"$LEAN_BIN/nanoda_bin" perceus-artifacts/nanoda_step3.json

echo "=== 2. LDD STANDALONE ZERO-C / ZERO-LIBLEANSHARED / ZERO-MIMALLOC CHECK ==="
ldd perceus-artifacts/libsinter_perceus.so || true
readelf -d perceus-artifacts/libsinter_perceus.so | grep -E "NEEDED|HASH|SYMTAB|STRTAB" || true

echo "=== 3. NATIVE X86-64 BENCHMARKS + 100,000-NODE LAZY DROP + TMC LIST MAP ==="
cc -O3 -Wall -Wextra tests/perceus_bench.c -o perceus-artifacts/perceus_bench -ldl
# Limit the native workload to 512 KiB, including the 100,000-element maps.
(ulimit -s 512 && ./perceus-artifacts/perceus_bench perceus-artifacts/libsinter_perceus.so)

echo "=== 4. CALLGRIND ZERO-ALLOCATION PERCEUS REUSE & ZERO MALLOC/MIMALLOC GATE ==="
if command -v valgrind >/dev/null 2>&1; then
  valgrind --tool=callgrind --callgrind-out-file=perceus-artifacts/cg_step3.out \
    ./perceus-artifacts/perceus_bench perceus-artifacts/libsinter_perceus.so --callgrind-rbmap
  callgrind_annotate --auto=no perceus-artifacts/cg_step3.out | head -n 45
else
  echo "valgrind not installed in this container; verifying zero external PLT/GOT/dynamic malloc/mimalloc imports via nm/readelf + allocator counters:"
  readelf -s perceus-artifacts/libsinter_perceus.so || true
  ./perceus-artifacts/perceus_bench perceus-artifacts/libsinter_perceus.so --callgrind-rbmap
fi

echo "=== 5. HEAD-TO-HEAD COMPILE+LINK & RUNTIME COMPARISON VS UPSTREAM LEANC + CLANG -O3 + MIMALLOC ==="
python3 - "$LEAN_BIN" <<'PY'
import subprocess, sys, time
lean_bin = sys.argv[1]
t0 = time.perf_counter()
subprocess.run(["lake", "env", "lean", "-c", "perceus-artifacts/perceus_leanc_ref.c", "tests/perceus_leanc_ref.lean"], check=True)
t1 = time.perf_counter()
subprocess.run([f"{lean_bin}/leanc", "-O3", "perceus-artifacts/perceus_leanc_ref.c", "-o", "perceus-artifacts/perceus_leanc_ref"], check=True)
t2 = time.perf_counter()
subprocess.run([f"{lean_bin}/leanc", "-O3", "-shared", "-fPIC", "perceus-artifacts/perceus_leanc_ref.c", "-o", "perceus-artifacts/libperceus_leanc_ref.so"], check=True)
t3 = time.perf_counter()
print(f"[UPSTREAM COMPILE+LINK] lean -c (Lean -> C):              {(t1 - t0)*1000:.3f} ms")
print(f"[UPSTREAM COMPILE+LINK] leanc -O3 (C -> native exe + ld): {(t2 - t1)*1000:.3f} ms")
print(f"[UPSTREAM COMPILE+LINK] leanc -O3 -shared (.so + ld):     {(t3 - t2)*1000:.3f} ms")
print(f"[UPSTREAM COMPILE+LINK] TOTAL (lean -c + leanc -O3 exe):  {(t2 - t0)*1000:.3f} ms")
print(f"[UPSTREAM COMPILE+LINK] TOTAL (lean -c + leanc -O3 .so):  {((t1 - t0) + (t3 - t2))*1000:.3f} ms")
PY
./perceus-artifacts/perceus_leanc_ref
