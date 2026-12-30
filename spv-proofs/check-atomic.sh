#!/usr/bin/env bash
# Run from the Sinter root, with LeanSpv built with the same Lean version.
set -euo pipefail
: "${LEANSPV_LIB:?point LEANSPV_LIB to the .lake/build/lib/lean directory of LeanSpv}"
for kernel in sinter_tile_bin_count_alloc sinter_tile_fine_raster; do
  glslc -O --target-env=vulkan1.3 "shaders/$kernel.comp" -o "shaders/$kernel.spv"
  spirv-val --target-env vulkan1.3 "shaders/$kernel.spv"
done
lake build Sinter.Ui.ComputeRaster
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEANSPV_LIB"
lean spv-proofs/AtomicAllocation.lean
lean spv-proofs/AtomicShaders.lean
