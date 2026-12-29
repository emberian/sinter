# Mach: Zero-C Verified Native Bootstrap & 1 kHz Multi-Vat Engine

`Mach` is a standalone, machine-checked native compiler and multi-vat capability engine verified against `ZellicX86` (x86-64) and `Arm` (`LNSym` AArch64), checked offline by `con-ron --verified` and `nanoda_bin` (`0` axioms), and emitting standalone host ELF64 `.so` and Mach-O64 `.dylib` binaries with zero C compiler, `libleanshared`, or `mimalloc` runtime dependencies.

## Architecture
- **Step 1 (`Mach/Ir`, `Mach/Backend`, `Mach/Cert`, `Mach/Object`)**: Flat `16 B`-per-op `ByteArray` slab CFG + block-parameter SSA IR (`MachSSA`) with linear memory/arena state tokens (`WireQty.one`), branchless power-of-two masked views, bounded-slack `ObservePt` side-tables, 2-pass x86-64 & AArch64 native emitters, total in-kernel binary certificate checker (`checkNativeModule`), and zero-C host ELF64 `ET_DYN` / Mach-O64 `MH_DYLIB` shared-object writers.
- **Step 2 (`Mach/Isa/FloatSimd`, `Mach/Frontend/Wasm`, `Mach/Opt/AeGraph`)**: Deterministic IEEE-754 `f32`/`f64` + `v128` SIMD (`SSE/AVX` & `NEON`), verified WebAssembly 2.0 (`wasm32` + `simd128` + `tail-call`) frontend, and dominator-scoped linear-token-respecting acyclic e-graph optimizer (`checkAeRewrite`).
- **Step 3 (`Mach/Perceus`, `Mach/Runtime/Allocator`, `Mach/Frontend/LeanExpr`)**: Constructor-level `ANF-Perceus` IR with proved `dup`/`drop` + `reset`/`reuse` in-place recycling, bounded-budget lazy drop queue + size-class slab allocator in `MachSSA`, and verified `Lean.Kernel.Expr` erasure frontend with proof-gated `@[csimp]`.
- **Step 4 (`Mach/Vat`, `Mach/Ui`, `host/`)**: 1 kHz multi-vat engine with linear-token `ShapeGuard` inline caches, cycle-free SoA document/scene arenas, `< 50 KB` micro-vats with 32-way COW counterfactual forking, `LeanSpv`-verified SPIR-V 1.6 `GLCompute` Wave32 UI rasterizer (with non-occludable trusted system-chrome proof), and `< 15 µs` bounded-slack cross-ISA (`x86-64 Linux ↔ ARM64 macOS`) live vat teleportation.

## License

AGPL-3.0
