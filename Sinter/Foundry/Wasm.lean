/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.FoundryBench
import Sinter.Backend.WasmEmit

/-! Freestanding word ABI. Omit the allocator's default linear memory
and prove that neither function needs it. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Sinter.Foundry
open Ir Backend Frontend.Wasm

def wasm (f : SinterFunc) : Option WasmModule := do
  let w ← WasmEmit.emitWasmModule (single f) [(f.name,0)]
  return {w with memories := [], datas := [], exports := [⟨f.name,0,0⟩]}

end Sinter.Foundry
