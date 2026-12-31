/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Jit.MetaAbiBridge

/-! Emission and refusal tests. No dummy addresses are executed. The Linux
    integration tests in tests/meta_jit exercise actual generated entries. -/
set_option autoImplicit false
namespace Sinter.Jit.MetaAbiBridge.Tests
open Lean.IR

private def ref : Arg := .var ⟨1⟩
private def value : Arg := .var ⟨2⟩

#guard refCall? `ST.Prim.mkRef #[.erased, .erased, value, .erased] == some ("ref.new", #[value])
#guard refCall? `ST.Prim.Ref.get #[.erased, .erased, ref, .erased] == some ("ref.get", #[ref])
#guard refCall? `ST.Prim.Ref.take #[.erased, .erased, ref, .erased] == some ("ref.take", #[ref])
#guard refCall? `ST.Prim.Ref.put #[.erased, .erased, ref, value, .erased] ==
  some ("ref.put", #[ref, value])
#guard refCall? `ST.Prim.Ref.swap #[.erased, .erased, ref, value, .erased] ==
  some ("ref.swap", #[ref, value])
#guard (refCall? `ST.Prim.Ref.put #[.erased, .erased, ref, value]).isNone

private def probe (e : Expr) (f : FunId := `probe) : Decl :=
  .fdecl f #[⟨⟨1⟩, false, .object⟩, ⟨⟨2⟩, false, .object⟩] .object
    (.vdecl ⟨3⟩ .object e (.ret (.var ⟨3⟩))) { maxVar := 3, maxJp := 0 }

private def dep := probe (.fap `probe #[ref, value]) `step
private def raw := probe (.fap `step #[ref, value])
private def boxed := probe (.fap `step._boxed #[ref, value])
private def mk := probe (.pap `step._boxed #[ref])
private def runtime : Runtime := #[("closure", 1), ("apply1", 2), ("apply4", 3), ("applyN", 4)]

private def link (d : Decl) (r b : UInt64) :=
  compile d #[(dep, r, b)] runtime (fun _ => 0) 5

-- The raw and owning targets must be selected independently. Compare images
-- under single-address substitutions to catch accidental ABI swaps.
#guard (link raw 10 20).isSome && link raw 10 20 != link raw 11 20 && link raw 10 20 == link raw 10 21
#guard (link boxed 10 20).isSome && link boxed 10 20 == link boxed 11 20 && link boxed 10 20 != link boxed 10 21
#guard (link mk 10 20).isSome && link mk 10 20 == link mk 11 20 && link mk 10 20 != link mk 10 21
#guard (link raw 0 0).isSome  -- linked group with a backwards call
#guard (link mk 0 0).isSome   -- RIP-relative owning entry in the same image
#guard (link raw 0 20).isNone
#guard (compile mk #[] runtime).isNone
#guard (compile mk #[(dep, 10, 20)] runtime).isNone  -- no arena to keep the code alive
#guard (link (probe (.pap `step #[ref, value])) 10 20).isNone

private def apply (n : Nat) :=
  compile (probe (.ap ⟨1⟩ (Array.replicate n value))) #[] runtime

#guard (apply 1).isSome && (apply 4).isSome && (apply 5).isSome && (apply 17).isSome
#guard (apply 0).isNone && (apply 257).isNone
#guard (compile raw #[] #[]).isNone
#guard (compile raw #[] #[] (fun s => if s == "l_step" then 7 else 0)).isSome
#guard (compile (probe (.fap `constant #[])) #[] #[] (fun _ => 7)).isNone
#guard (compile (probe (.fap `ambiguous #[.erased, value])) #[] #[] (fun _ => 7)).isNone

end Sinter.Jit.MetaAbiBridge.Tests
