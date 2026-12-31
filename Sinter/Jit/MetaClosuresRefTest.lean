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

private def signature (n : Nat) : Array Param :=
  (Array.range n).map fun i => ⟨⟨i+1⟩, false, .uint64⟩

private def scalar (n : Nat) :=
  compile (.fdecl `test (signature n) .uint64 (.ret (.var ⟨1⟩))
    { maxVar := n, maxJp := 0 }) #[] #[("box64", 1), ("decRefCold", 2)]

#guard (scalar 0).isNone && (scalar 17).isNone
#guard (Array.range 16).all fun i => (scalar (i+1)).isSome

-- A nullary declaration can initialize a cached value. Its consumers must
-- still resolve a constant, never call a data symbol as a function.
private def frame (n : Nat) :=
  compile (.fdecl `init #[] .uint8
    (.vdecl ⟨n⟩ .uint8 (.lit (.num 7)) (.ret (.var ⟨n⟩)))
    { maxVar := n, maxJp := 0 }) #[] #[]

#guard (frame 4096).isSome && (frame 4097).isNone
#guard (compile (.fdecl `borrow #[⟨⟨1⟩, true, .uint16⟩] .uint16
  (.ret (.var ⟨1⟩)) { maxVar := 1, maxJp := 0 }) #[] #[]).isSome
#guard (compile (probe (.ctor ⟨`payload, 0, 0, 128, 0⟩ #[])) #[] #[("alloc", 1)]).isNone

-- No helper dependency for inspecting scalars and heap headers. Only the
-- allocation fallback and cold decrements need relocations for small reuse.
#guard (compile (probe (.isShared ⟨1⟩)) #[] #[]).isSome
#guard (compile (probe (.reset 2 ⟨1⟩)) #[] #[("decRefCold", 1)]).isSome
#guard (compile (probe (.reuse ⟨1⟩ ⟨`K, 1, 1, 0, 0⟩ false #[value]))
  #[] #[("alloc", 1)]).isSome
#guard (compile (probe (.reset 256 ⟨1⟩)) #[] #[("reset", 1), ("decRefCold", 2)]).isNone

-- The five most frequent sources are x2..x6, even though x1 arrives first.
-- They live across alloc, and the caller's values must be restored in reverse.
private def hot : Option ByteArray := do
  let ps := (Array.range 6).map fun i => Param.mk ⟨i+1⟩ false .object
  let args := ps.map fun p => Arg.var p.x
  let fields := args ++ args.extract 1 6
  let b := FnBody.vdecl ⟨7⟩ .object (.ctor ⟨`node, 0, fields.size, 0, 0⟩ fields)
    (.ret (.var ⟨7⟩))
  let (bytes, off) ← compile (.fdecl `hot ps .object b {maxVar := 7, maxJp := 0})
    #[] #[("alloc", 1)]
  return bytes.extract off bytes.size

#guard hot.any fun bytes =>
  bytes.extract 8 17 == ⟨#[0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57]⟩ &&
  bytes.extract 21 28 == ⟨#[0x48, 0x89, 0x75, 0xd0, 0x48, 0x89, 0xd3]⟩ &&
  bytes.extract (bytes.size - 11) bytes.size ==
    ⟨#[0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc9, 0xc3]⟩

-- The temporary in a chain of consecutive uses stays in RAX. Only the
-- incoming parameter needs a saved register, and the chain has no spills.
private def linear : Option ByteArray := do
  let b := FnBody.vdecl ⟨2⟩ .uint16 (.fap `UInt16.neg #[ref])
    (.vdecl ⟨3⟩ .uint16 (.fap `UInt16.neg #[value]) (.ret (.var ⟨3⟩)))
  let (bytes, off) ← compile (.fdecl `linear #[⟨⟨1⟩, false, .uint16⟩] .uint16 b
    { maxVar := 3, maxJp := 0 }) #[] #[]
  return bytes.extract off bytes.size

#guard linear.any fun bytes =>
  bytes.extract 8 13 == ⟨#[0x53, 0x48, 0x83, 0xec, 8]⟩ &&
  !(Array.range bytes.size).any fun i =>
    bytes.extract i (i+3) == ⟨#[0x48, 0x8b, 0x45]⟩ ||
    bytes.extract i (i+3) == ⟨#[0x48, 0x89, 0x45]⟩

-- Each link passes all 16 words. The chain fits only if both the function
-- and code limits have been raised. One further declaration must fail.
private def chain (n : Nat) : Option Nat := do
  let name := fun i => Lean.Name.num `link i
  let ps := signature 16
  let args := ps.map fun p => Arg.var p.x
  let link := fun i => Decl.fdecl (name i) ps .uint64
    (if i+1 == n then .ret (.var ⟨16⟩) else
      .vdecl ⟨17⟩ .uint64 (.fap (name (i+1)) args) (.ret (.var ⟨17⟩)))
    { maxVar := 17, maxJp := 0 }
  let deps := (Array.range (n-1)).map fun i => (link (i+1), 0, 0)
  let (bytes, _) ← compile (link 0) deps #[("box64", 1), ("decRefCold", 2)]
  return bytes.size

#guard (chain 128).any fun n => 65536 < n && n ≤ 512 * 1024
#guard (chain 129).isNone

end Sinter.Jit.MetaAbiBridge.Tests
