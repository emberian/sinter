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

-- With one unrelaxed import both linkers place its target immediately after the
-- checked body. Verify the published raw bytes after ENDBR64, including
-- the incoming sixth argument and the eleven-word constructor call.
private def matchesBody (d : Decl) (rt : Runtime) : Bool := Id.run do
  let some l := Unified.lift d | return false
  let some img := Unified.emitX64 l | return false
  let some (bytes, off) := compile d #[] rt | return false
  return img.imports.size ≤ 1 && img.bodyBytes > 0 &&
    bytes.extract (off+4) (off+4+img.bodyBytes) == img.text.extract 0 img.bodyBytes

-- The table ABI still calls the reader. The linked provider can replace
-- just that call with a short load, even at the last signed-byte offset.
private def field (ty : IRType) (off : Nat) : Decl :=
  .fdecl `field #[⟨⟨1⟩, false, .object⟩] ty
    (.vdecl ⟨2⟩ ty (.sproj 0 off ⟨1⟩) (.ret value)) {maxVar := 2, maxJp := 0}

private def inlineField (ty : IRType) (load : Array UInt8) : Bool := Id.run do
  let d := field ty 119
  let some img := Unified.lift d >>= Unified.emitX64 | return false
  let some (bytes, off) := compile d #[] #[("box64",1)] | return false
  let body := bytes.extract (off+4) (off+4+img.bodyBytes)
  let src := img.text.extract 0 img.bodyBytes
  for pc in [:src.size-4] do
    if src[pc]! == 0xe8 &&
       body == src.extract 0 pc ++ ⟨load⟩ ++ src.extract (pc+5) src.size then return true
  return false

#guard inlineField .uint8 #[0x0f,0xb6,0x46,127,0x90]
#guard inlineField .uint16 #[0x0f,0xb7,0x46,127,0x90]
#guard inlineField .uint32 #[0x8b,0x46,127,0x66,0x90]
#guard inlineField .uint64 #[0x48,0x8b,0x46,127,0x90]
#guard matchesBody (field .uint8 120) #[]
#guard (compile (field .uint8 65536) #[] #[]).isNone

#guard Id.run do
  let ps := (Array.range 6).map fun i => Param.mk ⟨i+1⟩ false .object
  let args := ps.map fun p => Arg.var p.x
  let fields := args ++ args.extract 1 6
  let b := FnBody.vdecl ⟨7⟩ .object (.ctor ⟨`node, 0, fields.size, 0, 0⟩ fields)
    (.ret (.var ⟨7⟩))
  return matchesBody (.fdecl `hot ps .object b {maxVar := 7, maxJp := 0}) #[("alloc", 1)]

private def linear : Decl :=
  let b := FnBody.vdecl ⟨2⟩ .uint16 (.fap `UInt16.neg #[ref])
    (.vdecl ⟨3⟩ .uint16 (.fap `UInt16.neg #[value]) (.ret (.var ⟨3⟩)))
  .fdecl `linear #[⟨⟨1⟩, false, .uint16⟩] .uint16 b { maxVar := 3, maxJp := 0 }

#guard matchesBody linear #[] &&
  ((Unified.lift linear >>= Unified.emitX64).any fun img => img.spills == 0 && img.imports.isEmpty)

-- Each arm can bind x2. A use in a sibling without its own binding must fail.
private def flag (n : Nat) := FnBody.vdecl ⟨2⟩ .uint8 (.lit (.num n)) (.ret value)
private def arms (other : FnBody) : Decl :=
  .fdecl `arms #[⟨⟨1⟩, false, .uint8⟩] .uint8
    (.case `Bool ⟨1⟩ .uint8 #[.ctor ⟨`false, 0, 0, 0, 0⟩ (flag 1), .default other])
    {maxVar := 2, maxJp := 0}

#guard (Unified.lift (arms (flag 0))).isSome
#guard (Unified.lift (arms (.ret value))).isNone

-- A resolvable call followed by a jump missing its argument. Import
-- planning succeeds, but neither linker may publish the malformed SSA.
#guard Id.run do
  let b := FnBody.jdecl ⟨1⟩ #[⟨⟨3⟩, false, .object⟩] (.ret (.var ⟨3⟩))
    (.vdecl ⟨4⟩ .object (.fap `step #[ref, value]) (.jmp ⟨1⟩ #[]))
  let bad := Decl.fdecl `probe raw.params .object b {maxVar := 4, maxJp := 1}
  let some plan := Unified.ofDecl bad >>= Sinter.Frontend.LambdaRcIr.planLift | return false
  return plan.imports.size == 1 && plan.finish.isNone &&
    (link bad 10 20).isNone && (compilePlugin #[bad, dep]).isNone

-- Integer results alone do not authorize an untyped C call. Float32 and
-- Float64 consume different widths even when assigned the same XMM slot.
private def fpCall (arg result : IRType) : Decl :=
  .fdecl `caller #[⟨⟨1⟩,false,arg⟩] result
    (.vdecl ⟨2⟩ result (.fap `callee #[ref]) (.ret value)) {maxVar := 2, maxJp := 0}

private def fpLink (arg result : IRType) (sig : Option (IRType × IRType)) :=
  let lookup := fun (_ : FunId) => sig.map fun (a,r) =>
    Decl.fdecl `callee #[⟨⟨1⟩,false,a⟩] r .unreachable {maxVar := 1, maxJp := 0}
  compile (fpCall arg result) #[] #[("box64", 1),("box32bits", 2),("decRefCold", 3)]
    (fun _ => 4) 0 lookup

#guard (fpLink .float .uint8 none).isNone
#guard (fpLink .float .uint8 (some (.float,.uint8))).isSome
#guard (fpLink .float .uint8 (some (.float32,.uint8))).isNone
#guard (fpLink .float .float (some (.float,.float32))).isNone
#guard (fpLink .float32 .float (some (.float32,.float))).isSome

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
