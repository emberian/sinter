/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.GraphReplay
import Sinter.Assurance.LoweringEncoding

/-! Instantiation with a concrete compiler input, a formatted heap, and
two independent machine placements. The two files are checked once. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 65536
namespace Sinter.Assurance.Project.Identity
open Frontend Frontend.CicErasureSim Frontend.CicErasureSim.Examples Perceus
open Sinter.Ir Sinter.Cert Sinter.Backend Sinter.Object Lowering.Boxed

def entry := KName.mkSimple "identity"
def env : KEnv := {decls := [.defn entry [] (piE nat nat) (lam nat (.bvar 0)) none]}
def metaData : Metadata := ⟨"identity",2,some {decl := entry}⟩

theorem projection : Erasure.ProjectionBody env entry [] [] := by
  constructor
  · intro us f dec
    cases us with
    | nil =>
      have ok : CicErasureSim.decode env (.const entry []) =
          .ok ⟨.delta (.lam false (.var 0)),[false]⟩ := rfl
      rw [ok] at dec
      cases dec
      rfl
    | cons u us =>
      have bad : CicErasureSim.decode env (.const entry (u::us)) = .error .unsupported := rfl
      rw [bad] at dec
      contradiction
  · intro ps ty body decl
    have got : env.findDecl? entry = some (.defn entry [] (piE nat nat) (lam nat (.bvar 0)) none) := rfl
    rw [got] at decl
    cases decl
    exact ⟨rfl,rfl⟩

def source := Source.binary (encodeKEnvBin env)

theorem read : source.read entry = some env := by witness_refl

theorem compile : source.compile entry = some (program metaData,rc metaData) := by
  rw [Source.compile,read]
  witness_refl

def call (n : Fin (2^62)) : Call :=
  ⟨⟨[.core (.nat n.val)],.core (.nat n.val)⟩,[.nat n.val],[tagScalar n.val.toUInt64],world,4096,4096⟩

theorem valid (n : Fin (2^62)) : (call n).valid env entry (program metaData) := by
  let fn := (CicErasureSim.decode env (.const entry [])).toOption.getD ⟨.erased,[]⟩
  refine ⟨.kernel (fn := fn) (us := []) (fuel := 8)
      (xs := [.nat n.val]) rfl rfl (by witness_refl),.cons (.core (.nat n.val)) .nil,?_⟩
  have small : n.val < Runtime.BigNat.limit := n.isLt
  have fit : Lowering.Taggable n.val.toUInt64 := by
    left
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    omega
  change ScalarArgs [.nat n.val] _ _
  rw [PureVal.nat,NatPayload.encode,ite_eq_left small]
  exact Lowering.scalar_input world_ok.1 world_ok.2 fit

def fits (b : Images) :=
  b.elf.size ≤ 2^30 ∧ b.xCode.size ≤ 2^30 ∧ b.mach.size ≤ 2^30 ∧ b.aCode.size ≤ 2^30

private theorem clears {s : Placement.Span} (above : 0x300000 ≤ s.start)
    (room : s.start + s.bytes ≤ 2^64) : s.clear world.views := by
  refine ⟨room,fun i v h => ?_⟩
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
  change i < 2 at lt
  right; right; right
  refine Nat.le_trans ?_ above
  match i with
  | 0 => change view.basePtr.toNat + view.bytes.size ≤ _; decide +kernel
  | 1 => change work.basePtr.toNat + work.bytes.size ≤ _; decide +kernel
  | i+2 => omega

private theorem fixed {origin text : Nat} {img code : ByteArray} {sp : BitVec 64} {incoming : Nat}
    (file : img.size ≤ 2^30) (body : code.size ≤ 2^30)
    (base : 0x300000 ≤ origin ∧ origin ≤ 2^32)
    (pc : 0x300000 ≤ text ∧ text ≤ 2^32 + 4096)
    (stack : 0x300000000 ≤ sp.toNat ∧ sp.toNat ≤ 0x300000008) (one : incoming ≤ 1) :
    Placement.layout origin text img code world.views 4096 incoming 0x200000000 sp := by
  refine ⟨by omega,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals try apply clears
  all_goals try right; right; left
  all_goals try simp only [show world.views.size = 2 from rfl,
    show (0x200000000 : BitVec 64).toNat = 8589934592 from rfl]
  all_goals omega

theorem x64_placement {img code : ByteArray} (file : img.size ≤ 2^30) (body : code.size ≤ 2^30)
    (x : UInt64) : Placement.x64 Elf64Exe.base img code [x] world.views 4096 0x200000000 0x300000008 :=
  ⟨by decide,fixed file body (by decide) (by decide) (by decide) (Nat.le_refl _)⟩

theorem ready {b : Images} (size : fits b) (n : Fin (2^62)) : (call n).ready b := by
  obtain ⟨elf,x,mach,a⟩ := size
  refine ⟨⟨0x200000000,0x300000008,x64_placement elf x _,by decide +kernel⟩,
    0x200000000,0x300000000,by decide,?_⟩
  exact fixed mach a (by decide) (by decide) (by decide) (by change 0 ≤ 1; decide)

theorem trace {b : Images} {fmt : ElfFormat}
    (built : Built (optimized (rc metaData)) b fmt)
    (checked : graphs (optimized (rc metaData)) b (armGraph b.aCfg.entry) = true)
    (size : fits b) (ns : List (Fin (2^62))) :
    Installation (optimized (rc metaData)) b fmt ∧ ∃ runs,
      Replay (fun c z => Delivered (program metaData) (rc metaData) b c z ∧ SameRoot c z)
        (ns.map call) runs := by
  apply dual read projection rfl rfl compile built checked
  · intro c hc
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hc
    exact valid n
  · intro c hc
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hc
    exact ready size n

def format := ElfFormat.debug false {} Runtime.runtimeFuncs.size

def Accepted (b : Images) :=
  Built (optimized (rc metaData)) b format ∧
    graphs (optimized (rc metaData)) b (armGraph b.aCfg.entry) = true ∧ fits b

/-- Run the production binary reader, compiler, middle end and both
emitters. The size bounds validate the two fixed stack placements. -/
def install : Option {b // Accepted b} := do
  match h : source.compile entry with
  | none => none
  | some (p,worker) =>
    let ⟨b,built,ok⟩ ← certify (buildNumericImages (optimized worker))
    if sz : b.elf.size ≤ 2^30 ∧ b.xCode.size ≤ 2^30 ∧ b.mach.size ≤ 2^30 ∧ b.aCode.size ≤ 2^30 then
      return ⟨b,by
        have eq : worker = rc metaData := congrArg Prod.snd (Option.some.inj (h.symm.trans compile))
        subst worker
        exact ⟨built,ok,sz⟩⟩
    else none

theorem installed (image : {b // Accepted b}) (ns : List (Fin (2^62))) :
    Installation (optimized (rc metaData)) image.val format ∧ ∃ runs,
      Replay (fun c z => Delivered (program metaData) (rc metaData) image.val c z ∧ SameRoot c z)
        (ns.map call) runs :=
  trace image.property.1 image.property.2.1 image.property.2.2 ns

end Sinter.Assurance.Project.Identity
