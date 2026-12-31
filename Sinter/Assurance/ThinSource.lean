/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LinkMapping

/-! Check both sides by their observations. Each side gets its own
budget. The number of forwarding calls may change under inlining. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.ThinProjection
open Sinter.Ir Sinter.Cert Sinter.Perceus Sinter.Object LogicalRelation Elf64Exe
open Sinter.Frontend
open CicErasureSim (Term CicVal reduce evalCicApp evalCic)

def sourceCost : Term → Option Nat
  | .var 0 => some 2
  | .app false (.delta (.lam false b)) (.var 0) => (sourceCost b).map Nat.succ
  | _ => none

theorem sourceCost_sound {b : Term} {n : Nat} (ok : sourceCost b = some n) (v : CicVal) :
    2 ≤ n ∧ reduce n [v] b = some v := by
  induction b using sourceCost.induct generalizing n with
  | case1 => cases ok; exact ⟨by decide,rfl⟩
  | case2 b ih =>
    rw [sourceCost] at ok
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨bound,step⟩ := ih hk
    refine ⟨by omega,?_⟩
    match k with
    | 0 | 1 => omega
    | n+2 => exact step
  | case3 => rw [sourceCost] at ok <;> first | assumption | contradiction

structure FromSource (src : Source) (name : KName) where
  env : KEnv
  body : Term
  fuel : Nat
  read : src.read name = some env
  transparent : ConePure env name
  decode : CicErasureSim.decode env (.const name []) =
    .ok ⟨.delta (.lam false body),[false]⟩
  ok : sourceCost body = some fuel

def recognize (src : Source) (name : KName) : Option (FromSource src name) := do
  match read : src.read name with
  | none => none
  | some env =>
    if cone : checkCone env name then
      match dec : CicErasureSim.decode env (.const name []) with
      | .ok ⟨.delta (.lam false b),[false]⟩ =>
        match h : sourceCost b with
        | none => none
        | some n => some ⟨env,b,n,read,checkCone_sound cone,dec,h⟩
      | _ => none
    else none

theorem FromSource.event {src name} (s : FromSource src name) (v : CicVal) :
    CicSemantics s.env name ⟨[.core v],.core v⟩ := by
  refine .kernel (xs := [v]) (fuel := s.fuel) s.decode rfl ?_
  obtain ⟨lower,answer⟩ := sourceCost_sound s.ok v
  unfold evalCicApp evalCic
  rw [s.decode]
  generalize s.fuel = k at *
  match k with
  | 0 | 1 => omega
  | n+2 =>
    change (reduce (n+2) [v] s.body).bind (fun a => CicErasureSim.applyArgs (n+2) a []) = _
    rw [answer]; rfl

/-- Evidence for two independent artifacts at a common public name.
The object producer need not be trusted. Both the decoded declaration
and the installed machine code must implement the same projection. -/
structure Package (files objects : List ByteArray) (name : KName) (abi : ThinLink.EntryABI) where
  source : FromSource (.imports files) name
  target : Checked abi objects name
  fileSize : target.image.elf.size ≤ 2^30
  codeSize : target.image.code.size ≤ 2^30
  arity : target.image.launch.arity = 1
  scalar : target.image.launch.output = .scalar

def install (files objects : List ByteArray) (name : KName) (abi : ThinLink.EntryABI) :
    Option (Package files objects name abi) := do
  let s ← recognize (.imports files) name
  let p ← certify abi objects name
  if h : p.image.elf.size ≤ 2^30 ∧ p.image.code.size ≤ 2^30 ∧
      p.image.launch.arity = 1 ∧ p.image.launch.output = .scalar then
    return ⟨s,p,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

open Lowering.Boxed
variable {files objects : List ByteArray} {name : KName} {abi : ThinLink.EntryABI}

/-- The low-bit tagging convention is shared at input and output.
The monitored ISA execution starts at the relocated public entry. -/
def Agreement (p : Package files objects name abi) (n : Fin (2^62))
    (reply : UInt64 × Arenas × List ObserveSnap) :=
  let i := p.target.image
  let w := tagScalar n.val.toUInt64
  let out := StepOutcome.returned reply.1 reply.2.1 reply.2.2
  CicSemantics p.source.env name ⟨[.core (.nat n.val)],.core (.nat n.val)⟩ ∧
    reply.1 = w ∧ evalModule p.target.route.cost i.ir [w] world.views = some out ∧
    (∃ U, U.views = reply.2.1 ∧ HeapOK U ∧ U.owners = world.owners ∧
      Preserves (retained world) world U) ∧
    XExecution base i.elf i.code i.launch.entry [w] world.views out

theorem Package.replay (p : Package files objects name abi) (ns : List (Fin (2^62))) :
    Source.read name (.imports files) = some p.source.env ∧ ConePure p.source.env name ∧
    ThinLink.linkMods abi objects name = some p.target.image ∧
    ThinLink.Linked objects name p.target.image ∧
    ∃ replies, Replay (Agreement p) ns replies := by
  refine ⟨p.source.read,p.source.transparent,p.target.link,p.target.objects.1,replay_map ?_⟩
  intro n _
  have fit : n.val.toUInt64.toNat < 2^63 := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨U,log,ev,ok,owners,pres,exec⟩ := p.target.run world_ok.1 fit
    (Project.Identity.x64_placement p.fileSize p.codeSize _) (by decide) (by decide +kernel)
  exact ⟨⟨_,U.views,log⟩,p.source.event _,rfl,ev,⟨U,rfl,ok,owners,pres⟩,exec⟩

end Sinter.Assurance.ThinProjection
