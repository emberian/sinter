/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.GraphIdentity

/-! Closed natural-number literals exercise immediate materialization
and the nullary ABI on both targets. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 65536
namespace Sinter.Assurance.Immediate
open Sinter.Frontend Sinter.Perceus Sinter.Ir Sinter.Cert Sinter.Object
open Sinter.Frontend.CicErasureSim Sinter.Perceus.RcSound

def entry := KName.mkSimple "main"
def env (n : Nat) : KEnv :=
  {decls := [.defn entry [] (.const (.mkSimple "Nat") []) (.lit (.natVal n)) none]}
def program (n : Nat) : AnfModule :=
  ⟨[{name := "main", params := [], body := .ret (.scalar n.toUInt64), nextFreshId := 0,
      origin := some {decl := entry}}],0⟩
def rc (n : Nat) := perceusCompileModule (program n)

def graph (off : Nat) (n : Nat) : Cfg.Graph Cfg.A.Ins where
  prologue := []
  nodes := [
    ⟨⟨0,0⟩,BitVec.ofNat 64 off,[],[],[]⟩,
    {pos := ⟨0,1⟩,addr := BitVec.ofNat 64 off,live := [],
      no := [.set 1 (.li (BitVec.ofNat 16 (2*n+1)))]},
    {pos := ⟨0,2⟩,addr := BitVec.ofNat 64 (off+4),live := [(1,1)],no := [.set 0 (.mov 1)]}]

def call (n : Nat) (w : LogicalRelation.World) : Call :=
  ⟨⟨[],.core (.nat n)⟩,[],[],w,4096,4096⟩

theorem source (n : Nat) : CicSemantics (env n) entry ⟨[],.core (.nat n)⟩ :=
  .kernel (fn := ⟨.delta (.nat n),[]⟩) (xs := []) (fuel := 2) (us := []) rfl rfl rfl

theorem execute {n : Nat} (small : n < 2^62) {w : LogicalRelation.World}
    (valid : LogicalRelation.HeapOK w) (limit : HeapLimit w) :
    Executed (program n) (rc n) (call n w) (Lowering.Literal.output n.toUInt64 w) := by
  have fit : Lowering.Taggable n.toUInt64 := by
    left
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    omega
  have same : linked (rc n) = Lowering.Literal.code n.toUInt64 := by witness_refl
  have rep : Represents (program n).funcs (.core (.nat n)) (.scalar n.toUInt64) := by
    have eq : PureVal.nat n = .scalar n.toUInt64 := by
      rw [PureVal.nat,NatPayload.encode,ite_eq_left (show n < Runtime.BigNat.limit from small)]
      rfl
    rw [← eq]
    exact .core (.nat n)
  have run : evalPureModule 1 (program n) [] = some (.scalar n.toUInt64) := rfl
  have scope : PureScope (program n) := by
    refine ⟨Nat.zero_lt_succ _,?_⟩
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨rfl,rfl⟩
  obtain ⟨v,h,own⟩ := insert_owned scope (by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact .inr (.ret _)) run
  obtain ⟨k,stable⟩ := own.stable
  have raw : evalRcModule 1 (rc n) [] = .ok (.scalar n.toUInt64,{}) := rfl
  rcases RcSound.evalRcModule_prefix raw k with timed|ok
  · unfold rc at timed
    rw [stable k (Nat.le_refl k)] at timed; contradiction
  cases ok.symm.trans (stable k (Nat.le_refl k))
  exact Executed.of_safe rep run own rfl rfl
    (same.symm ▸ Lowering.Literal.safe n.toUInt64 valid)
    ((Lowering.Literal.decoded_iff _ (Lowering.scalar_nil valid limit).packed).mpr fit)

def binary (n : Nat) := Source.binary (encodeKEnvBin (env n))

theorem checked {n : Nat} (small : n < 2^62)
    {src : Source} (read : src.read entry = some (env n))
    (compile : src.compile entry = some (program n,rc n))
    {b : Images} {fmt : ElfFormat} (built : Built (optimized (rc n)) b fmt)
    (ok : graphs (optimized (rc n)) b (graph b.aCfg.entry n) = true)
    {w : LogicalRelation.World} (valid : LogicalRelation.HeapOK w) (limit : HeapLimit w)
    (placed : (call n w).ready b) :
    compileKernelToAnf (env n) entry = .ok (program n,rc n) ∧
    Installation (optimized (rc n)) b fmt ∧ (call n w).valid (env n) entry (program n) ∧
    Delivered (program n) (rc n) b (call n w) (Lowering.Literal.output n.toUInt64 w) :=
  ⟨Source.compiled read compile,(built.scalarExecution (Bool.and_eq_true_iff.mp ok).1).1,
    ⟨source n,.nil,Lowering.scalar_nil valid limit⟩,
    (execute small valid limit).graphs_deliver built ok valid.spatial placed⟩

theorem compile : (binary 42).compile entry = some (program 42,rc 42) := by witness_refl

open Lowering.Boxed

theorem answer {b : Images} {fmt : ElfFormat} (built : Built (optimized (rc 42)) b fmt)
    (ok : graphs (optimized (rc 42)) b (graph b.aCfg.entry 42) = true)
    (size : Project.Identity.fits b) :
    (call 42 world).valid (env 42) entry (program 42) ∧
    ∃ z, Delivered (program 42) (rc 42) b (call 42 world) z ∧ z.result = .answer 85 ∧
      z.final = world.views := by
  have placed : (call 42 world).ready b := Project.Identity.ready size 0
  have h := checked (by decide : 42 < 2^62) (src := binary 42) (by witness_refl)
    compile built ok world_ok.1 world_ok.2 placed
  exact ⟨h.2.2.1,_,h.2.2.2,rfl,rfl⟩

end Sinter.Assurance.Immediate
