/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.UpliftSpine
import Sinter.Perceus.UpliftChunks

set_option autoImplicit false
namespace Sinter.Perceus.Uplift

open TailModMonoid

/-- The evaluator's fuel bounds derivation depth. A new loop can finish
    earlier or later than the expression it replaces. -/
def results (m : AnfModule) (xs : List PureVal) (v : PureVal) : Prop :=
  ∃ fuel, evalPureModule fuel m xs = some v

private def stage? : AnfExp → Option Stage
  | .cases _ [_,.mk _ _ _ (.letVal _ (.prim op _ (.scalar k)) e)] _ =>
    match e with
    | .letVal _ (.prim .eq _ (.scalar c)) _ => some (.filter op k c)
    | _ => some (.map op k)
  | _ => none

private def sink? : AnfExp → Option Sink
  | .cases _ [_,.mk _ _ _ (.letVal _ r _)] _ =>
    match r with
    | .prim .add _ (.scalar 1) => some .length
    | .prim op .. => some (.fold op)
    | .directCall .. => some .collect
    | _ => none
  | _ => none

private def stride? : AnfExp → Option UInt64
  | .ifScalar _ (.letVal _ _ (.letVal _ (.prim .add _ (.scalar k)) _)) _ => some k
  | _ => none

private def chain? (ds : Table) : AnfExp → Option (Stages × Nat)
  | .tailCall sink _ => some ([],sink)
  | .letVal _ (.directCall i _) e => do
    let st ← stage? (← ds[i]?).body
    let (ss,sink) ← chain? ds e
    return ((i,st)::ss,sink)
  | _ => none

/-- Restrict pattern matching to the input. The result contains no
    certificate to check at compile time, only the replacement procedure.
    Exact consumption by the next call excludes all other uses. -/
def fuse? (ds : Table) (f : Nat) : Option (Change ds f) :=
  match hd0 : ds[f]? with
  | none => none
  | some d => do
    let .letVal _ (.directCall src _) rest := d.body | none
    let k ← stride? (← ds[src]?).body
    let (ss,sink) ← chain? ds rest
    let s ← sink? (← ds[sink]?).body
    if h : has ds f [0,1,2] (pipeline src sink ss) ∧
        has ds src [0,1] (sourceBody src k) ∧
        has ds sink [0,1] (sinkBody sink s) ∧
        ss.all (fun p => has ds p.1 [0] (stageBody p.1 p.2)) then
      let o := replace d (fused f k ss s) (7+2*ss.length)
      return ⟨o,by
        have hf := has_ok h.1
        obtain ⟨d',hd,ps,body⟩ := hf
        rw [hd0] at hd
        cases hd
        exact ⟨d,hd0,rfl,fusion (has_ok h.2.1)
          (fun p hp => has_ok (List.all_eq_true.mp h.2.2.2 p hp)) (has_ok h.2.2.1)
          ⟨_,hd0,ps,body⟩ (Has.set ⟨_,hd0,ps,body⟩ o ps)⟩⟩
    none

def scan? (ds : Table) (f : Nat) : Option (Change ds f) :=
  match hd0 : ds[f]? with
  | none => none
  | some d => do
    let .letVal _ (.directCall first _) rest := d.body | none
    let t ← stage? (← ds[first]?).body
    let (ss,sink) ← chain? ds rest
    let s ← sink? (← ds[sink]?).body
    if h : has ds f [0,4,2] (fromList first sink ss) ∧
        has ds first [0] (stageBody first t) ∧
        has ds sink [0,1] (sinkBody sink s) ∧
        ss.all (fun p => has ds p.1 [0] (stageBody p.1 p.2)) then
      let o := replace d (scan f ((first,t)::ss) s) (9+2*ss.length)
      return ⟨o,by
        obtain ⟨d',hd,ps,body⟩ := has_ok h.1
        rw [hd0] at hd
        cases hd
        exact ⟨d,hd0,rfl,spine_fusion (has_ok h.2.1)
          (fun p hp => has_ok (List.all_eq_true.mp h.2.2.2 p hp)) (has_ok h.2.2.1)
          ⟨_,hd0,ps,body⟩ (Has.set ⟨_,hd0,ps,body⟩ o ps)⟩⟩
    none

def append? (ds : Table) (f : Nat) : Option (Change ds f) :=
  match hd0 : ds[f]? with
  | none => none
  | some d => do
    let a ← match d.body with
      | .ifScalar _ (.letVal _ _ (.letVal _ _ (.letVal _ (.directCall a _) _))) _ => some a
      | .ifScalar _ (.letVal _ _ (.letVal _ (.directCall a _) _)) _ => some a
      | .letVal _ (.directCall a _) _ => some a
      | _ => none
    if hp : f ≠ a ∧ has ds a [0,1] (appendBody a) then
      if h : has ds f [0,1] (buildBody f a) then
        let o := replace d (buildLoop a) 7
        return ⟨o,by
          have ha := has_ok hp.2
          obtain ⟨d',hd,ps,body⟩ := has_ok h
          rw [hd0] at hd
          cases hd
          exact ⟨d,hd0,rfl,build_eq ha ⟨_,hd0,ps,body⟩ (ha.keep hp.1 o)
            (Has.set ⟨_,hd0,ps,body⟩ o ps)⟩⟩
      if h : has ds f [0,1,7] (chunkBody f a) then
        let o := replace d (chunkLoop a) 8
        return ⟨o,by
          have ha := has_ok hp.2
          obtain ⟨d',hd,ps,body⟩ := has_ok h
          rw [hd0] at hd
          cases hd
          exact ⟨d,hd0,rfl,chunks_eq ha ⟨_,hd0,ps,body⟩ (ha.keep hp.1 o)
            (Has.set ⟨_,hd0,ps,body⟩ o ps)⟩⟩
      if h : has ds f [0,1,2] (assocBody a false) then
        let o := replace d (assocBody a true) 4
        return ⟨o,by
          have ha := has_ok hp.2
          obtain ⟨d',hd,ps,body⟩ := has_ok h
          rw [hd0] at hd
          cases hd
          exact ⟨d,hd0,rfl,assoc_eq ha ⟨_,hd0,ps,body⟩ (ha.keep hp.1 o)
            (Has.set ⟨_,hd0,ps,body⟩ o ps)⟩⟩
    none

def visit (ds : Table) (i : Nat) := commit ds i (append? ds i <|> fuse? ds i <|> scan? ds i)

theorem visit_all (is : List Nat) (ds : Table) (f : Nat) (xs : List PureVal) :
    call ds f xs = call (is.foldl visit ds) f xs := by
  induction is generalizing ds with
  | nil => rfl
  | cons i is ih => exact (commit_sound i _ f xs).trans (ih (visit ds i))

#trjitt_verify_axioms visit_all

end Sinter.Perceus.Uplift

namespace Sinter.Perceus
open Uplift

def upliftLists (m : AnfModule) : AnfModule :=
  { m with funcs := (List.range m.funcs.length).foldl visit m.funcs }

theorem upliftLists_sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    results m xs v ↔ results (upliftLists m) xs v := by
  unfold results upliftLists
  change (∃ j, TailModMonoid.invoke m.funcs j m.entryFunc xs = some v) ↔
    (∃ j, TailModMonoid.invoke _ j m.entryFunc xs = some v)
  rw [← call_ok,← call_ok,visit_all (List.range m.funcs.length) m.funcs]

#trjitt_verify_axioms upliftLists_sound

def upliftModule (m : AnfModule) := tailModMonoid (upliftLists m)

theorem upliftModule_sound (m : AnfModule) :
    results (upliftModule m) = results m := by
  funext xs v
  exact propext ((upliftLists_sound m xs v).trans (tailModMonoid_sound _ xs v)).symm

#trjitt_verify_axioms upliftModule_sound

end Sinter.Perceus
