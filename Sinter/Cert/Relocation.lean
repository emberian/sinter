/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Opt.PruneRuntime
import Sinter.Cert.OpenWorldMany

/-! Transport open-world call contracts across procedure placement.
The inverse direction on traces recovers an original execution, even
when different source rows share one target row. No inverse map on
observation logs or return stacks is required. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

namespace Sinter.Cert.Relocation
open Ir CompositionalLink LogicalRelation Opt.RuntimeSlice Opt.RuntimeSlice.Embedding

structure Placement (ρ : UInt16 → UInt16) (e e' : Environment) : Prop where
  code : Embedding ρ e.code e'.code
  handlers : ∀ i, e'.handlers (ρ i) = e.handlers i

variable {ρ : UInt16 → UInt16} {e e' : Environment} {m n : SinterModule}
  {F : Frame} {W U : World} {s : ExecState} {k : Nat} {out : Option StepOutcome}

namespace Placement

theorem closed (h : Embedding ρ m n) : Placement ρ (closedEnv m) (closedEnv n) :=
  ⟨h,fun _ => rfl⟩

theorem tick (h : Placement ρ e e') (s : ExecState) :
    e'.tick (state ρ s) = (e.tick s).map (outcome ρ) := by
  simp only [Environment.tick,state,h.handlers]
  cases e.handlers s.funcId with
  | none => exact h.code.step s
  | some f => cases s.frames <;> rfl

theorem enter (h : Placement ρ e e') (i xs hi vs) :
    start e' (ρ i) xs hi vs = (start e i xs hi vs).map (state ρ) := by
  unfold start
  rcases h.code i with ⟨a,b⟩ | ⟨a,b,row⟩
  · simp only [getElem?_neg e'.code.funcs (ρ i).toNat a,getElem?_neg e.code.funcs i.toNat b]; rfl
  simp only [getElem?_pos e'.code.funcs (ρ i).toNat a,getElem?_pos e.code.funcs i.toNat b,Option.bind_eq_bind,Option.bind_some,
    row.regs,row.blocks,row.args]
  split
  · rename_i hb
    cases e.code.funcs[i.toNat].getArgs e.code.funcs[i.toNat].blocks[0].paramsOff
        e.code.funcs[i.toNat].blocks[0].paramsCnt with
    | none => rfl
    | some rs => simp only [Option.bind_some]; split <;> rfl
  · rfl

theorem instruction (h : Placement ρ e e') (s : ExecState) :
    current e' (state ρ s) = (current e s).map (rename ρ) := by
  unfold current state
  rcases h.code s.funcId with ⟨a,b⟩ | ⟨a,b,row⟩
  · simp [a,b]
  simp only [getElem?_pos e'.code.funcs (ρ s.funcId).toNat a,getElem?_pos e.code.funcs s.funcId.toNat b,Option.bind_some,row.slots]

theorem allowed (h : Placement ρ e e') (s W U) :
    Allowed W U e' (state ρ s) ↔ Allowed W U e s := by
  unfold Allowed
  rw [h.instruction]
  cases current e s with
  | none => rfl
  | some op => cases op <;> rfl

theorem handshake (h : Placement ρ e e') (s W U) :
    Handshake W U e' (state ρ s) ↔ Handshake W U e s := by
  unfold Handshake
  rw [h.instruction]
  cases current e s with
  | none => rfl
  | some op => cases op <;> simp [rename]

theorem trace (h : Placement ρ e e') (run : Trace e F k s W U out) :
    Trace e' F k (state ρ s) W U (out.map (outcome ρ)) := by
  induction run with
  | timeout a b c => exact .timeout a b c
  | ret a b c ev =>
    refine .ret a b c ?_
    rw [h.tick,ev]
    rfl
  | next a ev allow hs transition _ ih =>
    refine .next a ?_ ((h.allowed ..).mpr allow) ((h.handshake ..).mpr hs) transition ih
    rw [h.tick,ev]
    rfl

private theorem last_log {x vs sn} (step : e.tick s = some (.returned x vs sn)) :
    sn = s.snaps := by
  unfold Environment.tick at step
  split at step
  · unfold stepState stepWith at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    split at step <;> try contradiction
    split at step <;> repeat' first | (cases step <;> rfl) | dsimp only at step | split at step
  · split at step <;> cases step; rfl

theorem reflect (h : Placement ρ e e') (run : Trace e' F k (state ρ s) W U out) :
    ∃ o, Trace e F k s W U o ∧ out = o.map (outcome ρ) := by
  induction k generalizing W U out s with
  | zero =>
    cases run with
    | timeout a b c => exact ⟨_,.timeout a b c,rfl⟩
  | succ k ih =>
    cases run with
    | ret a b c ev =>
      rw [h.tick] at ev
      obtain ⟨o,step,eq⟩ := Option.map_eq_some_iff.mp ev
      cases o with
      | returned x vs sn =>
        obtain ⟨rfl,rfl,_⟩ := StepOutcome.returned.inj eq
        rw [last_log step] at step
        exact ⟨_,.ret a b c step,rfl⟩
      | _ => contradiction
    | next a ev allow hs transition rest =>
      rw [h.tick] at ev
      obtain ⟨o,step,eq⟩ := Option.map_eq_some_iff.mp ev
      cases o with
      | next u =>
        obtain rfl := StepOutcome.next.inj eq
        obtain ⟨o,path,rfl⟩ := ih rest
        exact ⟨_,.next a step ((h.allowed ..).mp allow) ((h.handshake ..).mp hs)
          transition path,rfl⟩
      | _ => contradiction

private theorem answer {R : Rel} {t : Ty} {v : Option Perceus.PureVal} :
    Answer R t F W U v (out.map (outcome ρ)) ↔ Answer R t F W U v out := by
  cases out with
  | none => rfl
  | some o => cases o <;> cases v <;> rfl

theorem lift (h : Placement ρ e e') {R t v i xs hi} :
    Lift R e' t F W k v (start e' (ρ i) xs hi W.views) ↔
      Lift R e t F W k v (start e i xs hi W.views) := by
  rw [h.enter]
  constructor
  · rintro ⟨s,U,o,init,run,post⟩
    obtain ⟨u,orig,rfl⟩ := Option.map_eq_some_iff.mp init
    obtain ⟨old,tr,rfl⟩ := h.reflect run
    exact ⟨_,_,_,orig,tr,answer.mp post⟩
  · rintro ⟨s,U,o,init,run,post⟩
    exact ⟨_,_,_,by rw [init]; rfl,h.trace run,answer.mpr post⟩

end Placement

/-- Source PAP tags and the source declaration table stay unchanged.
Only the physical dispatcher and references to SSA bodies move. -/
def language (C : Language) (e : Environment) (ρ : UInt16 → UInt16) : Language :=
  {C with machine := e, applySlot := ρ C.applySlot}

def boundary (ρ : UInt16 → UInt16) (s : BoundarySig) : BoundarySig :=
  {s with abi := {s.abi with slot := ρ s.abi.slot}}

/-- The procedure name is observed at exactly one point in the logical
relation, the unary dispatcher in the closure representation. -/
def Dispatcher (ρ : UInt16 → UInt16) (e e' : Environment) (i : UInt16) :=
  (∃ f, e'.code.funcs[(ρ i).toNat]? = some f ∧ f.name = "__sinter_apply_1") ↔
  (∃ f, e.code.funcs[i.toNat]? = some f ∧ f.name = "__sinter_apply_1")

variable {C : Language}

private theorem layer (d : Dispatcher ρ C.machine e' C.applySlot) (R : Rel) (t x w W) :
    Layer (language C e' ρ) R t x w W ↔ Layer C R t x w W := by
  cases t <;> try rfl
  change Closure _ _ _ _ _ ↔ Closure _ _ _ _ _
  constructor
  · rintro ⟨f,a,vs,b,cs,u,v,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,raw,hit,name,tail⟩
    obtain ⟨g,atG,named⟩ := d.mp ⟨u,hit,name⟩
    exact ⟨f,a,vs,b,cs,g,v,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,raw,atG,named,tail⟩
  · rintro ⟨f,a,vs,b,cs,u,v,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,raw,hit,name,tail⟩
    obtain ⟨g,atG,named⟩ := d.mpr ⟨u,hit,name⟩
    exact ⟨f,a,vs,b,cs,g,v,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,raw,atG,named,tail⟩

private theorem apply_iff (h : Placement ρ C.machine e') (R : Rel) (j t x w W) :
    Apply (language C e' ρ) j R t x w W ↔ Apply C j R t x w W := by
  cases t <;> try rfl
  simp only [Apply,language,h.lift]

/-- Exact equality at all indices handles the contravariant argument
of an arrow, including functions passed through recursive data. -/
theorem values (h : Placement ρ C.machine e') (d : Dispatcher ρ C.machine e' C.applySlot)
    (k : Nat) : ValRel (language C e' ρ) k = ValRel C k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    funext t x w W
    apply propext
    rw [ValRel,ValRel]
    refine forall_congr' fun U => imp_congr_right fun _ =>
      and_congr (layer d _ _ _ _ _) (forall_congr' fun j => imp_congr_right fun lt => ?_)
    rw [ih j lt]
    exact and_congr (layer d _ _ _ _ _) (apply_iff h _ _ _ _ _ _)

/-- Transfer the contract in either direction, including timeout and
all the source budgets used to test a higher-order argument. -/
theorem calls (h : Placement ρ C.machine e') (d : Dispatcher ρ C.machine e' C.applySlot)
    (k : Nat) (s : BoundarySig) :
    Calls (language C e' ρ) k (boundary ρ s) ↔ Calls C k s := by
  simp only [Calls,ExpRel,boundary,values h d]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      imp_congr_right fun _ => h.lift

/-- Preserve the exported source semantics and every heap/frame
obligation when the physical table changes. -/
theorem linked (map : Embedding ρ m n)
    (dispatch : Dispatcher ρ (closedEnv m) (closedEnv n) C.applySlot)
    {spec : BoundarySig} (ok : Linked {C with machine := closedEnv m} m spec) :
    Linked (language C (closedEnv n) ρ) n (boundary ρ spec) := by
  let old := {C with machine := closedEnv m}
  have placed := Placement.closed map
  have eq : ∀ j, ValRel (language C (closedEnv n) ρ) j = ValRel old j :=
    values (C := old) placed dispatch
  refine ⟨ok.abi,?_⟩
  intro fuel credit vs xs F W args
  rw [eq] at args
  obtain ⟨st,U,o,init,path,run,post,heap,keep,survive⟩ :=
    ok.execution fuel credit vs xs F W args
  refine ⟨_,U,_,?_,placed.trace path,?_,?_,heap,keep,survive⟩
  · exact (placed.enter spec.abi.slot xs #[] W.views).trans (by rw [init]; rfl)
  · exact (map.export_eval spec.abi.slot fuel xs W.views).trans (by rw [run])
  · rw [eq]
    exact Placement.answer.mpr post

/-- All component exports may be used at their physical addresses
after the fold, including mutually recursive imports. -/
theorem link_many {root : Interface} {rest : List Interface} {c : OpenComponent}
    (checked : ∀ A ∈ root :: rest, Verified C A)
    (wire : Compatible C ((root :: rest).flatMap Interface.imports)
      ((root :: rest).flatMap Interface.exports))
    (link : linkMany root.component (rest.map Interface.component) = .ok c)
    (close : closeComponent c = .ok m)
    (map : Embedding ρ m n)
    (dispatch : Dispatcher ρ (closedEnv m) (closedEnv n) C.applySlot) :
    ∀ spec ∈ (root :: rest).flatMap Interface.exports,
      Linked (language C (closedEnv n) ρ) n (boundary ρ spec) := by
  obtain ⟨_,_,_,all⟩ := open_world_link_many_sound checked wire link close
  exact fun spec hs => linked map dispatch (all spec hs)

end Sinter.Cert.Relocation
