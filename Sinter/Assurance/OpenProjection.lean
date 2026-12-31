/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OleanReplay
import Sinter.Cert.OpenWorldMany

set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Project.Open
open Sinter.Perceus Sinter.Ir Sinter.Cert CompositionalLink LogicalRelation

def shape (f : SinterFunc) : Bool :=
  decide (f.numRegs = 2 ∧ f.blocks[0]? = some ⟨0,2,0,1,1⟩ ∧ f.getArgs 0 1 = some [0] ∧
    f.getSlot? 0 = some (.observePt 100 1) ∧ f.getSlot? 1 = some (.ret .i64 0 1))

def symbol (i : UInt16) (f : SinterFunc) : ExternSig :=
  {slot := i, name := f.name, params := [.i64], result := .i64}

/-- One target step records the observation before the ANF return. -/
def boundary (d : Metadata) (i : UInt16) (f : SinterFunc) (t : Ty) : BoundarySig :=
  ⟨symbol i f, [(t,.owned)], t, fun fuel => evalPureModule (fuel-1) (program d)⟩

def component (d : Metadata) (i : UInt16) (f : SinterFunc) (t : Ty) : Interface :=
  ⟨⟨[],[(symbol i f,f)],[],i⟩,[],[boundary d i f t]⟩

theorem verified (C : Language) (t : Ty) (d : Metadata) (i : UInt16) (f : SinterFunc)
    (check : shape f = true) : Verified C (component d i f t) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨rfl,rfl⟩
  intro e installed fuel _ s hs
  obtain rfl := List.mem_singleton.mp hs
  intro credit vs xs F W hi args
  have vec := args.argsRel
  change VectorRel _ _ [t] _ _ at vec
  obtain ⟨v,x,rfl,rfl,rel⟩ : ∃ v x, vs = [v] ∧ xs = [x] ∧
      ValRel { C with machine := e } (credit+fuel) t v x W := by
    cases vec with
    | cons h tail => cases tail; exact ⟨_,_,rfl,rfl,h⟩
  obtain ⟨row,plain⟩ := installed (symbol i f,f) (by simp [component])
  change e.code.funcs[i.toNat]? = some f at row
  change e.handlers i = none at plain
  obtain ⟨regs,blk,params,obs,ret⟩ := of_decide_eq_true check
  obtain ⟨bound,code⟩ := Array.getElem?_eq_some_iff.mp row
  obtain ⟨room,block⟩ := Array.getElem?_eq_some_iff.mp blk
  let st : ExecState := ⟨i,0,0,#[x,0],hi,[],W.views,[]⟩
  let after : ExecState := {st with pc := 1, snaps := [⟨100,i,0,0,#[x,0]⟩]}
  have init : start e i [x] hi W.views = some st := by
    simp [start,row,room,block,params,regs]
    rfl
  have ok := args.heap
  have valid := args.frame
  have idle : Transition F W W :=
    ⟨ok,ok,valid,valid,.refl ..,.inl rfl,fun _ => ⟨rfl,rfl⟩,fun _ l n => (n l).elim⟩
  have first : e.tick st = some (.next after) := by
    simp only [st,Environment.tick,plain,stepState,stepWith,bound,code,room,
      show (0 : UInt16).toNat = 0 from rfl,show (0 : UInt32).toNat = 0 from rfl,obs,↓reduceDIte]
    rfl
  have allowed : Allowed W W e st := by
    have op : current e st = some (.observePt 100 1) := by
      simp only [current, st, row]; exact obs
    rw [Allowed,op]
    trivial
  have last : e.tick after = some (.returned x W.views after.snaps) := by
    simp only [after,st,Environment.tick,plain,stepState,stepWith,bound,code,room,
      show (0 : UInt16).toNat = 0 from rfl,show (1 : UInt32).toNat = 1 from rfl,ret,↓reduceDIte]
    rfl
  cases fuel with
  | zero => exact ⟨st,W,none,init,.timeout rfl ok valid,trivial⟩
  | succ k =>
    cases k with
    | zero => exact ⟨st,W,none,init,.next rfl first allowed (.inl rfl) idle
        (.timeout rfl ok valid),trivial⟩
    | succ n =>
      refine ⟨st,W,_,init,.next rfl first allowed (.inl rfl) idle (.ret rfl ok valid last),?_⟩
      change W.views = W.views ∧ plus F.kept (ticket t x W) = W.owners ∧
        TT (ValRel { C with machine := e } credit) t F W W v x
      exact ⟨rfl, args.transfer, return_tt (val_mono rel (future_refl W) (by omega)) (.stop _ ok valid)⟩


/-- Retain the selected slot of the checked installation. -/
structure Export (src : Source) (entry : Frontend.KName) where
  pkg : Package src entry
  fn : SinterFunc
  row : let m := optimized (rc pkg.metaData)
        m.funcs[m.entryFunc.toNat]? = some fn
  checked : shape fn = true
  abi : hasABI (symbol (optimized (rc pkg.metaData)).entryFunc fn) fn = true

def expose (src : Source) (entry : Frontend.KName) : Option (Export src entry) := do
  let pkg ← install src entry
  let m := optimized (rc pkg.metaData)
  match h : m.funcs[m.entryFunc.toNat]? with
  | none => none
  | some f =>
    if check : shape f = true ∧ hasABI (symbol m.entryFunc f) f = true then
      return ⟨pkg,f,h,check.1,check.2⟩
    else none

variable {src : Source} {entry : Frontend.KName}
def Export.module (x : Export src entry) := optimized (rc x.pkg.metaData)
def Export.api (x : Export src entry) (t : Ty) := component x.pkg.metaData x.module.entryFunc x.fn t
def Export.spec (x : Export src entry) (t : Ty) := boundary x.pkg.metaData x.module.entryFunc x.fn t

theorem Export.verified (x : Export src entry) (C : Language) (t : Ty) :
    Verified C (x.api t) := Open.verified C t _ _ _ x.checked

theorem Export.linked (x : Export src entry) (C : Language) (t : Ty) :
    Linked {C with machine := closedEnv x.module} x.module (x.spec t) := by
  have inst : Installed (x.api t).component (closedEnv x.module) := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨x.row,rfl⟩
  refine ⟨⟨rfl,rfl⟩,?_⟩
  intro fuel credit vs xs F W args
  have calls := (x.verified C t).bodies _ inst fuel (by intro _ _ _ h; cases h)
    (x.spec t) (.head _)
  obtain ⟨st,U,out,init,run,post⟩ := calls credit vs xs F W #[] args
  have path := run.path
  refine ⟨st,U,out,init,run,?_,post,path.summary.2.2.1,path.summary.2.2.2.2,
    fun _ _ _ a i => path.survives a i⟩
  rw [← eval_closed,eval_start,init]
  exact run.run


/-- The compiled body makes no calls, so it can be moved to slot one
and consumed by an independently verified tail caller at slot zero. -/
def Export.relocated (x : Export src entry) (t : Ty) := component x.pkg.metaData 1 x.fn t

def Export.clientSpec (x : Export src entry) (t : Ty) : BoundarySig :=
  let dep := boundary x.pkg.metaData 1 x.fn t
  {dep with abi := {dep.abi with name := x.fn.name ++ ".caller", slot := 0}
            source := fun k vs => match k with
              | 0 => none
              | j+1 => dep.source j vs}

def Export.client (x : Export src entry) (t : Ty) :=
  Interface.forwarder (x.clientSpec t) (boundary x.pkg.metaData 1 x.fn t)

theorem Export.link (x : Export src entry) (C : Language) (t : Ty)
    {c : OpenComponent} {m : SinterModule}
    (join : linkComponents (x.client t).component (x.relocated t).component = .ok c)
    (closed : closeComponent c = .ok m) :
    checkModuleWf m = true ∧ m.entryFunc = 0 ∧
      Linked {C with machine := closedEnv m} m (x.clientSpec t) := by
  have left : Verified C (x.client t) := by
    refine Verified.forwarder (C := C) (out := x.clientSpec t)
      (dep := boundary x.pkg.metaData 1 x.fn t) (p := (t,.owned)) ⟨rfl,rfl⟩ rfl rfl rfl ?_
    intros
    rfl
  have right : Verified C (x.relocated t) := Open.verified C t _ 1 _ x.checked
  have wire : Resolved (x.client t) (x.relocated t) := by
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact .tail _ (.head _)
  obtain ⟨wf,root,_,exports⟩ := open_world_link_sound left right wire join closed
  exact ⟨wf,root,exports _ (.head _)⟩


def Export.linkedClient (x : Export src entry) (t : Ty) :
    Option {m // ∀ C : Language, checkModuleWf m = true ∧ m.entryFunc = 0 ∧
      Linked {C with machine := closedEnv m} m (x.clientSpec t)} :=
  match hj : linkComponents (x.client t).component (x.relocated t).component with
  | .error _ => none
  | .ok c =>
    match hc : closeComponent c with
    | .error _ => none
    | .ok m => some ⟨m,fun C => x.link C t hj hc⟩

end Sinter.Assurance.Project.Open
