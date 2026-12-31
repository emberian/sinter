/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.ThinLinkSound
import Sinter.Cert.TaggedEnter
import Sinter.Cert.ObservedTail
import Sinter.Assurance.OpenProjection

/-! Open interfaces for separately compiled unary workers. The semantic
certificate inspects the final SSA, after pruning and object placement. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.ThinProjection
open Sinter.Ir Sinter.Cert Sinter.Perceus Sinter.Object LogicalRelation CompositionalLink
open Project.Open

def wrapper (i : UInt16) (f : SinterFunc) (dep : BoundarySig) : BoundarySig :=
  {dep with abi := symbol i f, source := fun k vs =>
    match k with
    | 0 | 1 => none
    | n+2 => dep.source n vs}

def client (i : UInt16) (f : SinterFunc) (dep : BoundarySig) : Interface :=
  ⟨⟨[dep.abi],[(symbol i f,f)],[],i⟩,[dep],[wrapper i f dep]⟩

def forwards (f : SinterFunc) (target : UInt16) :=
  decide (f.numRegs = 2 ∧ f.blocks[0]? = some ⟨0,2,0,1,1⟩ ∧ f.getArgs 0 1 = some [0] ∧
    f.getSlot? 0 = some (.observePt 100 1) ∧ f.getSlot? 1 = some (.tailCall target 1 1 1) ∧
    f.getArgs 1 1 = some [0])

/-- Neither the callee's body nor its step count is available to the caller. -/
theorem client_verified (C : Language) (i : UInt16) (f : SinterFunc) (dep : BoundarySig)
    (unary : dep.params.length = 1) (check : forwards f dep.abi.slot = true) :
    Verified C (client i f dep) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨by change [ValTy.i64] = List.replicate dep.params.length .i64; rw [unary]; rfl,rfl⟩
  intro e installed fuel imp s hs
  obtain rfl := List.mem_singleton.mp hs
  intro credit vs xs F W hi args
  have vec := args.argsRel
  change VectorRel _ _ (dep.params.map Prod.fst) _ _ at vec
  obtain ⟨x,rfl⟩ : ∃ x, xs = [x] := by
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp unary
    rw [hp] at vec
    cases vec with
    | cons _ tail => cases tail; exact ⟨_,rfl⟩
  obtain ⟨row,plain⟩ := installed (symbol i f,f) (.head _)
  change e.code.funcs[i.toNat]? = some f at row
  change e.handlers i = none at plain
  obtain ⟨regs,blk,params,obs,tail,actual⟩ := of_decide_eq_true check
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
  cases fuel with
  | zero => exact ⟨st,W,none,init,.timeout rfl ok valid,trivial⟩
  | succ k =>
    cases k with
    | zero => exact ⟨st,W,none,init,.next rfl first allowed (.inl rfl) idle
        (.timeout rfl ok valid),trivial⟩
    | succ n =>
      have sub : Enter (ValRel {C with machine := e} (credit+n)) dep.params vs [x] F W :=
        ⟨ok,valid,(heap_mono ⟨ok,vec⟩ (future_refl _) ok (by omega)).2,args.transfer,args.lend⟩
      have call := imp n (by omega) dep (.head _)
      obtain ⟨s,U,out,h,path,reply⟩ := call.observedTail (st := after) (actual := [0])
        (off := 1) (count := 1) (tok := 1) (credit := credit) (f := f) sub row plain
        room tail actual rfl rfl
      cases h
      exact ⟨st,U,out,init,.next rfl first allowed (.inl rfl) idle path,reply⟩


/-- Each edge carries the entire semantic contract of the next export.
The generated specification uses one observation step and one control
step per row, including the terminal return. -/
structure Route (i : UInt16) (t : Ty) where
  spec : BoundarySig
  api : List Interface
  cost : Nat
  slot : spec.abi.slot = i
  args : spec.params = [(t,.owned)]
  result : spec.result = t
  returns : ∀ x, spec.source cost [x] = some x
  verified : ∀ C A, A ∈ api → Verified C A
  head : spec ∈ api.flatMap Interface.exports
  closed : ∀ s ∈ api.flatMap Interface.imports, s ∈ api.flatMap Interface.exports

def leaf (i : UInt16) (f : SinterFunc) (t : Ty) (ok : shape f = true) : Route i t :=
  let d : Project.Metadata := ⟨f.name,2,none⟩
  ⟨boundary d i f t,[component d i f t],2,rfl,rfl,rfl,fun _ => rfl,
    by intro C A h; obtain rfl := List.mem_singleton.mp h; exact verified C t d i f ok,
    .head _, by intro s hs; cases hs⟩

def prepend {i t} (s : Route i t) (j : UInt16) (f : SinterFunc)
    (ok : forwards f i = true) : Route j t := by
  refine ⟨wrapper j f s.spec,client j f s.spec :: s.api,s.cost+2,rfl,
    s.args,s.result,s.returns,?_,.head _,?_⟩
  · intro C A ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact client_verified C j f s.spec (by rw [s.args]; rfl) (by rw [s.slot]; exact ok)
    exact s.verified C A h
  · intro a ha
    change a ∈ s.spec :: s.api.flatMap Interface.imports at ha
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp ha with rfl | h
    · exact s.head
    exact s.closed _ h

def infer (m : SinterModule) (t : Ty) : Nat → (i : UInt16) → Option (Route i t)
  | 0, _ => none
  | n+1, i => do
    let f ← m.funcs[i.toNat]?
    if h : shape f then
      return leaf i f t h
    else
      let .tailCall dep .. ← f.getSlot? 1 | none
      if ok : forwards f dep then
        let s ← infer m t n dep
        return prepend s i f ok
      else none

private theorem injective {xs : List BoundarySig} (unique : (xs.map BoundarySig.abi).Nodup)
    {a b : BoundarySig} (ha : a ∈ xs) (hb : b ∈ xs) (eq : a.abi = b.abi) : a = b := by
  induction xs with
  | nil => contradiction
  | cons s rest ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp ha with rfl | aRest <;> rcases List.mem_cons.mp hb with rfl | bRest
    · rfl
    · exact False.elim (unique.1 (eq.symm ▸ List.mem_map_of_mem bRest))
    · exact False.elim (unique.1 (eq ▸ List.mem_map_of_mem aRest))
    · exact ih unique.2 aRest bRest

variable {abi : ThinLink.EntryABI} {inputs : List ByteArray} {name : Frontend.KName}
  {img : ThinLink.Image} {t : Ty}

def Route.accepts {i} (r : Route i t) (m : SinterModule) :=
  decide ((r.api.flatMap Interface.exports).map BoundarySig.abi).Nodup &&
    checkInstalled m (r.api.map Interface.component)

/-- The behavior of the actual linked entry is obtained by instantiating
the open assumptions on each call at the smaller budget. -/
theorem Route.linked (r : Route img.ir.entryFunc t)
    (h : ThinLink.linkMods abi inputs name = some img) (ok : r.accepts img.ir = true)
    (C : Language) :
    Linked {C with machine := closedEnv img.ir} img.ir r.spec := by
  obtain ⟨nodup,installed⟩ := Bool.and_eq_true_iff.mp ok
  have wire : Compatible C (r.api.flatMap Interface.imports) (r.api.flatMap Interface.exports) :=
    Compatible.of_eq (fun a ha _ hb eq =>
      injective (of_decide_eq_true nodup) hb (r.closed a ha) eq)
  exact (thinLink_sound h (r.verified C) wire installed).2 r.spec r.head

/-- Turn the linked specification into a concrete SSA evaluation.
The return is observed through the caller's relation, including its
settled ownership count. No run of the target is an input. -/
theorem Route.answer (r : Route img.ir.entryFunc .tagged63)
    (h : ThinLink.linkMods abi inputs name = some img) (ok : r.accepts img.ir = true)
    {W : World} (heap : HeapOK W) {x : UInt64} (small : x.toNat < 2^63) :
    ∃ U log, evalModule r.cost img.ir [tagScalar x] W.views =
      some (.returned (tagScalar x) U.views log) ∧ HeapOK U ∧ U.owners = W.owners ∧
      Preserves (retained W) W U := by
  let C : Language := ⟨fun _ _ => none,fun _ => [],[],closedEnv img.ir,0⟩
  have enter : Enter (ValRel C (0+r.cost)) r.spec.params [.scalar x] [tagScalar x] (retained W) W := by
    rw [r.args]
    exact tagged_enter heap small
  obtain ⟨_,U,out,_,_,ev,post,valid,pres,_⟩ :=
    (r.linked h ok C).execution r.cost 0 _ _ _ _ enter
  rw [r.slot] at ev
  rw [r.returns,r.result] at post
  match out with
  | none | some (.next _) | some (.trapped ..) => contradiction
  | some (.returned w vs log) =>
    obtain ⟨rfl,paid,tt⟩ := post
    obtain rfl := observe_tagged tt
    rw [tagged_ticket valid] at paid
    exact ⟨U,log,ev,valid,paid.symm,pres⟩

end Sinter.Assurance.ThinProjection
