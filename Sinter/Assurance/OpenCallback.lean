/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OpenCalls
import Sinter.Cert.OpenWorldMany

/-! A linked callback, instantiated at a function type. The client forwards
an owned value through an import. Its provider projects argument one,
which is also the unary dispatcher specialization for the identity worker.
We take the returned PAP, pass it a second PAP and invoke the result on a
raw word. The same shared object may stand for both functions. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000
namespace Sinter.Assurance.OpenCallback
open Sinter.Perceus hiding ValRel
open Sinter.Frontend.CicErasureSim hiding Frame Inputs
open Sinter.Ir
open Sinter.Cert.LogicalRelation Sinter.Cert.CompositionalLink
open Sinter.Cert.LogicalRelation.Example (identityCode papBlock papWorld papVal noRoots pap_call)
open OpenArrow

def projectABI : ExternSig :=
  {slot := 0, name := "__sinter_apply_1", params := [.i64,.i64], result := .i64}
def relayABI : ExternSig := {projectABI with slot := 1, name := "relay"}

def relay : SinterFunc :=
  SinterFunc.ofSlots "relay" 2 .i64 #[.i64,.i64,.tok] #[⟨0,1,0,2,2⟩]
    #[.tailCall 0 0 2 2] #[0,1]

def source : List AnfFunDecl :=
  [{name := "project", params := [(0,.owned),(1,.owned)], body := .ret (.var 1)},
   {name := "relay", params := [(0,.owned),(1,.owned)], body := .tailCall 0 [.var 0,.var 1]}]

def spec (t : Ty) (a : ExternSig) : BoundarySig :=
  ⟨a,[(.word64,.owned),(t,.owned)],t,fun k => evalPureModule k ⟨source,a.slot.toNat⟩⟩

def client (t : Ty) : Interface :=
  ⟨⟨[projectABI],[(relayABI,relay)],[],1⟩,[spec t projectABI],[spec t relayABI]⟩
def provider (t : Ty) : Interface :=
  ⟨⟨[],[(projectABI,identityCode)],[],0⟩,[],[spec t projectABI]⟩

def code := image (merge (client .word64).component (provider .word64).component)
def lang : Language :=
  {ctors := fun _ _ => none, captures := fun _ => [], pureCode := emit [false] 0 (.var 0),
   machine := closedEnv code, applySlot := 0}

variable {C : Language} {t : Ty} {W : World} {F : Frame} {e : Environment}

private theorem pair {n vs xs} {a : ExternSig}
    (h : Enter (ValRel C n) (spec t a).params vs xs F W) :
    ∃ p x y, vs = [.scalar x,p] ∧ xs = [x,y] ∧ ValRel C n t p y W := by
  have hv := h.argsRel
  change VectorRel _ _ [.word64,t] _ _ at hv
  cases hv with
  | cons first tail =>
    cases tail with
    | cons second rest =>
      cases rest
      rw [(word_iff ..).mp first]
      exact ⟨_,_,_,rfl,rfl,second⟩

private theorem tick
    (codeAt : e.code.funcs[(0 : UInt16).toNat]? = some identityCode)
    (hn : e.handlers 0 = none) (x y : UInt64) (hi : Array UInt64) (vs : Array ArenaView) :
    e.tick ⟨0,0,0,#[x,y,0],hi,[],vs,[]⟩ = some (.returned y vs []) := by
  obtain ⟨hf,eq⟩ := getElem?_eq_some_iff.mp codeAt
  have hb : (0 : UInt16).toNat < identityCode.blocks.size := by decide
  have op : identityCode.getSlot? (0 : UInt32).toNat = some (.ret .i64 1 2) := rfl
  simp only [Environment.tick,hn,stepState,stepWith,hf,eq,hb,op,↓reduceDIte]
  rfl

theorem projectVerified (C : Language) (t : Ty) : Verified C (provider t) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨rfl,rfl⟩
  intro e installed fuel _ s hs
  obtain rfl := List.mem_singleton.mp hs
  intro credit vs xs F W hi args
  obtain ⟨p,x,y,rfl,rfl,val⟩ := pair args
  obtain ⟨codeAt,hn⟩ := installed (projectABI,identityCode) (by simp [provider])
  change e.code.funcs[(0 : UInt16).toNat]? = some identityCode at codeAt
  let st : ExecState := ⟨0,0,0,#[x,y,0],hi,[],W.views,[]⟩
  have init : start e 0 [x,y] hi W.views = some st := by unfold start; rw [codeAt]; rfl
  cases fuel with
  | zero => exact ⟨st,W,none,init,.timeout rfl args.heap args.frame,trivial⟩
  | succ k =>
    have answer : ValRel {C with machine := e} credit t p y W :=
      val_mono val (future_refl _) (by omega)
    have pay : plus F.kept (ticket t y W) = W.owners := by
      have h := args.transfer
      have free : ticket .word64 x W = empty := by simp [ticket,Ty.raw]
      simp only [spec,charge,List.zip_cons_cons,List.zip_nil_left,List.foldr_cons,
        List.foldr_nil,free,↓reduceIte] at h
      funext z
      simpa [plus,empty] using congrFun h z
    exact ⟨st,W,_,init,.ret rfl args.heap args.frame (tick codeAt hn x y hi _),
      rfl,pay,return_tt answer (.stop _ args.heap args.frame)⟩

private def headState (x y : UInt64) (hi : Array UInt64) (W : World) : ExecState :=
  ⟨1,0,0,#[x,y,0],hi,[],W.views,[]⟩

theorem relayVerified (C : Language) (t : Ty) : Verified C (client t) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨rfl,rfl⟩
  intro e installed fuel imp s hs
  obtain rfl := List.mem_singleton.mp hs
  intro credit vs xs F W hi args
  obtain ⟨p,x,y,rfl,rfl,val⟩ := pair args
  obtain ⟨atRelay,hn⟩ := installed (relayABI,relay) (by simp [client])
  change e.code.funcs[(1 : UInt16).toNat]? = some relay at atRelay
  have init : start e 1 [x,y] hi W.views = some (headState x y hi W) := by
    unfold start; rw [atRelay]; rfl
  have ok := args.heap
  have valid := args.frame
  cases fuel with
  | zero => exact ⟨_,W,none,init,.timeout rfl ok valid,trivial⟩
  | succ k =>
    have sub : Enter (ValRel {C with machine := e} (credit+k))
        (spec t projectABI).params [.scalar x,p] [x,y] F W :=
      ⟨ok,valid,.cons ((word_iff ..).mpr rfl) (.cons
        (val_mono val (future_refl _) (by omega)) .nil),args.transfer,args.lend⟩
    have call := imp k (Nat.lt_succ_self k) (spec t projectABI) (by simp [client])
    have op : relay.getSlot? (0 : UInt32).toNat = some (.tailCall 0 0 2 2) := rfl
    have read : relay.getArgs 0 2 = some [0,1] := rfl
    have step := call.tailCall (credit := credit) (st := headState x y hi W)
      (actual := [0,1]) (off := 0) (count := 2) (tok := 2) sub atRelay hn
      (by change (0 : UInt16).toNat < relay.blocks.size; decide) op read rfl rfl rfl
    rw [← init] at step
    exact step

private theorem assembly : linkComponents (client .word64).component (provider .word64).component =
      .ok (merge (client .word64).component (provider .word64).component) := by witness_refl
private theorem close : closeComponent (merge (client .word64).component (provider .word64).component) = .ok code := by witness_refl

theorem link (t : Ty) :
    checkModuleWf code = true ∧ Linked lang code (spec t relayABI) := by
  have wire : Resolved (client t) (provider t) := by simp [Resolved,client,provider]
  have h := open_world_link_sound (relayVerified lang t) (projectVerified lang t) wire assembly close
  exact ⟨h.1,h.2.2.2 _ (by simp [client])⟩

def shared (i : Nat) := {papBlock with slot := some i}

variable {i : Nat} {w : UInt64}

theorem free (ok : HeapOK W) (loc : W.At w (shared i)) (t : Ty) :
    ticket t w W = empty := by
  have absent : ¬ W.Local w := by
    rintro ⟨b,a,sl⟩
    have := ok.unique _ _ _ loc a
    subst b
    contradiction
  simp [ticket,absent]

def atModule (m : SinterModule) := {lang with machine := closedEnv m}

private theorem identityApply {m : SinterModule} (row : m.funcs[0]? = some identityCode)
    (loc : W.At w (shared i)) (t : Ty) (j : Nat) :
    Apply (atModule m) j (ValRel (atModule m) j) (.arrow t t) papVal w W := by
  intro arg x F pre
  have val : ValRel (atModule m) j t arg x W := by
    cases pre.argsRel with
    | cons _ tail => cases tail with | cons h _ => exact h
  have balance : plus F.kept (ticket t x W) = W.owners := by
    have eq := pre.transfer
    simp only [charge,List.zip_cons_cons,List.zip_nil_left,List.foldr_cons,
      List.foldr_nil,free pre.heap loc,↓reduceIte] at eq
    funext z
    simpa [plus,empty] using congrFun eq z
  let st : ExecState := ⟨0,0,0,#[w,x,0],#[],[],W.views,[]⟩
  have init : start (atModule m).machine (atModule m).applySlot [w,x] #[] W.views = some st := by
    change start (closedEnv m) 0 [w,x] #[] W.views = some st
    unfold start
    change m.funcs[(0 : UInt16).toNat]?.bind _ = _
    rw [show (0 : UInt16).toNat = 0 from rfl,row]
    rfl
  have done (extra n : Nat) : ExpRel (atModule m) j t F W (extra+1)
      (evalPureApply (n+2) (atModule m).pureCode papVal [arg])
      (start (atModule m).machine (atModule m).applySlot [w,x] #[] W.views) := by
    have step : (atModule m).machine.tick st = some (.returned x W.views []) := tick row rfl w x #[] _
    exact ⟨st,W,_,init,.ret rfl pre.heap pre.frame step,rfl,balance,
      return_tt val (.stop _ pre.heap pre.frame)⟩
  have timeout (n : Nat) (lt : n < 2) : ExpRel (atModule m) j t F W 0
      (evalPureApply n (atModule m).pureCode papVal [arg])
      (start (atModule m).machine (atModule m).applySlot [w,x] #[] W.views) := by
    refine ⟨st,W,none,init,.timeout rfl pre.heap pre.frame,?_⟩
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> trivial
  constructor
  · intro fuel _
    match fuel with
    | 0 => exact ⟨0,timeout 0 (by decide)⟩
    | m+1 => exact ⟨2,done m 0⟩
  · intro n _
    match n with
    | 0 => exact ⟨0,timeout 0 (by decide)⟩
    | 1 => exact ⟨0,timeout 1 (by decide)⟩
    | n+2 => exact ⟨1,done 0 n⟩

/-- The specialized dispatcher is parametric in the argument relation,
including arrows with local captures and recursive datatypes. -/
theorem identityAt {m : SinterModule} (row : m.funcs[0]? = some identityCode)
    (loc : W.At w (shared i)) (t : Ty) (k : Nat) :
    ValRel (atModule m) k (.arrow t t) papVal w W := by
  rw [ValRel]
  intro U future
  have atU := future.grows _ _ loc
  have layer (R : Rel) : Layer (atModule m) R (.arrow t t) papVal w U :=
    ⟨0,1,[],shared i,[],identityCode,_,rfl,by decide,by decide,by decide,
      atU,rfl,rfl,rfl,.nil,rfl,row,rfl,rfl,rfl⟩
  exact ⟨layer _,fun j _ => ⟨layer _,identityApply row atU t j⟩⟩

theorem identity (loc : W.At w (shared i)) (t : Ty) (k : Nat) :
    ValRel lang k (.arrow t t) papVal w W :=
  identityAt (m := code) rfl loc t k

def idFn := CicVal.closure false (.var 0) []
def wordFn := Ty.arrow .word64 .word64
def higher := Ty.arrow wordFn wordFn

theorem reference : Related lang.pureCode idFn papVal :=
  .clos .nil ⟨[],rfl⟩

theorem liveWord (x : UInt64) :
    Observed.Live lang.pureCode idFn [papVal,.scalar x] (.scalar x) :=
  .cons (fuel := 1) reference rfl (.cons (fuel := 1) (.scalar x) rfl .nil)

/-- Run the linked export and then both dispatches. The callback argument
is shared, so it also survives the imported call and all later paths. -/
theorem callback {j : Nat} {z : UInt64}
    (ok : HeapOK W) (outer : W.At w (shared i)) (inner : W.At z (shared j))
    (valid : F.Valid W) (roots : F.kept = W.owners) (marker x : UInt64) :
    ∃ u U snaps V,
      evalModule 2 code [marker,w] W.views = some (.returned u U.views snaps) ∧
      Path F W U ∧ Dispatches lang F U u [z,x] V x ∧
      HeapOK V ∧ F.Valid V ∧ F.kept = V.owners := by
  have exported : (spec higher relayABI).source 2 [.scalar marker,papVal] = some papVal := rfl
  obtain ⟨g,need,_,obs,run⟩ := linked (link higher).2 rfl exported (.reference reference)
    (liveWord x) 0
  have args : Enter (ValRel lang (need+2)) (spec higher relayABI).params
      [.scalar marker,papVal] [marker,w] F W := by
    refine ⟨ok,valid,.cons ((word_iff ..).mpr rfl) (.cons (identity outer wordFn _) .nil),
      ?_,fun _ => Nat.zero_le _⟩
    have raw : ticket .word64 marker W = empty := by simp [ticket,Ty.raw]
    simp only [spec,charge,List.zip_cons_cons,List.zip_nil_left,List.foldr_cons,List.foldr_nil,
      raw,free ok outer,↓reduceIte,roots]
    rfl
  have actuals : Inputs lang F W higher [papVal,.scalar x] [z,x] .word64 := by
    refine .cons ?_ (.word .nil x)
    intro U path
    have atU := path.summary.2.2.2.2.frame _ _ inner (.shared inner (i := j) rfl)
    exact ⟨free path.summary.2.2.1 atU _,identity atU .word64⟩
  obtain ⟨u,U,snaps,V,y,ev,path,ds,res⟩ := run args actuals
  have eq : g = .scalar x := by
    cases obs with
    | reference h => cases h; rfl
  have same := PureVal.scalar.inj (eq.symm.trans ((word_iff ..).mp res.value))
  subst y
  refine ⟨u,U,snaps,V,ev,path,ds,res.heap,res.valid,?_⟩
  have pay := res.paid
  simp [ticket,Ty.raw] at pay
  exact pay


theorem heap : HeapOK papWorld := by
  obtain ⟨_,_,_,_,_,trace,_⟩ := pap_call 0 0
  exact trace.path.summary.1

/-- The value returned by the *second* machine execution is the pointer
passed to the third. The heap is inhabited and no abstract relation or
fuel assumption remains. -/
theorem execute (marker x : UInt64) :
    ∃ u us vs v a b k n last snaps,
      evalModule 2 code [marker,128] papWorld.views = some (.returned u us snaps) ∧
      evalModule k {code with entryFunc := 0} [u,128] us = some (.returned v vs a) ∧
      evalModule n {code with entryFunc := 0} [v,x] vs = some (.returned x last b) := by
  have atW : papWorld.At 128 (shared 0) := by simp [World.At,papWorld,shared,papBlock]
  have valid : noRoots.Valid papWorld := ⟨fun _ => Nat.le_refl _,fun _ => Nat.zero_le _⟩
  obtain ⟨u,U,snaps,_,first,_,ds,_⟩ := callback heap atW atW valid rfl marker x
  cases ds with
  | cons h tail =>
    cases tail with
    | cons g done =>
      cases done
      obtain ⟨k,a,second⟩ := h.closed (m := code) rfl
      obtain ⟨n,b,third⟩ := g.closed (m := code) rfl
      exact ⟨u,U.views,_,_,a,b,k,n,_,snaps,first,second,third⟩

/-- The specialized dispatcher and its source disagree at equal fuel. -/
theorem unequalFuel (x : UInt64) :
    evalPureApply 1 lang.pureCode papVal [.scalar x] = none ∧
    evalPureApply 2 lang.pureCode papVal [.scalar x] = some (.scalar x) ∧
    evalModule 1 {code with entryFunc := 0} [128,x] papWorld.views =
      some (.returned x papWorld.views []) := by
  refine ⟨rfl,rfl,?_⟩
  rw [← eval_closed,eval_start]
  have init : start (closedEnv code) 0 [128,x] #[] papWorld.views =
      some ⟨0,0,0,#[128,x,0],#[],[],papWorld.views,[]⟩ := rfl
  rw [init,Option.bind_some,Environment.run,tick (e := closedEnv code) rfl rfl]

end Sinter.Assurance.OpenCallback
