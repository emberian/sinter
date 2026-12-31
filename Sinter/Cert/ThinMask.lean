/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.ThinLinkSound
import Sinter.Perceus.TaggedWord

/-! A linked natural-number mask contains a call to the boxed arithmetic
runtime. The tagged boundary makes the other branch sufficient, without
removing or rewriting the slow path in the installed image. -/

set_option autoImplicit false
namespace Sinter.Cert.LogicalRelation
open Sinter.Ir Sinter.Perceus Sinter.Cert.CompositionalLink Sinter.Object

/-- A sequence of steps on an unchanged heap, ending in a return. The
index counts the instructions before the return. -/
inductive StableTrace (e : Environment) (W : World) (y : UInt64) (snaps : List ObserveSnap) :
    Nat → ExecState → Prop where
  | ret {st : ExecState} : st.arenas = W.views → st.snaps = snaps →
      e.tick st = some (.returned y W.views snaps) → StableTrace e W y snaps 0 st
  | next {k : Nat} {s t : ExecState} : s.arenas = W.views → e.tick s = some (.next t) →
      Allowed W W e s → StableTrace e W y snaps k t → StableTrace e W y snaps (k+1) s

theorem StableTrace.trace {e W y snaps n st F} (steps : StableTrace e W y snaps n st)
    (ok : HeapOK W) (valid : F.Valid W) (fuel : Nat) :
    Trace e F fuel st W W (if n < fuel then some (.returned y W.views snaps) else none) := by
  have idle : Transition F W W := ⟨ok,ok,valid,valid,.refl ..,.inl rfl,
    fun _ => ⟨rfl,rfl⟩,fun _ l n => (n l).elim⟩
  induction steps generalizing fuel with
  | ret arenas eq tick =>
    subst snaps
    cases fuel with
    | zero => exact .timeout arenas ok valid
    | succ k => exact .ret arenas ok valid tick
  | next arenas tick allow _ ih =>
    cases fuel with
    | zero => exact .timeout arenas ok valid
    | succ k =>
      simp only [Nat.succ_lt_succ_iff]
      exact .next arenas tick allow (.inl rfl) idle (ih k)

namespace ThinMask

def slots (mask : UInt64) (helper : UInt16) : List SinterSlot :=
  [.observePt 100 1, .aluImm .and64 3 0 (tagScalar mask).toUInt32, .aluImm .and64 4 0 1,
   .aluImm .add64 5 3 0, .brCond 4 2 2 1 1 0 0 1, .const64 .i64 2 (tagScalar mask),
   .call .i64 9 10 helper 3 2 6, .br 2 5 1 10, .ret .i64 7 8]

def worker (name : String) (mask : UInt64) (helper : UInt16) : SinterFunc :=
  { SinterFunc.ofSlots name 1 .i64
      #[.i64,.tok,.i64,.i64,.i64,.i64,.tok,.i64,.tok,.i64,.tok]
      #[⟨0,5,0,1,1⟩,⟨5,8,1,0,6⟩,⟨8,9,1,1,8⟩]
      (slots mask helper).toArray #[0,7,5,0,2,9] with nativeOrder := #[0,2,1] }

def immediate (mask : UInt64) :=
  UInt64.ofBitVec ((tagScalar mask).toUInt32.toBitVec.signExtend 64)

private def regs (x : UInt64) : Array UInt64 := #[tagScalar x,0,0,0,0,0,0,0,0,0,0]

private def beginAt (id : UInt16) (x : UInt64) (hi : Array UInt64) (W : World) : ExecState :=
  ⟨id,0,0,regs x,hi,[],W.views,[]⟩

private def logAt (id : UInt16) (x : UInt64) : List ObserveSnap := [⟨100,id,0,0,regs x⟩]

set_option maxHeartbeats 1200000 in
private theorem fast {name : String} {id helper : UInt16} {e : Environment} {mask : UInt64}
    (fits : immediate mask = tagScalar mask)
    (code : e.code.funcs[id.toNat]? = some (worker name mask helper))
    (plain : e.handlers id = none)
    (W : World) (x : UInt64) (hi : Array UInt64) :
    StableTrace e W (tagScalar (x &&& mask)) (logAt id x) 5 (beginAt id x hi W) := by
  let f := worker name mask helper
  have decode : f.decodeAllSlots = some (slots mask helper) := rfl
  have read := SinterFunc.getSlot?_eq_getElem? decode
  have op0 : f.getSlot? (0 : UInt32).toNat = some (.observePt 100 1) := read 0
  have op1 : f.getSlot? (1 : UInt32).toNat =
      some (.aluImm .and64 3 0 (tagScalar mask).toUInt32) := read 1
  have op2 : f.getSlot? (2 : UInt32).toNat = some (.aluImm .and64 4 0 1) := read 2
  have op3 : f.getSlot? (3 : UInt32).toNat = some (.aluImm .add64 5 3 0) := read 3
  have op4 : f.getSlot? (4 : UInt32).toNat = some (.brCond 4 2 2 1 1 0 0 1) := read 4
  have op8 : f.getSlot? (8 : UInt32).toNat = some (.ret .i64 7 8) := read 8
  have b0 : (0 : UInt16).toNat < f.blocks.size := Nat.zero_lt_succ 2
  have b2 : (2 : UInt16).toNat < f.blocks.size := Nat.lt_succ_self 2
  let a := tagScalar x
  let y := a &&& immediate mask
  let b := a &&& 1
  let t := logAt id x
  let s1 : ExecState := ⟨id,0,1,regs x,hi,[],W.views,t⟩
  let s2 : ExecState := ⟨id,0,2,#[a,0,0,y,0,0,0,0,0,0,0],hi,[],W.views,t⟩
  let s3 : ExecState := ⟨id,0,3,#[a,0,0,y,b,0,0,0,0,0,0],hi,[],W.views,t⟩
  let s4 : ExecState := ⟨id,0,4,#[a,0,0,y,1,y,0,0,0,0,0],hi,[],W.views,t⟩
  let s5 : ExecState := ⟨id,2,8,#[a,0,0,y,1,y,0,y,0,0,0],
    bindParamsHi 11 hi [7] [rdReg hi 5],[],W.views,t⟩
  change e.code.funcs[id.toNat]? = some f at code
  obtain ⟨hf,ef⟩ := Array.getElem?_eq_some_iff.mp code
  refine .next (t := s1) rfl ?_ ?_ (.next (t := s2) rfl ?_ ?_
    (.next (t := s3) rfl ?_ ?_ (.next (t := s4) rfl ?_ ?_
      (.next (t := s5) rfl ?_ ?_ (.ret rfl rfl ?_)))))
  all_goals
    simp only [beginAt,s1,s2,s3,s4,s5,Allowed,current,code,Option.bind_some,
      Environment.tick,plain,stepState,stepWith,hf,ef,b0,b2,op0,op1,op2,op3,op4,op8,↓reduceDIte]
    try exact True.intro
  · witness_refl
  · witness_refl
  · witness_refl
  · have bit : b = 1 := beq_iff_eq.mp (isTaggedScalar_tagScalar x)
    rw [bit]
    change some (StepOutcome.next ⟨id,0,4,#[a,0,0,y,1,y+0,0,0,0,0,0],hi,[],W.views,t⟩) = _
    rw [UInt64.add_zero]
  · witness_refl
  · have result : y = tagScalar (x &&& mask) := by
      unfold y a
      rw [fits,(tagged_bits x mask).1]
    rw [← result]
    witness_refl

def program (name : String) (mask : UInt64) : AnfModule :=
  ⟨[{name,params := [(0,.borrowed)],
     body := .letVal 1 (.prim .bitAnd (.var 0) (.scalar mask)) (.ret (.var 1))}],0⟩

/-- Four extra steps account for observation, tag check, copy and
branch. The ANF primitive and return account for the remaining two. -/
def spec (id : UInt16) (name : String) (mask : UInt64) : BoundarySig :=
  ⟨{slot := id, name, params := [.i64], result := .i64},
   [(.tagged63,.borrowed)], .tagged63, fun fuel => evalPureModule (fuel-4) (program name mask)⟩

def api (id : UInt16) (name : String) (mask : UInt64) (helper : UInt16) : Interface :=
  let s := spec id name mask
  ⟨⟨[],[(s.abi,worker name mask helper)],[],id⟩,[],[s]⟩

variable {id helper : UInt16} {name : String} {mask : UInt64} {C : Language}

private theorem value {x : UInt64} {n W} (small : x.toNat < 2^63) :
    ValRel C n .tagged63 (.scalar x) (tagScalar x) W := by
  rw [ValRel]
  exact fun _ _ => ⟨⟨x,rfl,small,rfl⟩,fun _ _ => ⟨⟨x,rfl,small,rfl⟩,trivial⟩⟩

private theorem no_ticket {W : World} (ok : HeapOK W) (x : UInt64) :
    ticket .tagged63 (tagScalar x) W = empty := by
  have outside : ¬ W.Local (tagScalar x) := by
    rintro ⟨b,h,_⟩
    have align := (ok.bounds _ _ h).2.1
    rw [tagged_nat] at align
    omega
  simp [ticket,outside]

private theorem source (fuel : Nat) (x : UInt64) :
    (spec id name mask).source fuel [.scalar x] =
      if 5 < fuel then some (.scalar (x &&& mask)) else none := by
  match fuel with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | i+6 =>
    rw [ite_eq_left (by omega)]
    witness_refl

theorem verified (C : Language) (fits : immediate mask = tagScalar mask) :
    Verified C (api id name mask helper) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨rfl,rfl⟩
  intro e installed fuel _ s hs
  have eq : s = spec id name mask := List.mem_singleton.mp hs
  subst s
  intro credit vs xs F W hi args
  have vec := args.argsRel
  change VectorRel _ _ [.tagged63] _ _ at vec
  obtain ⟨x,rfl,rfl,small⟩ :
      ∃ x : UInt64, vs = [.scalar x] ∧ xs = [tagScalar x] ∧ x.toNat < 2^63 := by
    cases vec with
    | cons h tail =>
      cases tail
      rw [ValRel] at h
      obtain ⟨x,rfl,small,rfl⟩ := (h W (future_refl W)).1
      exact ⟨x,rfl,rfl,small⟩
  obtain ⟨code,plain⟩ := installed ((spec id name mask).abi, worker name mask helper)
    (List.mem_cons_self ..)
  change e.code.funcs[id.toNat]? = some (worker name mask helper) at code
  have init : start e id [tagScalar x] hi W.views = some (beginAt id x hi W) := by
    unfold start
    rw [code]
    witness_refl
  have trace := (fast fits code plain W x hi).trace args.heap args.frame fuel
  refine ⟨_,W,_,init,trace,?_⟩
  rw [source]
  split
  · change W.views = W.views ∧ plus F.kept (ticket .tagged63 (tagScalar (x &&& mask)) W) = W.owners ∧
      TT _ .tagged63 F W W (.scalar (x &&& mask)) (tagScalar (x &&& mask))
    rw [no_ticket args.heap]
    refine ⟨rfl,args.transfer, return_tt (value ?_) (.stop _ args.heap args.frame)⟩
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left small
  · trivial

theorem linked {abi inputs entry i} (C : Language)
    (link : ThinLink.linkMods abi inputs entry = some i)
    (fits : immediate mask = tagScalar mask)
    (rows : checkInstalled i.ir [(api id name mask helper).component] = true) :
    Linked {C with machine := closedEnv i.ir} i.ir (spec id name mask) := by
  have checked : ∀ A ∈ [api id name mask helper], Verified C A := by
    intro A hA
    obtain rfl := List.mem_singleton.mp hA
    exact verified C fits
  have wire : Compatible C ([api id name mask helper].flatMap Interface.imports)
      ([api id name mask helper].flatMap Interface.exports) := by
    intro t ht
    cases ht
  exact (thinLink_sound link checked wire rows).2 _ (List.mem_cons_self ..)

/-- Discover the relocated helper operand in the entry procedure, then
compare the entire expected row, including the slow branch. -/
def check (m : SinterModule) (name : String) (mask : UInt64) : Bool :=
  immediate mask == tagScalar mask &&
    match m.funcs[m.entryFunc.toNat]?.bind (·.getSlot? 6) with
    | some (.call _ _ _ j ..) => checkInstalled m [(api m.entryFunc name mask j).component]
    | _ => false

theorem check_sound {abi inputs entry i} (C : Language)
    (link : ThinLink.linkMods abi inputs entry = some i)
    (accepted : check i.ir name mask = true) :
    Linked {C with machine := closedEnv i.ir} i.ir (spec i.ir.entryFunc name mask) := by
  obtain ⟨fits,rows⟩ := Bool.and_eq_true_iff.mp accepted
  split at rows
  · exact linked C link (beq_iff_eq.mp fits) rows
  · contradiction

/-- Run the object linker and return the checked entry together with its
semantic contract. The placement and immediate are checked
on the final module, after runtime slicing and SSA relocation. -/
def certify (abi : ThinLink.EntryABI) (inputs : List ByteArray) (entry : Sinter.Frontend.KName)
    (name : String) (mask : UInt64) :
    Option {i : ThinLink.Image // ∀ C : Language,
      Linked {C with machine := closedEnv i.ir} i.ir (spec i.ir.entryFunc name mask)} :=
  match link : ThinLink.linkMods abi inputs entry with
  | none => none
  | some i =>
    if accepted : check i.ir name mask then
      some ⟨i,fun C => check_sound C link accepted⟩
    else none

private theorem observe {credit x y F W U}
    (h : TT (ValRel C credit) .tagged63 F W U (.scalar x) y) : y = tagScalar x := by
  let K := fun v : PureVal => ∃ z, v = .scalar z ∧ tagScalar z = tagScalar x
  have test : ContRel C credit .tagged63 F W K (fun _ w => w = tagScalar x) := by
    intro V _ v w hv
    rw [ValRel] at hv
    obtain ⟨z,rfl,_,rfl⟩ := (hv V (future_refl V)).1
    simp [K]
  exact (h _ _ test).mp ⟨_,rfl,rfl⟩

/-- A concrete entry observation for every unboxed input on every valid
heap. The private frame retains all original roots throughout the call. -/
theorem answer {abi inputs entry i} {W : World} (C : Language)
    (link : ThinLink.linkMods abi inputs entry = some i)
    (accepted : check i.ir name mask = true)
    (ok : HeapOK W) (x : UInt64) (small : x.toNat < 2^63) (n : Nat) :
    ∃ U snaps, evalModule (n+6) i.ir [tagScalar x] W.views =
        some (.returned (tagScalar (x &&& mask)) U.views snaps) ∧
      HeapOK U ∧ Preserves ⟨W.owners,empty,0⟩ W U := by
  let D := { C with machine := closedEnv i.ir }
  let F : Frame := ⟨W.owners,empty,0⟩
  have args : Enter (ValRel D (0+(n+6))) (spec i.ir.entryFunc name mask).params
      [.scalar x] [tagScalar x] F W := by
    refine ⟨ok,⟨fun _ => Nat.le_refl _,fun _ => Nat.zero_le _⟩,
      .cons (value small) .nil,rfl,?_⟩
    simp [spec,charge,no_ticket ok,F,plus,empty,Fits]
  obtain ⟨_,U,out,_,_,ev,post,heap,keep,_⟩ :=
    (check_sound C link accepted).execution (n+6) 0 _ _ _ _ args
  change evalModule (n+6) i.ir [tagScalar x] W.views = out at ev
  rw [source,ite_eq_left (by omega)] at post
  match out with
  | none | some (.next _) | some (.trapped ..) => contradiction
  | some (.returned y views snaps) =>
    obtain ⟨rfl,_,tt⟩ := post
    have result := observe tt
    subst y
    exact ⟨_,_,ev,heap,keep⟩

end ThinMask
end Sinter.Cert.LogicalRelation
