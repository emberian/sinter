/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OpenCapture
import Sinter.Perceus.TaggedWord

/-! A single-target addition dispatcher for the immediate Nat domain.
It loads the actual PAP capture and preserves the surrounding heap.
The domain condition matters because an overflowing Nat becomes boxed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
namespace Sinter.Assurance.CaptureDispatch
open Sinter.Perceus hiding ValRel
open Sinter.Ir Sinter.Ir.Slab Sinter.Cert Sinter.Cert.LogicalRelation
open Sinter.Cert.CompositionalLink Erasure Erasure.Production OpenArrow

def add : SinterFunc :=
  SinterFunc.ofSlots "__sinter_apply_1" 2 .i64 #[.i64,.i64,.tok,.i64,.i64,.i64] #[⟨0,4,0,2,2⟩]
    #[.sliceLoad .w64 true 3 0 0 2 16, .aluImm .sub64 4 3 1,
      .alu .add64 5 4 1, .ret .i64 5 2] #[0,1]

def program : SinterModule := {funcs := #[add],entryFunc := 0}
theorem checked : checkModuleWf program = true := by witness_refl

def lang (mode : Capture) : Language :=
  {ctors := fun _ _ => none, captures := fun _ => [.tagged63],
   pureCode := (output mode.env).funcs, machine := closedEnv program, applySlot := 0}

def word (n : Nat) := tagScalar n.toUInt64

def pap (x i : Nat) : LogicalRelation.Block :=
  {tag := closureObjTag, scan := [packPapMeta 1 2 1,word x], raw := [], slot := some i}

variable {W : World} {F : Frame} {x y i : Nat} {w : UInt64}

private theorem run (ok : HeapOK W) (valid : F.Valid W) (loc : W.At w (pap x i)) (y : Nat) :
    ∃ s, start (closedEnv program) 0 [w,word y] #[] W.views = some s ∧
      Trace (closedEnv program) F 4 s W W (some (.returned (word (x+y)) W.views [])) := by
  let e := closedEnv program
  have hf : (0 : UInt16).toNat < e.code.funcs.size := by decide
  have he : e.code.funcs[(0 : UInt16).toNat] = add := rfl
  have hb : (0 : UInt16).toNat < add.blocks.size := by decide
  have hn : e.handlers 0 = none := rfl
  obtain ⟨hv,hv'⟩ := getElem?_eq_some_iff.mp ok.arena
  have view : (0 : UInt16).toNat < W.views.size := hv
  have eq : W.views[(0 : UInt16).toNat] = W.heap := hv'
  obtain ⟨_,mask⟩ := ok.mask
  have bound := (ok.bounds _ _ loc).2.2.1
  change w.toNat + 24 ≤ _ at bound
  obtain ⟨off,_,read,_⟩ := DirectHeap.direct_word W.heap w 16 0
    (ok.spatial _ _ ok.arena).1 mask bound
  have load : W.heap.readMasked .w64 true w 16 = word x :=
    read.trans (ok.image _ _ loc 2 (word x) rfl).1
  let bank := wrRegHi 6 #[] 3 0
  let s : ExecState := ⟨0,0,0,#[w,word y,0,0,0,0],#[],[],W.views,[]⟩
  let a : ExecState := ⟨0,0,1,#[w,word y,0,word x,0,0],bank,[],W.views,[]⟩
  let b : ExecState := ⟨0,0,2,#[w,word y,0,word x,word x - 1,0],bank,[],W.views,[]⟩
  let c : ExecState := ⟨0,0,3,#[w,word y,0,word x,word x - 1,word x - 1 + word y],
    bank,[],W.views,[]⟩
  have op : add.getSlot? (0 : UInt32).toNat = some (.sliceLoad .w64 true 3 0 0 2 16) := rfl
  have first : e.tick s = some (.next a) := by
    simp only [s,Environment.tick,hn,stepState,stepWith,hf,he,hb,op,view,eq,↓reduceDIte]
    change some (StepOutcome.next ⟨0,0,1,#[w,word y,0,W.heap.readMasked .w64 true w 16,0,0],
      bank,[],W.views,[]⟩) = _
    rw [load]
  have allow : Allowed W W e s := by
    have slot : current e s = some (.sliceLoad .w64 true 3 0 0 2 16) := by witness_refl
    rw [Allowed,slot]
    refine ⟨W.heap,ok.arena,.inl (.inr ⟨w,_,loc,?_⟩)⟩
    change w.toNat ≤ W.heap.maskedOff w 16 ∧ W.heap.maskedOff w 16 + 8 ≤ w.toNat + 24
    rw [off]
    change w.toNat ≤ w.toNat + 16 ∧ w.toNat + 16 + 8 ≤ w.toNat + 24
    omega
  have idle : Transition F W W :=
    ⟨ok,ok,valid,valid,.refl ..,.inl rfl,fun _ => ⟨rfl,rfl⟩,fun _ l n => (n l).elim⟩
  have sum : word (x+y) = word x - 1 + word y := by
    unfold word
    rw [tagged_add]
    apply congrArg tagScalar
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add]
    simp only [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    omega
  have allowA : Allowed W W e a := by
    have slot : current e a = some (.aluImm .sub64 4 3 1) := by witness_refl
    rw [Allowed,slot]; trivial
  have allowB : Allowed W W e b := by
    have slot : current e b = some (.alu .add64 5 4 1) := by witness_refl
    rw [Allowed,slot]; trivial
  have stepA : e.tick a = some (.next b) := by witness_refl
  have stepB : e.tick b = some (.next c) := by witness_refl
  have stepC : e.tick c = some (.returned (word x - 1 + word y) W.views c.snaps) := by witness_refl
  rw [sum]
  exact ⟨s,rfl,.next rfl first allow (.inl rfl) idle
    (.next (t := b) rfl stepA allowA (.inl rfl) idle
      (.next (t := c) rfl stepB allowB (.inl rfl) idle (.ret rfl ok valid stepC)))⟩

private theorem layout (mode : Capture) :
    ∀ fuel v x, evalPureModule fuel (output mode.env) [.nat x] = some v →
      v = .ctor 1 [.pap 1 2 [.nat x]] := by
  have body : ((output mode.env).funcs[(output mode.env).entryFunc]?).map
      (fun d => (d.params,d.body)) = some ([(0,.owned)],Erasure.Closure.build 1 2 2 4 1 [0]) := by
    cases mode <;> witness_refl
  obtain ⟨d,worker,shape⟩ := Option.map_eq_some_iff.mp body
  obtain ⟨params,code⟩ := Prod.mk.inj shape
  intro fuel v x ev
  unfold evalPureModule at ev
  rw [worker] at ev
  simp only [params,code] at ev
  match fuel with
  | 0 | 1 | 2 => contradiction
  | _+3 => cases ev; rfl

private theorem immediate (n : Nat) (lt : n < 2^62) (C : Language) (k : Nat) :
    ValRel C k .tagged63 (.nat n) (word n) W := by
  have repr : PureVal.nat n = .scalar n.toUInt64 := by
    simp [PureVal.nat,NatPayload.encode,Runtime.BigNat.limit,lt,PureVal.ofPayload]
  have small : n.toUInt64.toNat < 2^63 := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    omega
  rw [ValRel]
  exact fun _ _ => ⟨⟨_,repr,small,rfl⟩,fun _ _ => ⟨⟨_,repr,small,rfl⟩,trivial⟩⟩

/-- The worker used by each actual compilation and the four-instruction
dispatcher agree for all small sums, at every output credit. The frame
retains all local roots. The shared PAP transfers no local token. -/
theorem execute (mode : Capture) (small : x+y < 2^62) (ok : HeapOK W)
    (valid : F.Valid W) (kept : F.kept = W.owners) (loc : W.At w (pap x i)) (k : Nat) :
    let p := output mode.env
    let f := PureVal.pap 1 2 [.nat x]
    ∃ fuel n rv heap,
      evalPureModule fuel p [.nat x] = some (.ctor 1 [f]) ∧
      Owned (perceusCompileModule p) [.nat x] (.ctor 1 [f]) rv heap ∧
      evalPureApply n p.funcs f [.nat y] = some (.nat (x+y)) ∧
      evalModule 4 program [w,word y] W.views = some (.returned (word (x+y)) W.views []) ∧
      ExpRel (lang mode) k .tagged63 F W 4 (evalPureApply n p.funcs f [.nat y])
        (start (closedEnv program) 0 [w,word y] #[] W.views) := by
  intro p f
  obtain ⟨v,g,fuel,n,rv,heap,ev,owned,read,call,_⟩ := capture mode x y (lang mode) rfl
  obtain rfl := layout mode _ _ _ ev
  have same : g = f := (Option.some.inj read).symm
  subst g
  obtain ⟨s,init,trace⟩ := run ok valid loc y
  have entry : evalModule 4 program [w,word y] W.views =
      some (.returned (word (x+y)) W.views []) := by
    rw [show program = {program with entryFunc := 0} from rfl,← eval_closed,eval_start,init]
    exact trace.run
  have noRoot : ¬ W.Local (word (x+y)) := by
    rintro ⟨_,h,_⟩
    have align := (ok.bounds _ _ h).2.1
    rw [word,tagged_nat] at align
    omega
  have paid : plus F.kept (ticket .tagged63 (word (x+y)) W) = W.owners := by
    simp [ticket,noRoot,kept]
    rfl
  refine ⟨fuel,n,rv,heap,ev,owned,call,entry,?_⟩
  change ExpRel _ _ _ _ _ _ (evalPureApply n (lang mode).pureCode _ _) _
  rw [call]
  exact ⟨s,W,_,init,trace,rfl,paid,return_tt (immediate _ small _ _) trace.path⟩

/-! A shared PAP with a real captured payload. -/

def view : ArenaView :=
  ⟨0x100000,255,256,ByteArray.mk (Array.replicate 128 0 ++
    #[0,0,0,0,254,255,2,0, 3,0,4,0,2,0,0,0, 85,0,0,0,0,0,0,0] ++ Array.replicate 120 0)⟩

def heap : World :=
  ⟨[(128,pap 42 0)],empty,Example.papWorld.gc,view,#[view]⟩

private theorem located : heap.At 128 (pap 42 0) := by simp [World.At,heap]

private theorem sound : HeapOK heap := by
  have one (p b) : heap.At p b → p = 128 ∧ b = pap 42 0 := by
    simp [World.At,heap]
  refine ⟨rfl,⟨8,rfl⟩,?_,fun _ pos => (Nat.lt_irrefl _ pos).elim,?_,
    by simp [heap],?_,?_,?_,?_,?_,?_,?_⟩
  · intro i v h
    obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp h
    change i < 1 at lt
    obtain rfl : i = 0 := by omega
    subst v
    refine ⟨(by decide +kernel : heap.heap.wf = true),
      (by decide +kernel : heap.heap.basePtr.toNat + heap.heap.bytes.size ≤ 2^64),?_⟩
    intro j u hj ne
    have bound := (getElem?_eq_some_iff.mp hj).1
    change j < 1 at bound
    omega
  · intro p b c h g
    exact (one _ _ h).2.trans (one _ _ g).2.symm
  · intro p b q c h g ne
    exact (ne ((one _ _ h).1.trans (one _ _ g).1.symm)).elim
  · intro p b h
    obtain ⟨rfl,rfl⟩ := one _ _ h
    decide +kernel
  · intro p b h sl
    obtain ⟨rfl,rfl⟩ := one _ _ h
    contradiction
  · intro p b h i v hv
    obtain ⟨rfl,rfl⟩ := one _ _ h
    match i with
    | 0 | 1 | 2 => cases hv; decide +kernel
    | n+3 => simp [pap,LogicalRelation.Block.words,LogicalRelation.Block.fields] at hv
  · intro p b q h mem even
    obtain ⟨rfl,rfl⟩ := one _ _ h
    simp [pap] at mem
    rcases mem with rfl|rfl <;> contradiction
  · intro p b i h sl
    obtain ⟨rfl,rfl⟩ := one _ _ h
    cases sl
    decide +kernel
  · intro p b q c _ h g _ _
    exact (one _ _ h).1.trans (one _ _ g).1.symm

private theorem valid : Example.noRoots.Valid heap :=
  ⟨fun _ => Nat.le_refl _,fun _ => Nat.zero_le _⟩

theorem captured (mode : Capture) (y : Nat) (small : 42+y < 2^62) (k : Nat) :
    ∃ n, evalPureApply n (output mode.env).funcs (.pap 1 2 [.nat 42]) [.nat y] =
        some (.nat (42+y)) ∧
      evalModule 4 program [128,word y] heap.views =
        some (.returned (word (42+y)) heap.views []) ∧
      ExpRel (lang mode) k .tagged63 Example.noRoots heap 4 (some (.nat (42+y)))
        (start (closedEnv program) 0 [128,word y] #[] heap.views) := by
  obtain ⟨_,n,_,_,_,_,call,ev,rel⟩ := execute mode small sound valid rfl located k
  rw [call] at rel
  exact ⟨n,call,ev,rel⟩

/-- The optimized worker cannot have type tagged63 → tagged63 for all
inputs. Even canonical small Nat operands can produce a boxed result.
This obstruction is independent of the dispatcher's implementation. -/
theorem overflow (mode : Capture) (C : Language)
    (table : C.pureCode = (output mode.env).funcs) :
    ¬ ∀ k, ValRel C k (.arrow .tagged63 .tagged63) (.pap 1 2 [.nat 42]) 128 heap := by
  intro all
  let y := 2^62 - 42
  obtain ⟨v,f,_,n,_,_,ev,_,read,call,_⟩ := capture mode 42 y C table
  obtain rfl := layout mode _ _ _ ev
  have same : f = .pap 1 2 [.nat 42] := (Option.some.inj read).symm
  subst f
  let j := max n (depth (.nat (42+y)))
  have entry : Enter (ValRel C j) [(.arrow .tagged63 .tagged63,.owned),(.tagged63,.owned)]
      [.pap 1 2 [.nat 42],.nat y] [128,word y] Example.noRoots heap := by
    refine ⟨sound,valid,.cons (all _) (.cons (immediate y (by unfold y; decide) _ _) .nil),
      ?_,fun _ => Nat.zero_le _⟩
    have noLocal (w : UInt64) : ¬ heap.Local w := by simp [World.Local,World.At,heap,pap]
    simp [charge,ticket,noLocal]
    rfl
  obtain ⟨_,_,_,res⟩ := OpenArrow.apply call (Nat.le_max_left ..) (Nat.le_max_right ..)
    (all (j+1)) entry
  have rel := res.value
  rw [ValRel] at rel
  obtain ⟨_,bad,_⟩ := (rel _ (future_refl _)).1
  contradiction

end Sinter.Assurance.CaptureDispatch
