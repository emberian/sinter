/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.HeapAnfLower

set_option autoImplicit false
namespace Sinter.Cert.UpfrontGeneralAnfSim
open Sinter.Perceus Sinter.Perceus.CheckPerceusSim Sinter.Ir Trjitt.FastByteSlab

/-! A parametric end-to-end allocation theorem for a unary constructor.
The field can be an arbitrary pre-existing, recursively boxed value. -/

namespace Wrap

def src : AnfModule :=
  ⟨[{ name := "wrap", params := [(0,.owned)], body :=
    .letVal 1 (.ctorBox 7 [.var 0]) (.ret (.var 1)) }],0⟩

def rc := elabPerceusSafe src

theorem checked : compile src = some rc := rfl

#trjitt_verify_axioms checked

def program : SinterModule :=
  { funcs := #[SinterFunc.ofSlots "wrap" 1 .i64
      #[.i64,.tok,.i64,.i64,.i64,.tok,.i64,.tok,.tok]
      #[⟨0,8,0,1,1⟩]
      #[.const64 .i64 2 0,.sliceLoad .w64 true 3 0 2 1 0,.aluImm .add64 4 3 16,
        .sliceStore .w64 5 0 2 4 1 0,.const64 .i64 6 (header 1 7 1),
        .sliceStore .w64 7 0 3 6 5 0,.sliceStore .w64 8 0 3 0 7 8,.ret .i64 3 8]
      #[0]], entryFunc := 0 }

set_option maxRecDepth 32768
set_option maxHeartbeats 450000

theorem emitted : lowerVerifiedHeapAnf rc = .ok program := by rfl

#trjitt_verify_axioms emitted

theorem wf : checkModuleWf program = true := by decide +kernel

#trjitt_verify_axioms wf

def writeLayer (view : ArenaView) (w : UInt64) :=
  let p := view.readMasked .w64 true 0 0
  let v1 := view.writeMasked .w64 0 0 (p+16)
  let v2 := v1.writeMasked .w64 p 0 (header 1 7 1)
  v2.writeMasked .w64 p 8 w

/-- Fetch facts about the emitted slab. The interpreter still runs its
original byte decoder. These closed equalities are erased proofs. -/
theorem decoded :
    let f := program.funcs[(0 : UInt16).toNat]'(by decide)
    f.getSlot? 0 = some (.const64 .i64 2 0) ∧
    f.getSlot? 1 = some (.sliceLoad .w64 true 3 0 2 1 0) ∧
    f.getSlot? 2 = some (.aluImm .add64 4 3 16) ∧
    f.getSlot? 3 = some (.sliceStore .w64 5 0 2 4 1 0) ∧
    f.getSlot? 4 = some (.const64 .i64 6 (header 1 7 1)) ∧
    f.getSlot? 5 = some (.sliceStore .w64 7 0 3 6 5 0) ∧
    f.getSlot? 6 = some (.sliceStore .w64 8 0 3 0 7 8) ∧
    f.getSlot? 7 = some (.ret .i64 3 8) := by decide +kernel

#trjitt_verify_axioms decoded

def frame (pc : UInt32) (rs : Array UInt64) (a : ArenaView) (hi : Array UInt64 := Array.replicate 9 0) :
    ExecState := ⟨0,0,pc,rs,hi,[],#[a],[]⟩

theorem slots (view : ArenaView) (w : UInt64) :
    evalModule 8 program [w] #[view] =
      some (.returned (view.readMasked .w64 true 0 0) #[writeLayer view w] []) := by
  let p := view.readMasked .w64 true 0 0
  let v1 := view.writeMasked .w64 0 0 (p+16)
  let v2 := v1.writeMasked .w64 p 0 (header 1 7 1)
  let r1 : Array UInt64 := #[w,0,0,0,0,0,0,0,0]
  let r2 : Array UInt64 := #[w,0,0,p,0,0,0,0,0]
  let r3 : Array UInt64 := #[w,0,0,p,p+16,0,0,0,0]
  let r5 : Array UInt64 := #[w,0,0,p,p+16,0,header 1 7 1,0,0]
  have hf : (0 : UInt16).toNat < program.funcs.size := by decide +kernel
  have hb : (0 : UInt16).toNat < (program.funcs[(0 : UInt16).toNat]'hf).blocks.size := Nat.zero_lt_succ 0
  obtain ⟨s0,s1,s2,s3,s4,s5,s6,s7⟩ := decoded
  have start : evalModule 8 program [w] #[view] = runSteps 8 program (frame 0 r1 view #[]) := by
    exact rfl
  have init : stepState program (frame 0 r1 view #[]) = some (.next (frame 1 r1 view)) := by
    simp only [stepState,frame,hf,hb,↓reduceDIte,show (0 : UInt32).toNat = 0 from rfl,s0]
    <;> exact rfl
  have fetch : stepState program (frame 1 r1 view) = some (.next (frame 2 r2 view)) := by
    simp only [stepState,frame,hf,hb,↓reduceDIte,show (1 : UInt32).toNat = 1 from rfl,s1]
    <;> exact rfl
  have add : stepState program (frame 2 r2 view) = some (.next (frame 3 r3 view)) := by
    simp only [stepState,frame,hf,hb,↓reduceDIte,show (2 : UInt32).toNat = 2 from rfl,s2]
    <;> exact rfl
  have bump : stepState program (frame 3 r3 view) = some (.next (frame 4 r3 v1)) := by
    simp only [stepState,frame,hf,hb,↓reduceDIte,show (3 : UInt32).toNat = 3 from rfl,s3]
    <;> exact rfl
  have hdr : stepState program (frame 4 r3 v1) = some (.next (frame 5 r5 v1)) := by
    simp only [stepState,frame,hf,hb,↓reduceDIte,show (4 : UInt32).toNat = 4 from rfl,s4]
    <;> exact rfl
  have write : stepState program (frame 5 r5 v1) = some (.next (frame 6 r5 v2)) := by
    simp only [stepState,frame,hf,hb,↓reduceDIte,show (5 : UInt32).toNat = 5 from rfl,s5]
    <;> exact rfl
  have field : stepState program (frame 6 r5 v2) = some (.next (frame 7 r5 (writeLayer view w))) := by
    simp only [stepState,frame,hf,hb,↓reduceDIte,show (6 : UInt32).toNat = 6 from rfl,s6]
    <;> exact rfl
  have ret : stepState program (frame 7 r5 (writeLayer view w)) =
      some (.returned p #[writeLayer view w] []) := by
    simp only [stepState,frame,hf,hb,↓reduceDIte,show (7 : UInt32).toNat = 7 from rfl,s7]
    <;> exact rfl
  rw [start]
  simp only [runSteps,init,fetch,add,bump,hdr,write,field,ret]
  exact rfl

#trjitt_verify_axioms slots

variable {ρ : Injection} {h : RcHeap} {view : ArenaView} {u : Nat}
  {w : UInt64} {v : RcVal} {p : PureVal}

theorem run (im : Image h view.bytes u ρ) (slab : Slab view (u+16)) (v : RcVal) :
    evalModule 8 program [word ρ v] #[view] =
      some (.returned u.toUInt64 #[{view with bytes := bumpAlloc view.bytes u ρ 7 [v]}] []) := by
  have low := im.lo
  have pos : (0 : UInt64).toNat + (0 : UInt32).toNat + 8 ≤ u+16 := by
    change 0 + 0 + 8 ≤ u+16; omega
  have ptr : view.readMasked .w64 true 0 0 = u.toUInt64 := by
    simp only [ArenaView.readMasked,slab.address pos]
    exact im.control
  have nat : u.toUInt64.toNat = u := Nat.mod_eq_of_lt im.limit
  have h0 : u.toUInt64.toNat + (0 : UInt32).toNat + 8 ≤ u+16 := by
    rw [nat]; change u+0+8 ≤ u+16; omega
  have h8 : u.toUInt64.toNat + (8 : UInt32).toNat + 8 ≤ u+16 := by
    rw [nat]; change u+8+8 ≤ u+16; omega
  have d0 := slab.address h0
  have d8 := slab.address h8
  rw [nat] at d0 d8
  have inc : u.toUInt64 + 16 = (u+16).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add,nat]; rfl
  rw [slots,writeLayer,ptr]
  dsimp only
  rw [inc]
  have eq : ∀ b, ({view with bytes := b} : ArenaView).maskedOff = view.maskedOff := fun _ => rfl
  simp only [ArenaView.writeMasked,eq,slab.address pos,d0,d8]
  exact rfl

#trjitt_verify_axioms run

theorem executed (h : RcHeap) (v : RcVal) (k : Nat) :
    evalRcExp (k+2) rc.funcs h { owned := [(0,v)] } [] rc.funcs[0]!.body =
      .ok (.ptr h.cells.size,(h.allocFresh (.ctor 7 [v])).2) := by rfl

#trjitt_verify_axioms executed

theorem capacity (s : Slab view u) : u ≤ view.bytes.size ∧ u < 2^64 := by
  obtain ⟨wf,_,fit⟩ := s
  simp only [ArenaView.wf,Bool.and_eq_true,decide_eq_true_eq] at wf
  have := view.byteLen.toNat_lt
  omega

#trjitt_verify_axioms capacity

/-- The pure input can itself be a whole tree. The only data premises
are the original input encoding and room for the new two-word object. -/
theorem sound (enc : encodeArgs {} [p] = ([v],h))
    (rel : HeapRel h view.bytes u (Related h ρ))
    (arg : Related h ρ p v w) (slab : Slab view (u+16)) :
    ∃ s g b bound,
      lowerVerifiedHeapAnf rc = .ok s ∧ checkModuleWf s = true ∧
      evalPureModule 2 src [p] = some (.ctor 7 [p]) ∧
      (∀ k ≥ bound, evalRcModule k rc [p] = .ok (.ptr h.cells.size,g)) ∧
      Exact g (.ptr h.cells.size) ∧
      evalModule 8 s [w] #[view] = some (.returned u.toUInt64 #[{view with bytes := b}] []) ∧
      ∃ R, HeapRel g b (u+16) R ∧ R (.ctor 7 [p]) (.ptr h.cells.size) u.toUInt64 := by
  have pureRun : evalPureModule 2 src [p] = some (.ctor 7 [p]) := rfl
  obtain ⟨rv,g,bound,stable,_,exactHeap⟩ := compile_sound checked pureRun
  obtain ⟨σ,im,den,eq⟩ := rel
  rw [eq] at arg
  obtain ⟨vr,sm,rfl⟩ := arg
  have fixed := stable (bound+2) (by omega)
  unfold evalRcModule at fixed
  rw [enc] at fixed
  change evalRcExp (bound+2) rc.funcs h { owned := [(0,v)] } [] rc.funcs[0]!.body =
    .ok (rv,g) at fixed
  rw [executed] at fixed
  cases fixed
  obtain ⟨fit,lim⟩ := capacity slab
  obtain ⟨_,heap,field⟩ := alloc_fresh im den (.cons vr .nil)
    (by simpa using sm) (by simp) fit lim 7
  exact ⟨program,_,_,bound,emitted,wf,pureRun,stable,exactHeap,run im slab v,_,heap,field⟩

#trjitt_verify_axioms sound


/-- A real constructor argument with one existing allocated cell.
The next object points back to that cell. -/
def base : ByteArray := baWriteU64LE ⟨Array.replicate 272 0⟩ 0 128
def initial : ArenaView := ⟨0,255,256,bumpAlloc base 128 (fun _ => 0) 3 []⟩

theorem inhabited :
    ∃ g b, evalRcModule 2 rc [.ctor 3 []] = .ok (.ptr 1,g) ∧
      evalModule 8 program [128] #[initial] =
        some (.returned 136 #[{initial with bytes := b}] []) ∧
      (∃ R, HeapRel g b 152 R ∧ R (.ctor 7 [.ctor 3 []]) (.ptr 1) 136) ∧
      baReadU64LE b 144 = 128 := by
  have sz : 128 ≤ base.size := by decide +kernel
  have ctrl : baReadU64LE base 0 = 128 := baReadU64LE_write_self _ _ _ (by decide)
  let z : Injection := fun _ => 0
  have den : Denotes {} := by
    intro a n t fs h
    simp [RcHeap.getCell] at h
  obtain ⟨_,rel,arg⟩ := alloc_fresh (Image.empty sz ctrl z) den .nil (by simp) (by decide)
    (by decide +kernel) (by decide) 3
  let first := (({} : RcHeap).allocFresh (.ctor 3 [])).2
  let inj := extend z {} 128
  have mem : Slab initial (136+16) := ⟨by decide +kernel,⟨8,rfl⟩,by decide⟩
  obtain ⟨s,g,b,lim,out,_,_,stable,_,done,R,img,res⟩ :=
    sound (view := initial) (u := 136) (ρ := inj) (v := .ptr 0) (h := first) (p := .ctor 3 []) (w := 128) rfl rel arg mem
  rw [emitted] at out
  cases out
  have fixed := stable (lim+2) (by omega)
  change evalRcExp (lim+2) rc.funcs first { owned := [(0,.ptr 0)] } [] rc.funcs[0]!.body =
    .ok (.ptr first.cells.size,g) at fixed
  rw [executed] at fixed
  cases fixed
  refine ⟨_,b,rfl,done,⟨R,img,res⟩,?_⟩
  rw [slots] at done
  have eq : writeLayer initial 128 = {initial with bytes := b} := by
    have arr : #[writeLayer initial 128] = #[{initial with bytes := b}] :=
      (StepOutcome.returned.inj (Option.some.inj done)).2.1
    exact congrArg (fun (vs : Array ArenaView) => vs[0]!) arr
  have eb : (writeLayer initial 128).bytes = b := congrArg ArenaView.bytes eq
  rw [← eb]
  decide +kernel

#trjitt_verify_axioms inhabited

end Wrap

end Sinter.Cert.UpfrontGeneralAnfSim
