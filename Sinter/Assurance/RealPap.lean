/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PapTrace
import Sinter.Assurance.OpenCalls
import Sinter.Runtime.Allocator
import Sinter.Assurance.RcRefinement
import Sinter.Runtime.CallRowsCheck

/-! Two same-arity PAP targets in a complete lowering with the production
runtime. The wrapper is lowered from applyN and enters the generated
dispatcher with a nonempty return stack. A direct call at the apply slot
can instead be made by an external client. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.RealPap
open Sinter.Perceus hiding ValRel
open Sinter.Ir Sinter.Cert.LogicalRelation Sinter.Cert.CompositionalLink

def source : AnfModule :=
  ⟨[{name := "first",params := [(0,.owned),(1,.borrowed)]
     signature := .scalars [0,1] true
     body := .ret (.var 0)},
    {name := "second",params := [(0,.borrowed),(1,.owned)]
     signature := .scalars [0,1] true
     body := .ret (.var 1)},
    {name := "saveFirst",params := [(0,.owned)]
     body := .letVal 1 (.mkPap 0 2 [.var 0]) (.ret (.var 1))},
    {name := "saveSecond",params := [(0,.owned)]
     body := .letVal 1 (.mkPap 1 2 [.var 0]) (.ret (.var 1))},
    {name := "invoke",params := [(0,.owned),(1,.owned)]
     body := .letVal 2 (.applyN (.var 0) [.var 1]) (.ret (.var 2))}],4⟩

def rc := perceusCompileModule source
def code := lowerAnfToSinterModule rc Sinter.Runtime.runtimeFuncs

open PapTrace
set_option maxRecDepth 131072
set_option maxHeartbeats 3600000

def index (second : Bool) : Nat := if second then 1 else 0
def metaWord (second : Bool) := packPapMeta (index second).toUInt64 2 1
def hdr := packSplitObjHdr 0 closureObjTag 2 0
def words (second : Bool) (cap : UInt64) : Reads :=
  fun d => if d = 0 then hdr else if d = 8 then metaWord second else tagScalar cap

def entry (W : World) (w x : UInt64) :=
  (start (closedEnv code) 107 [w,x] #[] W.views).getD default

theorem init (W : World) (w x : UInt64) :
    start (closedEnv code) 107 [w,x] #[] W.views = some (entry W w x) := by witness_refl

/-- The first six branch outcomes in order. The header and metadata
determine four of them by reduction (saturated, valid, arity two,
shared). Two depend on the actual capture and pointer. After the drop
guard, replay follows the decoded worker index without predictions. -/
private def guards (W : World) (second : Bool) (w cap : UInt64) :=
  Read W w 0 hdr ∧ Read W w 8 (metaWord second) ∧
  false = false ∧ true = true ∧ true = true ∧
  Read W w 16 (tagScalar cap) ∧ false = false ∧ ((tagScalar cap &&& 1) != 0) = true ∧
  Allocator.skip w = false ∧ Read W w 0 hdr ∧ True

private theorem replay (W : World) (second : Bool) (w cap x : UInt64) :
    walk code W (words second cap) 43 (entry W w x) [false,true,true,false,true,false] =
      (guards W second w cap,stable W 43,some (if second then x else tagScalar cap)) := by
  cases second <;> as_aux_lemma => witness_refl

open Sinter.Runtime in
theorem checked : checkModuleWf code = true := by
  rw [checkModuleWf_eq_fast,checkSuffix_eq runtimeFuncs runtimeFuncs_wf]
  · rw [checkSuffix,Bool.and_eq_true]
    refine ⟨by decide +kernel,?_⟩
    refine checkParts _ _ 5 (by as_aux_lemma => decide +kernel) ?_
    check_dispatch_proc
    decide +kernel
  · witness_refl

def block (second : Bool) (cap : UInt64) (slot : Nat) : Sinter.Cert.LogicalRelation.Block :=
  {tag := closureObjTag,scan := [metaWord second,tagScalar cap],raw := [],slot := some slot}

variable {second : Bool} {cap w : UInt64} {slot : Nat} {W : World} {F : Frame}

private theorem admitted (ok : HeapOK W) (loc : W.At w (block second cap slot)) :
    guards W second w cap := by
  obtain ⟨lo,al,room,_⟩ := ok.bounds _ _ loc
  change w.toNat + 24 ≤ _ at room
  obtain ⟨_,mask⟩ := ok.mask
  have read (d : UInt32) (v : UInt64) (i : Nat) (disp : d.toNat = 8*i)
      (inside : i < 3)
      (atI : ((block second cap slot).words (W.rc w (block second cap slot)))[i]? = some v) :
      Read W w d v := by
    obtain ⟨offset,_,load,_⟩ := Sinter.Cert.DirectHeap.direct_word W.heap w d 0
      (ok.spatial _ _ ok.arena).1 mask (by omega)
    refine ⟨.inr ⟨w,_,loc,?_⟩,?_⟩
    · rw [offset]
      change w.toNat ≤ _ ∧ _ ≤ w.toNat + 24
      omega
    · rw [load,disp]
      exact (ok.image _ _ loc i v atI).1
  have hd := read 0 hdr 0 rfl (by decide) rfl
  have odd : tagScalar cap &&& 1 = 1 := beq_iff_eq.mp (isTaggedScalar_tagScalar cap)
  exact ⟨hd,read 8 _ 1 rfl (by decide) rfl,rfl,rfl,rfl,
    read 16 _ 2 rfl (by decide) rfl,rfl,by rw [odd]; rfl,
    (Allocator.skip_of_ptr lo al).1,hd,trivial⟩

/-- Both metadata-selected workers execute in the same lowered module.
The shared path calls the real lazy drop procedure, observes the zero
count and returns without writing any arena. -/
theorem trace (ok : HeapOK W) (valid : F.Valid W)
    (loc : W.At w (block second cap slot)) (x : UInt64) :
    ∃ snaps, Trace (closedEnv code) F 44 (entry W w x) W W
      (some (.returned (if second then x else tagScalar cap) W.views snaps)) := by
  have run := replay W second w cap x
  apply PapTrace.sound (r := words second cap) (bs := [false,true,true,false,true,false]) ok valid
  · rw [run]; exact admitted ok loc
  · rw [run]; exact stable_ok ..
  · rw [run]


private def begin (W : World) (w x : UInt64) :=
  (start (closedEnv code) code.entryFunc [w,x] #[] W.views).getD default

private theorem callerReplay (W : World) (second : Bool) (w cap x : UInt64) :
    walk code W (words second cap) 46 (begin W w x) [false,true,true,false,true,false] =
      (guards W second w cap,stable W 46,some (if second then x else tagScalar cap)) := by
  cases second <;> as_aux_lemma => witness_refl

/-- Entry of the lowered module, including the applyN caller, dispatch,
the release subcall, and the selected worker returning to the caller. -/
theorem caller (ok : HeapOK W) (valid : F.Valid W)
    (loc : W.At w (block second cap slot)) (x : UInt64) :
    ∃ s snaps, start (closedEnv code) code.entryFunc [w,x] #[] W.views = some s ∧
      Trace (closedEnv code) F 47 s W W
        (some (.returned (if second then x else tagScalar cap) W.views snaps)) ∧
      evalModule 47 code [w,x] W.views =
        some (.returned (if second then x else tagScalar cap) W.views snaps) := by
  have h := callerReplay W second w cap x
  have initial : start (closedEnv code) code.entryFunc [w,x] #[] W.views =
      some (begin W w x) := by witness_refl
  obtain ⟨snaps,run⟩ := PapTrace.sound (m := code) (n := 46) (s := begin W w x)
    (r := words second cap) (bs := [false,true,true,false,true,false])
    (x := if second then x else tagScalar cap) ok valid
    (by rw [h]; exact admitted ok loc) (by rw [h]; exact stable_ok ..) (by rw [h])
  refine ⟨_,snaps,initial,run,?_⟩
  have eval := eval_closed code code.entryFunc 47 [w,x] W.views
  rw [eval_start,initial,Option.bind_some,run.run] at eval
  exact eval.symm

end Sinter.Assurance.RealPap
