/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Scalar
import Sinter.Perceus.TmcAndLayout
import Sinter.Assurance.PerceusUniversalSim
import Sinter.Ir.EvalFast
import Sinter.Runtime.Allocator
import Sinter.Cert.HeapInjection
import Lean.Elab.Tactic.Basic

/-! # Join-ANF and SSA

The observations below use the reference small-step evaluator. For
kernel reduction the indexed fetch theorem changes only the instruction
reader. Scalar payloads, raw words, and heap offsets have different ABIs.
-/

set_option Elab.async false
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Perceus.AnfSsa
open Sinter.Ir RcSound Scalar.Checks

/-- Leave large definitional equalities to kernel conversion. -/
local elab "close_by_conversion" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, _, rhs) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "expected an equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  return []

set_option maxRecDepth 32768 in
/-- A production counterexample even with legal inputs and legal output.
The first addition is observable through the next comparison. -/
theorem tooth_rc_overflow :
    let rc := perceusCompileModule Scalar.overflow
    let x := 0x7fffffffffffffff
    evalRcModule 32 rc [.scalar x] = .ok (.scalar 0,{}) ∧
    ∀ k, returnedWord (evalModule k (lowerAnfToSinterModule rc) [tagScalar x] #[]) ≠
      some (tagScalar 0) := by
  dsimp only
  refine ⟨rfl,fun k => mismatch_all_fuel ?_ k⟩
  decide +kernel

/-- Sparse keys force the comparison tree. Each edge selects a different
block argument. The join returns that argument, after executing the edge drops. -/
def dispatch : AnfModule :=
  ⟨[{name := "select", params := [(0,.owned),(1,.owned),(2,.owned)]
     signature := .scalars [0,1,2] true
     body := .jp 7 [3] (.ret (.var 3)) (
       .cases 0 [
         .mk 50 true [] (.jmp 7 [.var 2]),
         .mk 2 true [] (.jmp 7 [.var 1]),
         .mk 128 true [] (.jmp 7 [.scalar 7]),
         .mk 17 true [] (.jmp 7 [.scalar 6])] none)}],0⟩

def dispatchRc := perceusCompileModule dispatch
def dispatchSSA := lowerAnfToSinterModule dispatchRc

private def exits := [AnfAlt.mk 50 true [] (.drop 0 (.drop 1 (.jmp 7 [.var 2]))),
  .mk 2 true [] (.drop 0 (.drop 2 (.jmp 7 [.var 1]))),
  .mk 128 true [] (.drop 0 (.drop 1 (.drop 2 (.jmp 7 [.scalar 7])))),
  .mk 17 true [] (.drop 0 (.drop 1 (.drop 2 (.jmp 7 [.scalar 6]))))]

private theorem dispatch_keys {t x y : UInt64} {k : Nat} {v : RcVal} {h : RcHeap}
    (run : evalRcModule k dispatchRc [.scalar t,.scalar x,.scalar y] = .ok (v,h)) :
    t = 50 ∨ t = 2 ∨ t = 128 ∨ t = 17 := by
  by_cases a : t = 50
  · exact .inl a
  by_cases b : t = 2
  · exact .inr (.inl b)
  by_cases c : t = 128
  · exact .inr (.inr (.inl c))
  by_cases d : t = 17
  · exact .inr (.inr (.inr d))
  have miss : findMatchingRcAlt {} (.scalar t) exits = .ok none := by
    simp only [exits,findMatchingRcAlt,List.isEmpty,Bool.and_true]
    change (if t == 50 then _ else if t == 2 then _ else if t == 128 then _
      else if t == 17 then _ else Except.ok none) = _
    simp [a,b,c,d]
  rcases k with _|_|k
  · contradiction
  · contradiction
  let env : RcEnv := {owned := [(0,.scalar t),(1,.scalar x),(2,.scalar y)]}
  change evalRcExp (k+1) dispatchRc.funcs {} env [⟨7,[3],.ret (.var 3)⟩]
    (.cases 0 exits none) = _ at run
  simp only [evalRcExp,show env.peekVar? 0 = some (.scalar t) from rfl,miss] at run
  contradiction

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
/-- Universal over the scrutinee, payload registers and RC fuel. Membership
in the sparse switch is a *consequence* of the source execution. The
scrutinee is small by construction, so no width assumption is needed. -/
theorem dispatch_join {t x y : UInt64} {k : Nat} {v : RcVal} {h : RcHeap}
    (run : evalRcModule k dispatchRc [.scalar t,.scalar x,.scalar y] = .ok (v,h)) :
    ∃ w, v = .scalar w ∧ h = {} ∧
      ∀ fuel ≥ 16, returnedWord (evalModule fuel dispatchSSA
        [tagScalar t,tagScalar x,tagScalar y] #[]) = some (tagScalar w) := by
  rcases dispatch_keys run with rfl | rfl | rfl | rfl
  · refine ⟨y,?_,?_,fun _ more => eval_stable (k := 16) ?_ more⟩
    · rcases k with _|_|_|_|_|_|_|k <;> cases run <;> rfl
    · rcases k with _|_|_|_|_|_|_|k <;> cases run <;> rfl
    · rw [evalModule_eq_indexed]
      as_aux_lemma => close_by_conversion
  · refine ⟨x,?_,?_,fun _ more => eval_stable (k := 16) ?_ more⟩
    · rcases k with _|_|_|_|_|_|_|k <;> cases run <;> rfl
    · rcases k with _|_|_|_|_|_|_|k <;> cases run <;> rfl
    · rw [evalModule_eq_indexed]
      as_aux_lemma => close_by_conversion
  · refine ⟨7,?_,?_,fun _ more => eval_stable (k := 16) ?_ more⟩
    · rcases k with _|_|_|_|_|_|_|k <;> cases run <;> rfl
    · rcases k with _|_|_|_|_|_|_|k <;> cases run <;> rfl
    · rw [evalModule_eq_indexed]
      as_aux_lemma => close_by_conversion
  · refine ⟨6,?_,?_,fun _ more => eval_stable (k := 16) ?_ more⟩
    · rcases k with _|_|_|_|_|_|_|k <;> cases run <;> rfl
    · rcases k with _|_|_|_|_|_|_|k <;> cases run <;> rfl
    · rw [evalModule_eq_indexed]
      as_aux_lemma => close_by_conversion

/-! ## Scanned constructors on arbitrary caller frames -/

section
open Sinter.Cert.HeapInjection Sinter.Ir.Slab
variable {ρ : Injection} {u a n : Nat} {tag : UInt16} {fs : List RcVal} {h : RcHeap}

/-- A scanned projection on an arbitrary injected heap. The decoded
instruction uses the displacement of field i. No stack, observation,
arena, or unrelated register is changed by this step. -/
theorem project_step {s : ExecState} {m : SinterModule} {e : RcEnv}
    {src dst tok : VReg} {i x : Nat} {v : RcVal} (fuel : Nat) (ds : Decls)
    (base : 0 < s.arenas.size)
    (im : Image h s.arenas[0].bytes u ρ) (slab : Slab s.arenas[0] u)
    (live : h.getCell a = .live n (.ctor tag fs)) (field : fs[i]? = some v)
    (peek : e.peekVar? x = some (.ptr a)) (reg : rdReg s.regs src = ρ a)
    (fn : s.funcId.toNat < m.funcs.size)
    (blk : s.blkId.toNat < m.funcs[s.funcId.toNat].blocks.size)
    (slot : m.funcs[s.funcId.toNat].getSlot? s.pc.toNat =
      some (.sliceLoad .w64 true dst 0 src tok (8*(i+1)).toUInt32)) :
    evalRcRhs (fuel+1) ds h e (.projField x i) = .ok (v,h,e) ∧
    stepState m s = some (.next {s with
      pc := s.pc + 1
      regs := wrReg s.regs dst (word ρ v), regsHi := wrRegHi s.regs.size s.regsHi dst 0}) := by
  refine ⟨by simp [evalRcRhs,peek,live,Nat.ne_of_gt (im.ctor live).1,field],?_⟩
  simp only [stepState,stepWith,fn,blk,slot,↓reduceDIte,reg]
  rw [← im.load_field slab live field]
  have hv : (0 : UInt16).toNat < s.arenas.size := base
  rw [dite_eq_left hv]
  rfl

/-- A unique reset/reuse pair can overwrite the original header directly.
This statement accounts for every disjoint byte range. There is no
intervening zero-header write on the inline path. -/
theorem overwrite_unique {b : ByteArray} {gs : List RcVal}
    (im : Image h b u ρ) (live : h.getCell a = .live 1 (.ctor tag fs))
    (same : fs.length = gs.length) (small : ∀ v ∈ gs, Small v) (newTag : UInt16) :
    ∃ mid g, h.resetCtor (.ptr a) fs.length = .ok (.hole a fs.length,fs,mid) ∧
      mid.reuseOrAllocCtor (.hole a fs.length) newTag gs = .ok (a,g) ∧
      g.freshAllocs = h.freshAllocs ∧ g.reuseHits = h.reuseHits + 1 ∧
      Image g (copyObj b (ρ a).toNat ρ newTag gs) u ρ := by
  let mid := h.setCell a (.reuseHole fs.length)
  let d := HeapCell.live 1 (.ctor newTag gs)
  let g := { (mid.setCell a d) with reuseHits := mid.reuseHits + 1 }
  have lt := live_implies_lt_size h live
  have hole : mid.getCell a = .reuseHole fs.length := getCell_setCell_self h lt _
  have ml := reuseHole_implies_lt_size mid hole
  have eq : g.getCell a = d := getCell_setCell_self mid ml _
  refine ⟨mid,g,(im.reset_unique live).1,?_,?_,?_,?_⟩
  · simp [RcHeap.reuseOrAllocCtor,hole,same,g,d]
  · simp [g,RcHeap.setCell,ml,mid,lt]
  · simp [g,mid,RcHeap.setCell,lt]
  have busy : h.getCell a ≠ .free := by simp [live]
  apply im.update (g := g) busy
  · intro j ne
    exact (getCell_setCell_ne mid ne d).trans (getCell_setCell_ne h ne _)
  · simp [eq,live,d,extent,ObjPayload.nfields,same]
  · exact storeWords_size _ _
  · intro r dis
    rw [live,extent,ObjPayload.nfields,same] at dis
    apply storeWords_frame
    simpa [Apart] using dis
  · rw [eq]
    have cap := (im.place a busy).2.2
    rw [live,extent,ObjPayload.nfields,same] at cap
    exact copyObj_stored (Nat.le_trans cap im.capacity) (same ▸ (im.ctor live).2.2.1) small

/-- Shared reset in the injected constructor fragment. Successful
duplication of every child follows from ownership. The room hypothesis
bounds the additional incoming edges at the physical header width. -/
theorem reset_shared {b : ByteArray} {x : Nat} {pe : PureEnv} {e : RcEnv} {xs ys : VarSet}
    (sim : RcHeapSimulates pe (e.bindOwned x (.ptr a)) xs ys h)
    (im : Image h b u ρ) (live : h.getCell a = .live (n+2) (.ctor tag fs))
    (room : Room h fs.length) :
    ∃ g, h.resetCtor (.ptr a) fs.length = .ok (.none,fs,g) ∧
      Balanced g (fun i => refs fs i + owns e i) (tickets e.reuses) ∧
      Frame h g (owns e) ∧
      Image g ((fs.map (word ρ)).foldl incWord
        (baWriteU64LE b (ρ a).toNat (baReadU64LE b (ρ a).toNat - 1))) u ρ := by
  obtain ⟨p,_,rel⟩ := sim.owned x (.ptr a) (List.mem_cons_self ..)
  cases rel with
  | ctor _ eq rels =>
    rw [live] at eq
    cases eq
    obtain ⟨bj,kj⟩ := RcSound.decrement (R := owns e)
      (T := tickets e.reuses) sim.balanced live (by omega)
    obtain ⟨g,hd,bg,kg⟩ := duplicateMany bj (rels.map_rel (fun hr => kj _ _ hr))
    obtain ⟨reset,store⟩ := im.reset_shared live room hd
    exact ⟨g,reset,bg,fun v p r _ => kg _ _ (kj _ _ r),store⟩
  | pap _ eq _ | array _ eq _ => rw [live] at eq; cases eq

end

/-! ## Split-layout projections -/

def projectRaw : AnfModule :=
  ⟨[{name := "readRaw", params := [(0,.borrowed)]
     body := .letVal 1 (.projField 0 1) (.ret (.var 1)) .tagged63}],0⟩

def projectRc := perceusCompileModule projectRaw

/-- Physical layout of a two-slot constructor. The scanned field can be
a tagged value. Only the last word travels through the raw lane. -/
structure OneRaw (a : ArenaView) (ptr : UInt64) (tag : UInt16) (l r : UInt64) : Prop where
  aligned : ptr.toNat % 8 = 0
  lower : 128 ≤ ptr.toNat
  upper : ptr.toNat + 24 ≤ a.byteLen.toNat
  fits : r.toNat < 2^63
  header : a.readMasked .w64 true ptr 0 = packSplitObjHdr 1 tag 1 1
  scanned : a.readMasked .w64 true ptr 8 = tagScalar l
  raw : a.readMasked .w64 true ptr 16 = r

set_option maxRecDepth 32768 in
theorem project_raw {a : ArenaView} {ptr : UInt64} {tag : UInt16} {l r : UInt64}
    (input : OneRaw a ptr tag l r) :
    evalRcModule 16 projectRc [.ctor tag [.scalar l,.scalar r]] =
      .ok (.scalar r,{cells := #[.free],freshAllocs := 1,freeCount := 1}) ∧
    ∃ sn, evalModule 10 (Tmc.lower projectRc Sinter.Runtime.coreRuntimeFuncs) [ptr] #[a] =
      some (.returned (tagScalar r) #[a] sn) := by
  refine ⟨rfl,?_⟩
  rw [← input.raw]
  rw [evalModule_eq_indexed]
  refine ⟨[{obsId := 100,funcId := 7,blkId := 0,pc := 0,
            regs := #[ptr,0,0,0,0]}],?_⟩
  close_by_conversion

/-! ## Saturation through the generated unary dispatcher

The external caller holds a live closure across the call. A factory in
the same module supplies the closed-world target. The closure passed to
the entry has the factory's layout. -/

open Sinter.Ir.Slab

def app : AnfModule :=
  ⟨[{name := "invoke",params := [(0,.borrowed)]
     body := .letVal 1 (.applyN (.var 0) [.scalar 11]) (.ret (.var 1))},
    {name := "first",params := [(0,.owned),(1,.borrowed)]
     body := .ret (.var 0)},
    {name := "capture",params := [(0,.owned)]
     body := .letVal 1 (.mkPap 1 2 [.var 0]) (.ret (.var 1))}],0⟩

def appRc := perceusCompileModule app
def appSSA := lowerAnfToSinterModule appRc Sinter.Runtime.coreRuntimeFuncs

def smallHeap (hdr a b : UInt64) : Array ArenaView :=
  let words := [152,256] ++ List.replicate 14 0 ++ [hdr,a,b] ++ List.replicate 15 0
  #[{basePtr := 0x100000, maskPow2Minus1 := 255, byteLen := 256
     bytes := ByteArray.mk ⟨words.foldr SinterFunc.prependWord []⟩}]

def papInput := smallHeap (packSplitObjHdr 1 closureObjTag 2 0)
  (packPapMeta 1 2 1) (tagScalar 19)

def observePap : Option StepOutcome → Bool
  | some (.returned w ars _) =>
    let b := ars[0]!.bytes
    w == tagScalar 19 && baReadU64LE b 128 == packSplitObjHdr 1 closureObjTag 2 0 &&
      baReadU64LE b 136 == packPapMeta 1 2 1 && baReadU64LE b 144 == tagScalar 19
  | _ => false

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
theorem pap_run :
    evalRcModule 32 appRc [.pap 1 2 [.scalar 19]] =
      .ok (.scalar 19,{cells := #[.free],freshAllocs := 1,freeCount := 1}) ∧
    appSSA.funcs[10]?.map (·.name) = some "__sinter_apply_1" ∧
    observePap (evalModule 160 appSSA [128] papInput) = true := by
  refine ⟨rfl,by decide +kernel,?_⟩
  rw [evalModule_eq_indexed]
  decide +kernel

/-! ## The low-word guard and the split header -/

/-- The code generator emits a 32-bit comparison. A full-width comparison
would also test the tag and both length bytes. -/
theorem reset_guard (rc : UInt32) (tag : UInt16) (s r : UInt8) :
    let w := packSplitObjHdr rc tag s r
    (evalCmp .eq true w 1 != 0) = (rc == 1) ∧
    (evalCmp .eq true w 0 != 0) = (rc == 0) ∧
    ((w >>> 32) &&& 65535).toUInt16 = tag ∧
    unpackObjNumScanFields w = s ∧ unpackObjNumRawWords w = r := by
  obtain ⟨lo,ht,hs,hr,_⟩ := unpack_packSplitObjHdr rc tag s r
  have low : (packSplitObjHdr rc tag s r).toUInt32 = rc := by
    refine Eq.trans ?_ lo
    unfold unpackObjRc
    generalize packSplitObjHdr rc tag s r = x
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32,UInt64.toNat_toUInt32,UInt64.toNat_and]
    change x.toNat % 2^32 = (x.toNat &&& (2^32-1)) % 2^32
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod]
  refine ⟨?_,?_,ht,hs,hr⟩ <;> simp only [evalCmp,↓reduceIte,low] <;>
    (split <;> simp_all)

/-- Swapping two fields by donating a unique cell. Header and payload
are inspected in the output of the small-step machine. -/
def rewritePair : AnfModule :=
  ⟨[{name := "swap",params := [(0,.owned)]
     body := .cases 0 [
       .mk 1 false [1,2] (.letVal 3 (.ctorBox 2 [.var 2,.var 1]) (.ret (.var 3))),
       .mk 0 true [] (.ret (.scalar 0))] none}],0⟩

def rewriteRc := perceusCompileModule rewritePair

def reused : Option StepOutcome → Bool
  | some (.returned p ars _) =>
    let b := ars[0]!.bytes
    p == 128 && baReadU64LE b 24 == 0 && baReadU64LE b 32 == 1 &&
      baReadU64LE b 128 == packSplitObjHdr 1 2 2 0 &&
      baReadU64LE b 136 == tagScalar 8 && baReadU64LE b 144 == tagScalar 5
  | _ => false

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem reuse_run :
    evalRcModule 16 rewriteRc [.ctor 1 [.scalar 5,.scalar 8]] =
      .ok (.ptr 0,{cells := #[.live 1 (.ctor 2 [.scalar 8,.scalar 5])], freshAllocs := 1, reuseHits := 1}) ∧
    reused (evalModule 100 (Tmc.lower rewriteRc Sinter.Runtime.coreRuntimeFuncs) [128]
      (smallHeap (packSplitObjHdr 1 1 2 0) (tagScalar 5) (tagScalar 8))) = true := by
  refine ⟨rfl,?_⟩
  rw [evalModule_eq_indexed]
  decide +kernel

/-! ## Recursion through a destination-passing worker -/

open Production in
def treeRc := perceusCompileModule (trees false)

def twoNodes : PureVal := .ctor 2 [.ctor 2 [.scalar 0,.scalar 0],.ctor 1 [.scalar 8]]

def spineInput : Array ArenaView :=
  let node := packSplitObjHdr 1 2 2 0
  let words := [192,256] ++ List.replicate 14 0 ++
    [node,152,176,node,tagScalar 0,tagScalar 0,packSplitObjHdr 1 1 1 0,tagScalar 8] ++
    List.replicate 10 0
  #[{basePtr := 0x100000, maskPow2Minus1 := 255, byteLen := 256
     bytes := ByteArray.mk ⟨words.foldr SinterFunc.prependWord []⟩}]

def spineDone : Option StepOutcome → Bool
  | some (.returned p ars _) =>
    let b := ars[0]!.bytes
    p == 128 && baReadU64LE b 24 == 0 && baReadU64LE b 32 == 2 &&
      baReadU64LE b 128 == packSplitObjHdr 1 2 2 0 &&
      baReadU64LE b 136 == 152 && baReadU64LE b 144 == 176 &&
      baReadU64LE b 152 == packSplitObjHdr 1 2 2 0 &&
      baReadU64LE b 160 == tagScalar 0 && baReadU64LE b 168 == tagScalar 0 &&
      baReadU64LE b 176 == packSplitObjHdr 1 1 1 0 && baReadU64LE b 184 == tagScalar 8
  | _ => false

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 98304 in
/-- The recursive site is eligible. Both donated nodes are linked back
together, including the pending destination at offset 136. -/
theorem tmc_run :
    Tmc.eligible 0 treeRc.funcs[0]! = true ∧
    evalPureModule 24 (Production.trees false) [twoNodes] = some twoNodes ∧
    evalRcModule 32 treeRc [twoNodes] =
      .ok (.ptr 2,{
        cells := #[.live 1 (.ctor 1 [.scalar 8]),.live 1 (.ctor 2 [.scalar 0,.scalar 0]),
          .live 1 (.ctor 2 [.ptr 1,.ptr 0])]
        freshAllocs := 3,reuseHits := 2 }) ∧
    spineDone (evalModule 220 (Tmc.lower treeRc Sinter.Runtime.coreRuntimeFuncs)
      [128] spineInput) = true := by
  refine ⟨by decide +kernel,rfl,rfl,?_⟩
  rw [evalModule_eq_indexed]
  decide +kernel

/-! ## A shared scrutinee across a direct call -/

/-- The caller needs the leaf after the call. The worker consumes its
own reference and cancels the reuse token. -/
def keepLeaf : AnfModule :=
  ⟨[{name := "keep",params := [(0,.owned)]
     body := .letVal 1 (.directCall 1 [.var 0]) (.ret (.var 0))},
    {name := "discardPayload",params := [(0,.owned)]
     body := .cases 0 [.mk 1 false [1] (.ret (.scalar 0))] none}],0⟩

def keptRc := perceusCompileModule keepLeaf

def leafKept : Option StepOutcome → Bool
  | some (.returned p ars _) =>
    let b := ars[0]!.bytes
    p == 128 && baReadU64LE b 24 == 0 && baReadU64LE b 32 == 0 &&
      baReadU64LE b 128 == packSplitObjHdr 1 1 1 0 && baReadU64LE b 136 == tagScalar 8
  | _ => false

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 65536 in
theorem shared_run :
    evalPureModule 12 keepLeaf [.ctor 1 [.scalar 8]] = some (.ctor 1 [.scalar 8]) ∧
    evalRcModule 20 keptRc [.ctor 1 [.scalar 8]] =
      .ok (.ptr 0,{cells := #[.live 1 (.ctor 1 [.scalar 8])],freshAllocs := 1}) ∧
    leafKept (evalModule 180 (lowerAnfToSinterModule keptRc Sinter.Runtime.coreRuntimeFuncs)
      [128] (smallHeap (packSplitObjHdr 1 1 1 0) (tagScalar 8) 0)) = true := by
  refine ⟨rfl,rfl,?_⟩
  rw [evalModule_eq_indexed]
  decide +kernel

end Sinter.Perceus.AnfSsa
