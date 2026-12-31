/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringSteps
import Sinter.Assurance.AnfSsaUniversalSim

/-! Local proof rules for straight-line fragments. A successful RHS
evaluation is unique across all fuel choices, including cascading drops
inside destructive array operations. The continuation sees the actual
updated heap and the appropriate borrowed or owned binding. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Lowering
open Ir Perceus Perceus.RcSound Cert

variable {ds : List AnfFunDecl} {m : SinterModule} {I : Invariant}
  {k : Nat} {h g : RcHeap} {e rest : RcEnv} {r : AnfRhs} {v : RcVal}
  {js : List RcJp} {x : Nat} {b : AnfExp} {rep : SlotRep} {stack : List Saved}
  {s t : StepOutcome}

private theorem rhs_unique {n : Nat} {a c : RcVal × RcHeap × RcEnv}
    (left : evalRcRhs k ds h e r = .ok a) (right : evalRcRhs n ds h e r = .ok c) : a = c := by
  have same {j d u} (ok : evalRcRhs j ds h e r = .ok u) :
      evalRcRhs (j+d) ds h e r = .ok u := by
    rcases (Fuel.evaluators ds j d).2.1 h e r with timeout | eq
    · rw [ok] at timeout; contradiction
    exact eq.symm.trans ok
  have l := same (d := n) left
  rw [Nat.add_comm,same right] at l
  exact (Except.ok.inj l).symm

/-- One reusable binding rule for every non-call operation, including
constructor, token, PAP and buffer operations. -/
theorem Between.bind (leaf : localRhs r = true) (eval : evalRcRhs k ds h e r = .ok (v,g,rest))
    (steps : Segment m s t) (next : Between ds m I (.exp g (bindResult rest x v r) js b stack) t) :
    Between ds m I (.exp h e js (.letVal x r b rep) stack) s := by
  refine .before rfl steps ?_
  intro q edge
  cases edge with
  | rhs _ ok => cases rhs_unique eval ok; exact next
  | call => contradiction
  | invoke form => rcases form with rfl | ⟨_,rfl⟩ <;> contradiction

/-- The keep-alive credit must precede removal of the old owner. -/
theorem Between.retain {y : Nat} (peek : e.peekVar? y = some v) (inc : h.dupVal v = .ok g)
    (steps : Segment m s t) (next : Between ds m I (.exp g (e.bindOwned y v) js b stack) t) :
    Between ds m I (.exp h e js (.dup y b) stack) s := by
  refine .before rfl steps ?_
  intro q edge
  cases edge with
  | dup read add =>
    rw [peek] at read
    cases read
    rw [inc] at add
    cases add
    exact next

/-- Instantiate the binding rule with the real scanned-field load. -/
theorem Between.project {st : ExecState}
    {ρ : HeapInjection.Injection} {u a n : Nat} {tag : UInt16} {fs : List RcVal}
    {src dst tok : VReg} {i y : Nat}
    (base : 0 < st.arenas.size)
    (im : HeapInjection.Image h st.arenas[0].bytes u ρ) (slab : HeapInjection.Slab st.arenas[0] u)
    (live : h.getCell a = .live n (.ctor tag fs)) (field : fs[i]? = some v)
    (peek : e.peekVar? y = some (.ptr a)) (reg : rdReg st.regs src = ρ a)
    (fn : st.funcId.toNat < m.funcs.size)
    (blk : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size)
    (slot : m.funcs[st.funcId.toNat].getSlot? st.pc.toNat =
      some (.sliceLoad .w64 true dst 0 src tok (8*(i+1)).toUInt32))
    (next : Between ds m I (.exp h {e with borrowed := (x,v)::e.borrowed} js b stack)
      (.next {st with pc := st.pc+1
                      regs := wrReg st.regs dst (HeapInjection.word ρ v)
                      regsHi := wrRegHi st.regs.size st.regsHi dst 0})) :
    Between ds m I (.exp h e js (.letVal x (.projField y i) b rep) stack) (.next st) := by
  obtain ⟨eval,step⟩ := AnfSsa.project_step 0 ds base im slab live field peek reg fn blk slot
  exact .bind rfl eval (.step (.step step) .refl) next

open Cert.LogicalRelation

/-- All physical array representations carry the logical length at
offset eight. The capacity proof discharges the mask and word-width
obligations, even for a byte buffer. -/
theorem array_size {w : World} {ρ : HeapInjection.Injection} {a n : Nat} {xs : List RcVal}
    (im : Physical h ρ w) (live : h.getCell a = .live n (.array xs)) :
    w.heap.readMasked .w64 true (ρ a) 8 = xs.length.toUInt64 := by
  obtain ⟨b,_,_,pl⟩ := im.cells _ _ _ live
  have slab : HeapInjection.Slab w.heap w.heap.byteLen.toNat :=
    ⟨(im.valid.spatial 0 _ im.valid.arena).1, im.valid.mask, Nat.le_refl _⟩
  have size {stride} (buf : Buffer w (ρ a) b xs.length stride) :
      w.heap.readMasked .w64 true (ρ a) 8 = xs.length.toUInt64 := by
    obtain ⟨_,len,_,cap,_⟩ := buf
    have fit : (ρ a).toNat + (8 : UInt32).toNat + 8 ≤ w.heap.byteLen.toNat := by
      change (ρ a).toNat + 8 + 8 ≤ _
      omega
    simp only [ArenaView.readMasked, slab.address fit]
    rw [← len]
    exact UInt64.ofNat_toNat.symm
  rcases pl with ⟨_,buf,_⟩ | ⟨_,buf,_⟩ | ⟨rfl,_,_,_,_,_,_,buf,_⟩ <;> exact size buf

/-- Execute a raw length read in any linked function, leaving the
caller, guest data and high register bank outside the destination intact. -/
theorem Between.arrayLen {st : ExecState} {w : World} {ρ : HeapInjection.Injection}
    {a n y : Nat} {xs : List RcVal} {src dst tok : VReg}
    (im : Physical h ρ w) (live : h.getCell a = .live (n+1) (.array xs))
    (views : st.arenas = w.views) (peek : e.peekVar? y = some (.ptr a))
    (reg : rdReg st.regs src = ρ a)
    (fn : st.funcId.toNat < m.funcs.size)
    (blk : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size)
    (slot : m.funcs[st.funcId.toNat].getSlot? st.pc.toNat =
      some (.sliceLoad .w64 true dst 0 src tok 8))
    (next : Between ds m I (.exp h (e.bindOwned x (.scalar xs.length.toUInt64)) js b stack)
      (.next {st with pc := st.pc+1
                      regs := wrReg st.regs dst xs.length.toUInt64
                      regsHi := wrRegHi st.regs.size st.regsHi dst 0})) :
    Between ds m I (.exp h e js (.letVal x (.arrayLen y) b rep) stack) (.next st) := by
  have eval : evalRcRhs 1 ds h e (.arrayLen y) = .ok (.scalar xs.length.toUInt64,h,e) := by
    simp [evalRcRhs,peek,live]
  refine .bind rfl eval (.step (.step ?_) .refl) next
  obtain ⟨bound,view⟩ := Array.getElem?_eq_some_iff.mp
    (show st.arenas[0]? = some w.heap by rw [views]; exact im.valid.arena)
  have hv : (0 : UInt16).toNat < st.arenas.size := bound
  simp only [stepState,stepWith,fn,blk,slot,↓reduceDIte,reg,hv]
  rw [← array_size im live,← view]
  rfl

/-- The common final operation of fresh constructor, closure, and array
construction consumes the operands and installs one owned pointer. -/
inductive Allocation : AnfRhs → List AnfAtom → (List RcVal → ObjPayload) → Prop where
  | ctor {tag args} : Allocation (.ctorBox tag args) args (.ctor tag)
  | pap {i n args} : Allocation (.mkPap i n args) args (.pap i n)
  | array {args} : Allocation (.mkArray args) args .array

theorem Between.allocate {args : List AnfAtom} {vs : List RcVal} {obj : List RcVal → ObjPayload}
    (kind : Allocation r args obj) (take : e.consumeAtoms args = .ok (vs,rest))
    (steps : Segment m s t)
    (next : Between ds m I (.exp (h.allocFresh (obj vs)).2
      (rest.bindOwned x (.ptr (h.allocFresh (obj vs)).1)) js b stack) t) :
    Between ds m I (.exp h e js (.letVal x r b rep) stack) s := by
  have eval : evalRcRhs 1 ds h e r =
      .ok (.ptr (h.allocFresh (obj vs)).1,(h.allocFresh (obj vs)).2,rest) := by
    cases kind <;> simp only [evalRcRhs,take] <;> rfl
  cases kind <;> exact .bind rfl eval steps next

theorem Between.reuse {y : Nat} {tag : UInt16} {args : List AnfAtom} {vs : List RcVal}
    {tok : ReuseTok} {mid : RcEnv} {a : HeapAddr}
    (ticket : e.consumeReuse y = .ok (tok,mid)) (take : mid.consumeAtoms args = .ok (vs,rest))
    (place : h.reuseOrAllocCtor tok tag vs = .ok (a,g))
    (steps : Segment m s t)
    (next : Between ds m I (.exp g (rest.bindOwned x (.ptr a)) js b stack) t) :
    Between ds m I (.exp h e js (.letVal x (.reuseCtor y tag args) b rep) stack) s := by
  refine .bind (k := 1) (rest := rest) (v := .ptr a) rfl ?_ steps next
  simp [evalRcRhs,ticket,take,place,Bind.bind,Except.bind]

/-- A call through a PAP saves the same continuation as a direct call.
In particular the caller does not regain any captured credits. -/
theorem Between.invoke {clos : AnfAtom} {args : List AnfAtom} {mid : RcEnv} {vs : List RcVal}
    (fn : e.consumeAtom clos = .ok (v,mid)) (take : mid.consumeAtoms args = .ok (vs,rest))
    (steps : Segment m s t)
    (next : Between ds m I (.ap h v vs (.caller x rest js b::stack)) t) :
    Between ds m I (.exp h e js (.letVal x (.applyN clos args) b rep) stack) s := by
  refine .before rfl steps ?_
  intro q edge
  cases edge with
  | rhs leaf => contradiction
  | invoke form head actual =>
    rcases form with eq | ⟨_,eq⟩
    · cases eq
      rw [fn] at head
      cases head
      rw [take] at actual
      cases actual
      exact next
    · contradiction

/-- Saturation transfers the captures and installs pins in parameter
order. Additional arguments are saved for the next dispatcher entry. -/
theorem Between.saturate {a rc i n : Nat} {cap args vs : List RcVal} {d : AnfFunDecl}
    (cell : h.getCell a = .live rc (.pap i n cap)) (full : n ≤ cap.length + args.length)
    (find : ds[i]? = some d) (move : openPap h a rc i n cap args = .ok (vs,g))
    (steps : Segment m s t)
    (next : Between ds m I (.exp g (install d (vs.take n)).1 [] d.body
      (.cleanup (install d (vs.take n)).2 (vs.drop n)::stack)) t) :
    Between ds m I (.ap h (.ptr a) args stack) s := by
  refine .before rfl steps ?_
  intro q edge
  cases edge with
  | partialApp live under =>
    rw [cell] at live
    cases live
    exact False.elim (Nat.not_lt_of_ge full under)
  | saturate live _ _ hit _ transfer =>
    rw [cell] at live
    cases live
    rw [find] at hit
    cases hit
    rw [move] at transfer
    cases transfer
    exact next

end Sinter.Assurance.Lowering
