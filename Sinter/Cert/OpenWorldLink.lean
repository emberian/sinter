/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.LogicalRelation
import Sinter.Cert.DirectHeap

/-!
# Linking with semantic imports

A boundary carries both a physical ABI and a source meaning. Equal machine
signatures alone cannot justify substituting a borrower for a consumer.
Following Patterson and Ahmed (SNAPL 2017, §§2–3), clients declare which
semantic behaviors they can link with. Providers prove the obligations for
their installed code, including any foreign wrapper.

Fuel guards mutually recursive imports. The logical index left to the
caller is independent of the number of instructions made available.
-/

set_option autoImplicit false
namespace Sinter.Cert.LogicalRelation
open Sinter.Ir Sinter.Perceus Sinter.Cert.CompositionalLink Trjitt.FastByteSlab
open Sinter.Runtime.IncineratorGc

structure BoundarySig where
  abi : ExternSig
  params : List Param
  result : Ty
  source : Nat → List PureVal → Option PureVal

structure Interface where
  component : OpenComponent
  imports : List BoundarySig
  exports : List BoundarySig

def ABIValid (s : BoundarySig) :=
  s.abi.params = List.replicate s.params.length .i64 ∧ s.abi.result = .i64

def Installed (c : OpenComponent) (e : Environment) :=
  ∀ d ∈ c.defs, e.code.funcs[d.1.slot.toNat]? = some d.2 ∧ e.handlers d.1.slot = none

/-- Recover definitional equality of installed bodies from the linker's
byte, block and type comparisons. -/
private theorem installed_of_admissible {c : OpenComponent} {e : Environment}
    (ok : Admissible c e) : Installed c e := by
  rintro ⟨s,f⟩ hd
  obtain ⟨bytes, handler⟩ := ok.localCode (s,f) hd
  refine ⟨?_, handler⟩
  change (e.code.funcs[s.slot.toNat]?).any (fun g =>
    decide (g.name = f.name ∧ g.arity = f.arity ∧ g.numRegs = f.numRegs ∧
      g.numOps = f.numOps ∧ g.retTy = f.retTy ∧ g.opsSlab.data = f.opsSlab.data ∧ g.opExt = f.opExt ∧
      g.argsSlab.data = f.argsSlab.data ∧ g.blocks = f.blocks ∧ g.regTypes = f.regTypes) &&
      hasABI s g) = true at bytes
  change e.code.funcs[s.slot.toNat]? = some f
  cases hg : e.code.funcs[s.slot.toNat]? with
  | none => simp [hg] at bytes
  | some g =>
    simp [hg] at bytes
    rcases g with ⟨_,_,_,_,_,⟨_⟩,_,⟨_⟩,_,_⟩
    rcases f with ⟨_,_,_,_,_,⟨_⟩,_,⟨_⟩,_,_⟩
    simp only at bytes
    simp [bytes.1]

def Calls (C : Language) (fuel : Nat) (s : BoundarySig) :=
  ∀ credit vs xs F W hi,
    Enter (ValRel C (credit + fuel)) s.params vs xs F W →
    ExpRel C credit s.result F W fuel (s.source fuel vs)
      (start C.machine s.abi.slot xs hi W.views)

/-- Open proof obligation. In particular there is no assumed behavior for
recursive callbacks at the current index. -/
structure Verified (C : Language) (A : Interface) : Prop where
  inputs : A.imports.map BoundarySig.abi = A.component.imports
  outputs : A.exports.map BoundarySig.abi = A.component.exports
  abi : ∀ s ∈ A.exports, ABIValid s
  bodies : ∀ e, Installed A.component e → ∀ fuel,
    (∀ j, j < fuel → ∀ t ∈ A.imports, Calls { C with machine := e } j t) →
    ∀ s ∈ A.exports, Calls { C with machine := e } fuel s

def Resolved (A B : Interface) :=
  ∀ s ∈ A.imports ++ B.imports, s ∈ A.exports ++ B.exports

variable {A B : Interface} {C : Language} {e : Environment}

/-- Fundamental lemma for an open pair. The induction is on evaluation
fuel, so either side can call back into the other. No call graph ordering
or whole-program proof of the bodies is required. -/
theorem fundamental (left : Verified C A) (right : Verified C B) (wire : Resolved A B)
    (installed : Installed (merge A.component B.component) e) (k : Nat) :
    ∀ s ∈ A.exports ++ B.exports, Calls { C with machine := e } k s := by
  have a : Installed A.component e := fun d h => installed d (List.mem_append_left _ h)
  have b : Installed B.component e := fun d h => installed d (List.mem_append_right _ h)
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s hs
    rcases List.mem_append.mp hs with l | r
    · exact left.bodies e a k (fun j lt t ht =>
        ih j lt t (wire t (List.mem_append_left _ ht))) s l
    · exact right.bodies e b k (fun j lt t ht =>
        ih j lt t (wire t (List.mem_append_right _ ht))) s r

/-- Caller-owned objects disjoint from the consumed footprint can be
split off and recovered, including their descendants. Loaned records
additionally have *all* their bytes frozen. -/
theorem disjoint_frame_rule {W U : World} {F : Frame} {e : Environment}
    {k state out} {D : Shares} (trace : Trace e F k state W U out)
    (sub : Fits D F.kept) :
    Fits D U.owners ∧
      ∀ p b, 0 < D p → W.At p b → U.At p b ∧
        (∀ i w, b.fields[i]? = some w →
          baReadU64LE U.heap.bytes (p.toNat + 8*(i+1)) = w) := by
  obtain ⟨_, _, ok, valid, keep⟩ := trace.path.summary
  refine ⟨fun p => Nat.le_trans (sub p) (valid.1 p), ?_⟩
  intro p b hd hb
  have atU := keep.frame p b hb (.root (Nat.lt_of_lt_of_le hd (sub p)))
  refine ⟨atU, ?_⟩
  intro i w hi
  exact (ok.image p b atU (i+1) w hi).1

/-- Extending the caller's footprint by fresh roots must not reinterpret
any argument word as a local pointer. This also works for repeated
arguments because charge counts occurrences. -/
private theorem charge_frame {W U : World} {xs : List UInt64}
    (fresh : ∀ x ∈ xs, W.Local x ↔ U.Local x) (m : BorrowMode) (ps : List Param) :
    charge m ps xs W = charge m ps xs U := by
  induction ps generalizing xs with
  | nil => rfl
  | cons a ps ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have eq := ih (xs := xs) (fun y hy => fresh y (by simp [hy]))
      have ticketEq : ticket a.1 x W = ticket a.1 x U := by
        have iff := fresh x (by simp)
        by_cases hx : W.Local x
        · simp [ticket,hx,iff.mp hx]
        · simp [ticket,hx,mt iff.mpr hx]
      simp only [charge, List.zip_cons_cons, List.foldr_cons] at eq ⊢
      rw [ticketEq, eq]

def Frame.extend (F : Frame) (D : Shares) : Frame := { F with kept := plus D F.kept }

/-- Adding a disjoint local heap to a verified call. Use monotonicity to
transport the input, re-associate the ownership split, run the actual
callee in the larger heap, then recover every added token and object. -/
theorem call_with_frame {s : BoundarySig} {fuel credit : Nat} {vs xs F W U}
    (call : Calls C fuel s)
    (inW : Enter (ValRel C (credit+fuel)) s.params vs xs F W)
    (future : W ≤ U) (ok : HeapOK U) (D : Shares)
    (fresh : ∀ x ∈ xs, W.Local x ↔ U.Local x)
    (apart : ∀ p, 0 < D p → ¬ W.Local p) (split : plus D W.owners = U.owners) :
    ∃ st V out, start C.machine s.abi.slot xs #[] U.views = some st ∧
      Trace C.machine (F.extend D) fuel st U V out ∧
      Answer (ValRel C credit) s.result (F.extend D) U V (s.source fuel vs) out ∧
      Fits D V.owners ∧ (∀ p b, 0 < D p → U.At p b → ¬ W.At p b ∧ V.At p b) := by
  have typed := heap_mono ⟨inW.heap, inW.argsRel⟩ future ok (Nat.le_refl (credit+fuel))
  have ext : Enter (ValRel C (credit+fuel)) s.params vs xs (F.extend D) U := by
    refine ⟨ok, ⟨?_,?_⟩, typed.2, ?_, ?_⟩
    · intro p
      rw [← split]
      exact Nat.add_le_add_left (inW.frame.1 p) _
    · intro p
      exact Nat.le_trans (inW.frame.2 p) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · rw [← charge_frame fresh, ← split, ← inW.transfer]
      exact funext fun _ => Nat.add_assoc _ _ _
    · rw [← charge_frame fresh]
      exact inW.lend
  obtain ⟨st,V,out,init,run,post⟩ := call credit vs xs _ U #[] ext
  obtain ⟨keep, cells⟩ := disjoint_frame_rule run (D := D) (fun _ => Nat.le_add_right _ _)
  refine ⟨st,V,out,init,run,post,keep,?_⟩
  intro p b pos hb
  refine ⟨?_,(cells p b pos hb).1⟩
  intro old
  obtain ⟨c, hc, sl⟩ := ok.roots p (by rw [←split]; exact Nat.lt_of_lt_of_le pos (Nat.le_add_right ..))
  have eq := ok.unique p b c hb hc
  exact apart p pos ⟨b,old,eq.symm ▸ sl⟩

/-- The linked observation refers directly to evalModule at the exported
slot. Every intermediate instruction has a derivation and the same caller
frame. In particular timeouts also preserve the frame and shared roots. -/
structure Linked (C : Language) (m : SinterModule) (s : BoundarySig) : Prop where
  abi : ABIValid s
  execution : ∀ fuel credit vs xs F W,
    Enter (ValRel C (credit + fuel)) s.params vs xs F W →
    ∃ st U out,
      start (closedEnv m) s.abi.slot xs #[] W.views = some st ∧
      Trace (closedEnv m) F fuel st W U out ∧
      evalModule fuel { m with entryFunc := s.abi.slot } xs W.views = out ∧
      Answer (ValRel C credit) s.result F W U (s.source fuel vs) out ∧
      HeapOK U ∧ Preserves F W U ∧
      (∀ p b i, W.At p b → b.slot = some i → U.gc.heap.seg.isAllocated i = true)

theorem open_world_link_sound {c : OpenComponent} {m : SinterModule}
    (left : Verified C A) (right : Verified C B) (wire : Resolved A B)
    (link : linkComponents A.component B.component = .ok c)
    (close : closeComponent c = .ok m) :
    checkModuleWf m = true ∧ m.entryFunc = A.component.entry ∧
    (∀ i ∈ A.component.privateArenas, i ∉ B.component.privateArenas) ∧
    ∀ s ∈ A.exports ++ B.exports, Linked { C with machine := closedEnv m } m s := by
  obtain ⟨eq, _, _, _, disjoint⟩ := link_sound link
  subst c
  obtain ⟨_, entry, adm⟩ := seal_sound close
  refine ⟨adm.wf, entry, disjoint, ?_⟩
  intro s hs
  constructor
  · exact (List.mem_append.mp hs).elim (left.abi s) (right.abi s)
  intro fuel credit vs xs F W args
  obtain ⟨st,U,out,init,trace,post⟩ :=
    fundamental left right wire (installed_of_admissible adm) fuel s hs credit vs xs F W #[] args
  have path := trace.path
  refine ⟨st, U, out, init, trace, ?_, post, path.summary.2.2.1, path.summary.2.2.2.2,
    fun _ _ _ a i => path.survives a i⟩
  rw [← eval_closed, eval_start, init]
  exact trace.run

#trjitt_verify_axioms fundamental
#trjitt_verify_axioms disjoint_frame_rule
#trjitt_verify_axioms call_with_frame
#trjitt_verify_axioms open_world_link_sound

namespace Example
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

def readABI : ExternSig :=
  { slot := 0, name := "unbox", params := [.i64], result := .i64, borrow := some 0 }

def passABI : ExternSig := { readABI with slot := 1, name := "forward" }

def reader : SinterFunc :=
  SinterFunc.ofSlots "unbox" 1 .i64 #[.i64,.tok,.i64] #[⟨0,2,0,1,1⟩]
    #[.sliceLoad .w64 true 2 0 0 1 8, .ret .i64 2 1] #[0]

def forward : SinterFunc :=
  SinterFunc.ofSlots "forward" 1 .i64 #[.i64,.tok] #[⟨0,1,0,1,1⟩]
    #[.tailCall 0 0 1 1] #[0]

def source : List AnfFunDecl :=
  [{ name := "unbox", params := [(0,.borrowed)], body := .letVal 1 (.projField 0 0) (.ret (.var 1)) },
   { name := "forward", params := [(0,.borrowed)], body := .tailCall 0 [.var 0] }]

/-- The semantic scalar crosses a polymorphic boundary as ctor 0. -/
def spec (a : ExternSig) : BoundarySig :=
  ⟨a, [(.box .word64,.borrowed)], .word64,
   fun fuel vs => evalPureModule fuel ⟨source, a.slot.toNat⟩ (vs.map fun x => .ctor 0 [x])⟩

def client : Interface :=
  ⟨⟨[readABI], [(passABI,forward)], [], 1⟩, [spec readABI], [spec passABI]⟩
def provider : Interface :=
  ⟨⟨[], [(readABI,reader)], [], 0⟩, [], [spec readABI]⟩
def linked := merge client.component provider.component
def program := image linked

theorem assembled :
    linkComponents client.component provider.component = .ok linked ∧
    closeComponent linked = .ok program := ⟨rfl,rfl⟩

private theorem single {C : Language} {n vs xs F W} {a : ExternSig}
    (h : Enter (ValRel C n) (spec a).params vs xs F W) :
    ∃ v p, vs = [v] ∧ xs = [p] ∧ ValRel C n (.box .word64) v p W := by
  have hv := h.argsRel
  change VectorRel _ _ [.box .word64] _ _ at hv
  cases hv with
  | cons x xs => cases xs; exact ⟨_,_,rfl,rfl,x⟩

private theorem idle {F W} (ok : HeapOK W) (h : F.Valid W) : Transition F W W :=
  ⟨ok,ok,h,h,.refl ..,.inl rfl, fun _ => ⟨rfl,rfl⟩, fun _ l n => (n l).elim⟩

private theorem loaded {C : Language} {n v p W}
    (h : ValRel C n (.box .word64) v p W) (ok : HeapOK W) :
    ∃ y, v = .scalar y ∧ W.heap.readMasked .w64 true p 8 = y ∧
      Covers W (W.heap.maskedOff p 8) MemWidth.w64.bytes := by
  have top := h
  rw [ValRel] at top
  obtain ⟨y,b,eq,atP,_,scan,raw⟩ := (top W (future_refl W)).1
  subst v
  have size : b.bytes = 16 := by simp [Block.bytes, Block.fields, scan, raw]
  have bound := (ok.bounds p b atP).2.2.1
  rw [size] at bound
  obtain ⟨_,mask⟩ := ok.mask
  obtain ⟨off,_,read,_⟩ := DirectHeap.direct_word W.heap p 8 0
    (ok.spatial _ _ ok.arena).1 mask (by change p.toNat + 8 + 8 ≤ _; omega)
  refine ⟨y,rfl,read.trans (unbox_bits ok h).1, .inr ⟨p,b,atP,?_⟩⟩
  rw [off, size]
  change p.toNat ≤ p.toNat + 8 ∧ p.toNat + 8 + 8 ≤ p.toNat + 16
  omega

theorem reader_verified (C : Language) : Verified C provider := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨rfl,rfl⟩
  intro e installed fuel _ s hs
  obtain rfl := List.mem_singleton.mp hs
  intro credit vs xs F W hi args
  obtain ⟨v,p,rfl,rfl,rel⟩ := single args
  obtain ⟨y,rfl,read,bounds⟩ := loaded rel args.heap
  obtain ⟨code,hn⟩ := installed (readABI,reader) (by simp [provider])
  change e.code.funcs[(0 : UInt16).toNat]? = some reader at code
  change e.handlers 0 = none at hn
  let st : ExecState := ⟨0,0,0,#[p,0,0],hi,[],W.views,[]⟩
  let after : ExecState := ⟨0,0,1,#[p,0,y],wrRegHi 3 hi 2 0,[],W.views,[]⟩
  have init : start e 0 [p] hi W.views = some st := by
    unfold start
    rw [code]
    rfl
  have ok := args.heap
  have valid := args.frame
  cases fuel with
  | zero => exact ⟨st,W,none,init,.timeout rfl ok valid,trivial⟩
  | succ k =>
    obtain ⟨hf,hf'⟩ := getElem?_eq_some_iff.mp code
    obtain ⟨hv,hv'⟩ := getElem?_eq_some_iff.mp ok.arena
    have first : e.tick st = some (.next after) := by
      have op : reader.getSlot? (0 : UInt32).toNat = some (.sliceLoad .w64 true 2 0 0 1 8) := rfl
      have hb : (0 : UInt16).toNat < reader.blocks.size := by decide
      have view : (0 : UInt16).toNat < W.views.size := hv
      have eq : W.views[(0 : UInt16).toNat] = W.heap := hv'
      simp only [st, Environment.tick, hn, stepState, hf, hf', hb, op, view, eq, ↓reduceDIte]
      change some (StepOutcome.next ⟨0,0,1,#[p,0,W.heap.readMasked .w64 true p 8],
        wrRegHi 3 hi 2 0,[],W.views,[]⟩) = _
      rw [read]
    have allowed : Allowed W W e st := by
      have op : current e st = some (.sliceLoad .w64 true 2 0 0 1 8) := by
        simp only [current, st, code]; rfl
      rw [Allowed, op]
      exact ⟨W.heap, ok.arena, .inl bounds⟩
    have step := idle ok valid
    cases k with
    | zero =>
      exact ⟨st,W,none,init,.next rfl first allowed (.inl rfl) step
        (.timeout rfl ok valid),trivial⟩
    | succ n =>
      have last : e.tick after = some (.returned y W.views []) := by
        simp only [after, Environment.tick, hn, stepState, hf, hf', ↓reduceDIte]
        rfl
      refine ⟨st,W,_,init,.next rfl first allowed (.inl rfl) step
        (.ret rfl ok valid last), ?_⟩
      change W.views = W.views ∧ plus F.kept (ticket .word64 y W) = W.owners ∧
        TT (ValRel { C with machine := e } credit) .word64 F W W (.scalar y) y
      refine ⟨rfl, ?_, return_tt ((word_iff ..).mpr rfl) (.stop _ ok valid)⟩
      have ht : plus F.kept empty = W.owners := args.transfer
      simpa [ticket, Ty.raw] using ht

private def headState (p : UInt64) (hi : Array UInt64) (W : World) : ExecState :=
  ⟨1,0,0,#[p,0],hi,[],W.views,[]⟩

/-- For any callee body accepted at the boundary, the tail instruction
constructs exactly its entry state, including high halves. -/
private theorem tail_entry {e : Environment} {p : UInt64} {W : World} {st : ExecState}
    (code : e.code.funcs[(1 : UInt16).toNat]? = some forward) (hn : e.handlers 1 = none)
    (ready : start e 0 [p] #[] W.views = some st) (hi : Array UInt64) :
    ∃ bank, ∀ t, start e 0 [p] bank W.views = some t →
      e.tick (headState p hi W) = some (.next t) := by
  obtain ⟨hf,hf'⟩ := getElem?_eq_some_iff.mp code
  unfold start at ready
  cases h : e.code.funcs[(0 : UInt16).toNat]? with
  | none => rw [h] at ready; simp at ready
  | some f =>
    rw [h] at ready
    obtain ⟨hc,hc'⟩ := getElem?_eq_some_iff.mp h
    by_cases hb : 0 < f.blocks.size
    · cases rs : f.getArgs f.blocks[0].paramsOff f.blocks[0].paramsCnt with
      | none => simp [hb, rs] at ready
      | some regs =>
        let bank := bindParamsHi f.numRegs.toNat (Array.replicate f.numRegs.toNat 0)
          regs [rdReg hi 0]
        refine ⟨bank, ?_⟩
        intro t ht
        have len : regs.length = 1 := by
          apply Classical.byContradiction; intro ne
          simp [hb,rs,ne] at ready
        unfold start at ht
        rw [h] at ht
        simp [hb, rs, len] at ht
        subst t
        have blk : (0 : UInt16).toNat < forward.blocks.size := by decide
        have op : forward.getSlot? (0 : UInt32).toNat = some (.tailCall 0 0 1 1) := rfl
        have arg : forward.getArgs 0 1 = some [0] := rfl
        simp only [headState, Environment.tick, hn, stepState, hf, hf', blk, op, hc, hc',
          hb, arg, rs, ↓reduceDIte]
        rfl
    · simp [hb] at ready

theorem client_verified (C : Language) : Verified C client := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨rfl,rfl⟩
  intro e installed fuel imp s hs
  obtain rfl := List.mem_singleton.mp hs
  intro credit vs xs F W hi args
  obtain ⟨v,p,rfl,rfl,rel⟩ := single args
  obtain ⟨code,hn⟩ := installed (passABI,forward) (by simp [client])
  change e.code.funcs[(1 : UInt16).toNat]? = some forward at code
  have init : start e 1 [p] hi W.views = some (headState p hi W) := by
    unfold start
    rw [code]
    rfl
  have ok := args.heap
  have valid := args.frame
  cases fuel with
  | zero => exact ⟨_,W,none,init,.timeout rfl ok valid,trivial⟩
  | succ k =>
    have sub : Enter (ValRel { C with machine := e } (credit+k))
        (spec readABI).params [v] [p] F W :=
      ⟨ok,valid,.cons (val_mono rel (future_refl _) (by omega)) .nil,args.transfer,args.lend⟩
    have call := imp k (Nat.lt_succ_self k) (spec readABI) (by simp [client]) credit [v] [p] F W
    obtain ⟨_,_,_,ready,_⟩ := call #[] sub
    obtain ⟨bank,tick⟩ := tail_entry code hn ready hi
    obtain ⟨t,U,out,entry,trace,post⟩ := call bank sub
    have allowed : Allowed W W e (headState p hi W) := by
      have op : current e (headState p hi W) = some (.tailCall 0 0 1 1) := by
        simp only [current, headState, code]; rfl
      rw [Allowed, op]; trivial
    exact ⟨_,U,out,init,.next rfl (tick t entry) allowed (.inl rfl) (idle ok valid) trace,post⟩

theorem dispatch_sound (C : Language) :
    Linked { C with machine := closedEnv program } program (spec passABI) := by
  have wire : Resolved client provider := by
    simp [Resolved, client, provider]
  exact (open_world_link_sound (client_verified C) (reader_verified C) wire
    assembled.1 assembled.2).2.2.2 _ (by simp [client])

#trjitt_verify_axioms dispatch_sound

/-! ## A nonempty physical heap and an end-to-end client observation -/

def bits : UInt64 := 0x800000000000002a
def box (slot : Option Nat) : Block := ⟨0, [], [bits], slot, 0⟩

def view (slot : Option Nat) : ArenaView :=
  ⟨0x100000,255,256,ByteArray.mk (Array.replicate 128 0 ++
    #[if slot.isSome then 0 else 1,0,0,0,0,0,0,1,42,0,0,0,0,0,0,128] ++
    Array.replicate 128 0)⟩

def world (slot : Option Nat) (g : GC) : World :=
  ⟨[(128,box slot)], if slot.isSome then empty else token 128, g, view slot, #[view slot]⟩

private theorem located {opt : Option Nat} {g : GC} {p : UInt64} {b : Block} :
    (world opt g).At p b ↔ p = 128 ∧ b = box opt := by
  simp [World.At, world]

private theorem image_box (opt : Option Nat) (g : GC) :
    Stored (view opt) 128 ((box opt).words ((world opt g).rc 128 (box opt))) := by
  intro i w h
  cases i with
  | zero =>
    cases h
    cases opt with
    | none =>
      change baReadU64LE (view none).bytes 128 = packSplitObjHdr 1 0 0 1 ∧
        ∀ j : Fin 8, (view none).bytes[128 + j.val]? =
          some ((packSplitObjHdr 1 0 0 1 >>> (8*j.val).toUInt64).toUInt8)
      decide +kernel
    | some i =>
      change baReadU64LE (view (some 0)).bytes 128 = packSplitObjHdr 0 0 0 1 ∧
        ∀ j : Fin 8, (view (some 0)).bytes[128 + j.val]? =
          some ((packSplitObjHdr 0 0 0 1 >>> (8*j.val).toUInt64).toUInt8)
      decide +kernel
  | succ i =>
    cases i with
    | zero =>
      cases h
      cases opt with
      | none => decide +kernel
      | some i =>
        change baReadU64LE (view (some 0)).bytes 136 = bits ∧
          ∀ j : Fin 8, (view (some 0)).bytes[136+j.val]? = some ((bits >>> (8*j.val).toUInt64).toUInt8)
        decide +kernel
    | succ i => simp [Block.words, Block.fields, box] at h

private theorem world_ok (opt : Option Nat) (g : GC)
    (shared : ∀ i, opt = some i → g.heap.seg.isAllocated i = true ∧
      g.heap.seg.isOwned i = false ∧ g.heap.rc i = 0 ∧ g.heap.tag i = 0) :
    HeapOK (world opt g) := by
  refine ⟨rfl,⟨8,rfl⟩,?_,?_,?_,by simp [world],?_,?_,?_,?_,?_,?_,?_⟩
  · intro i v h
    obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp h
    change i < 1 at lt
    obtain rfl : i = 0 := by omega
    subst v
    refine ⟨?_,?_,?_⟩
    · cases opt with
      | none => exact (by decide +kernel : (view none).wf = true)
      | some i => exact (by decide +kernel : (view (some 0)).wf = true)
    · cases opt with
      | none => change (view none).basePtr.toNat + (view none).bytes.size ≤ 2^64; decide +kernel
      | some i => change (view (some 0)).basePtr.toNat + (view (some 0)).bytes.size ≤ 2^64; decide +kernel
    · intro j u hj ne
      have bound := (getElem?_eq_some_iff.mp hj).1
      change j < 1 at bound
      omega
  · intro p pos
    cases opt with
    | none =>
      have eq : p = 128 := by
        apply Classical.byContradiction; intro ne
        simp [world, token, Ne.symm ne] at pos
      exact ⟨_, located.mpr ⟨eq,rfl⟩, rfl⟩
    | some i => exact False.elim (Nat.lt_irrefl 0 pos)
  · intro p b c a d
    exact (located.mp a).2.trans (located.mp d).2.symm
  · intro p b q c a d ne
    exact (ne ((located.mp a).1.trans (located.mp d).1.symm)).elim
  · intro p b a
    obtain ⟨rfl,rfl⟩ := located.mp a
    change 128 ≤ (128 : Nat) ∧ 128 % 8 = 0 ∧ 128 + 16 ≤ 256 ∧ 0 < 256 ∧ 1 < 256
    decide
  · intro p b a sl
    obtain ⟨rfl,rfl⟩ := located.mp a
    change opt = none at sl
    subst opt
    change 0 < 1 ∧ 1 < (2:Nat)^32
    decide
  · intro p b a
    obtain ⟨rfl,rfl⟩ := located.mp a
    exact image_box opt g
  · intro p b q a mem
    obtain ⟨rfl,rfl⟩ := located.mp a
    contradiction
  · intro p b i a h
    obtain ⟨rfl,rfl⟩ := located.mp a
    exact shared i h
  · intro p b q c _ a d _ _
    exact (located.mp a).1.trans (located.mp d).1.symm

def localHeap := world none { heap := {}, participants := 0 }
def borrow : Frame := ⟨token 128,token 128,1⟩

theorem borrow_ok : HeapOK localHeap ∧ borrow.Valid localHeap := by
  refine ⟨world_ok _ _ (by simp), fun _ => Nat.le_refl _, ?_⟩
  intro p
  change token 128 p ≤ token 128 p * 2
  omega

theorem boxed (C : Language) (n : Nat) (opt : Option Nat) (g : GC) :
    ValRel C n (.box .word64) (.scalar bits) 128 (world opt g) := by
  rw [ValRel]
  intro U h
  have atU := h.grows 128 (box opt) (located.mpr ⟨rfl,rfl⟩)
  exact ⟨⟨bits,_,rfl,atU,rfl,rfl,rfl⟩,
    fun _ _ => ⟨⟨bits,_,rfl,atU,rfl,rfl,rfl⟩,trivial⟩⟩

theorem admitted (C : Language) (n : Nat) :
    Enter (ValRel C n) (spec passABI).params [.scalar bits] [128] borrow localHeap := by
  refine ⟨borrow_ok.1,borrow_ok.2,.cons (boxed ..) .nil,rfl,?_⟩
  have loc : localHeap.Local 128 := ⟨_,located.mpr ⟨rfl,rfl⟩,rfl⟩
  intro p
  simp [charge, spec, ticket, Ty.raw, loc, plus, empty, borrow]

def language : Language :=
  ⟨fun _ _ => none, fun _ => [], source, closedEnv program, 2⟩

/-- Derive the high-bit result via the distinguishing continuation of
the linked proof. No evaluation of the linked binary in this proof. -/
theorem linked_high_bit :
    ∃ vs snaps, evalModule 3 program [128] localHeap.views = some (.returned bits vs snaps) ∧
      ∀ off, off < 16 → ∃ v, vs[0]? = some v ∧ v.basePtr = localHeap.heap.basePtr ∧
        v.bytes[128 + off]? = localHeap.heap.bytes[128 + off]? := by
  obtain ⟨_,U,out,_,trace,ev,post,ok,_,_⟩ := (dispatch_sound language).execution
    3 1 _ _ _ _ (admitted language 4)
  change evalModule 3 program [128] localHeap.views = out at ev
  change Answer (ValRel language 1) .word64 borrow localHeap U (some (.scalar bits)) out at post
  cases out with
  | none => contradiction
  | some out =>
    cases out with
    | next | trapped => contradiction
    | returned y vs snaps =>
      obtain ⟨rfl,_,tt⟩ := post
      have result := observe_word tt
      subst y
      refine ⟨_,_,ev,?_⟩
      intro off ho
      have a : localHeap.At 128 (box none) := located.mpr ⟨rfl,rfl⟩
      have pin : Pinned borrow 128 (box none) := .inr (by decide)
      obtain ⟨_,_,_,read⟩ := nonmoving_ffi_borrow_sound trace.path a pin
      obtain ⟨_,_,_,old,new⟩ := read off ho
      exact ⟨_,ok.arena,trace.path.summary.2.2.2.2.base.symm,new.trans old.symm⟩

/-! ## A real handshake and three #tooth counterexamples -/

def sync : GC :=
  { heap := { sampleHeap with phase := .sync1, refs := fun _ => [] }
    participants := 1, ack := fun _ => 1 }

def snapshot := (enterSync2 sync [0]).getD sync
def events : List Event := [.ack 0, .mark, .alloc 0 0 7 [], .scan, .ack 0]
def drained := (run snapshot events).getD snapshot
def swept := (enterSweep drained).getD drained

def sharedIn := world (some 0) snapshot
def sharedOut := world (some 0) swept
def noRoots : Frame := ⟨empty,empty,0⟩

theorem live_epoch : Epoch sharedIn sharedOut := by
  refine ⟨sync,snapshot,[0],events,drained,rfl,rfl,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro i path
    induction path with
    | root mem => obtain rfl := List.mem_singleton.mp mem; rfl
    | edge _ mem _ => change _ ∈ ([] : List Nat) at mem; contradiction
  · intro p b i a sl
    obtain ⟨_,rfl⟩ := located.mp a
    cases sl
    exact .root (by simp)

theorem ffi_across_collection :
    Path noRoots sharedIn sharedOut ∧
    sharedIn.gc.heap.seg.isAllocated 7 = false ∧ sharedOut.gc.heap.seg.isAllocated 7 = true ∧
    ∀ off, off < 16 →
      address sharedIn 128 off = address sharedOut 128 off ∧
      sharedIn.heap.bytes[128 + off]? = sharedOut.heap.bytes[128 + off]? := by
  have old : HeapOK sharedIn := world_ok _ _ (by
    intro i h; cases h; exact ⟨rfl,rfl,rfl,rfl⟩)
  have new : HeapOK sharedOut := world_ok _ _ (by
    intro i h; cases h; exact ⟨rfl,rfl,rfl,rfl⟩)
  have path : Path noRoots sharedIn sharedOut :=
    .more ⟨old,new,⟨fun _ => Nat.le_refl _,fun _ => Nat.zero_le _⟩,
      ⟨fun _ => Nat.le_refl _,fun _ => Nat.zero_le _⟩,
      ⟨rfl,fun _ _ a _ => a,fun _ _ _ _ => rfl⟩,.inr live_epoch,
      fun _ => ⟨rfl,rfl⟩,fun _ l n => (n l).elim⟩
      (.stop _ new ⟨fun _ => Nat.le_refl _,fun _ => Nat.zero_le _⟩)
  refine ⟨path,rfl,rfl,?_⟩
  intro off lt
  have a : sharedIn.At 128 (box (some 0)) := located.mpr ⟨rfl,rfl⟩
  obtain ⟨_,_,_,read⟩ := nonmoving_ffi_borrow_sound path a (.inl rfl)
  obtain ⟨same,_,_,l,r⟩ := read off lt
  exact ⟨same,l.trans r.symm⟩

def moved : World :=
  let v := { localHeap.heap with basePtr := 0x200000 }
  { localHeap with heap := v, views := #[v] }

/-- #tooth Copying every byte and keeping the numerical offset still
invalidates the raw address when the arena is relocated. -/
theorem tooth_moving :
    moved.heap.bytes = localHeap.heap.bytes ∧
    address moved 128 8 ≠ address localHeap 128 8 ∧ ¬ Path borrow localHeap moved := by
  have ne : address moved 128 8 ≠ address localHeap 128 8 := by decide +kernel
  refine ⟨rfl,ne,?_⟩
  intro path
  apply ne
  rw [address,address,path.summary.2.2.2.2.base]

def dropped : World :=
  let v := localHeap.heap.writeMasked .w32 128 0 0
  { localHeap with cells := [], owners := empty, heap := v, views := #[v] }

/-- With the owned convention there is no residual root. The same
physical last-drop store is legal for this caller. -/
theorem owned_drop :
    Enter (ValRel language 2) [(.box .word64,.owned)] [.scalar bits] [128] noRoots localHeap ∧
    Transition noRoots localHeap dropped ∧ Released localHeap dropped 128 := by
  have a : localHeap.At 128 (box none) := located.mpr ⟨rfl,rfl⟩
  have loc : localHeap.Local 128 := ⟨_,a,rfl⟩
  have valid : noRoots.Valid localHeap := ⟨fun _ => Nat.zero_le _,fun _ => Nat.zero_le _⟩
  have gone : ¬ dropped.Local 128 := by simp [World.Local, World.At, dropped]
  have ok : HeapOK dropped := by
    refine ⟨rfl,⟨8,rfl⟩,?_,fun _ h => (Nat.lt_irrefl _ h).elim,
      ?_,by simp [dropped],?_,?_,?_,?_,?_,?_,?_⟩
    · intro i v h
      obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp h
      change i < 1 at lt
      obtain rfl : i = 0 := by omega
      subst v
      refine ⟨(by decide +kernel : dropped.heap.wf = true),
        (by decide +kernel : dropped.heap.basePtr.toNat + dropped.heap.bytes.size ≤ 2^64),?_⟩
      intro j u hj ne
      have bound := (getElem?_eq_some_iff.mp hj).1
      change j < 1 at bound
      omega
    all_goals simp [World.At,dropped]
  refine ⟨⟨borrow_ok.1,valid,.cons (boxed ..) .nil,?_,fun _ => Nat.le_refl _⟩,
    ⟨borrow_ok.1,ok,valid,⟨fun _ => Nat.le_refl _,fun _ => Nat.zero_le _⟩,
      ⟨rfl,?_,?_⟩,.inl rfl,?_,?_⟩,loc,gone⟩
  · funext q
    simp [charge, ticket, Ty.raw, loc, plus, noRoots, empty]
    rfl
  · intro p b hb protectedAt
    have noneProtected (q) (h : Protected noRoots localHeap q) : False := by
      induction h with
      | root pos => exact Nat.lt_irrefl _ pos
      | shared cell sl => obtain ⟨_,rfl⟩ := located.mp cell; contradiction
      | edge _ _ _ ih => exact ih
    exact (noneProtected _ protectedAt).elim
  · intro p b hb pin
    obtain ⟨_,rfl⟩ := located.mp hb
    rcases pin with bad | bad
    · contradiction
    · exact (Nat.lt_irrefl _ bad).elim
  · intro same
    have ne : localHeap.heap.bytes[128]? ≠ dropped.heap.bytes[128]? := by decide +kernel
    exact (ne (congrArg (fun bytes : ByteArray => bytes[128]?) same)).elim
  · rintro p ⟨b,h,_⟩ _
    obtain ⟨rfl,_⟩ := located.mp h
    decide +kernel

/-- #tooth A borrower has a nonempty share. Consuming the last root
would remove the object from its caller's frame. -/
theorem tooth_borrowed_drop :
    Released localHeap dropped 128 ∧ ¬ Preserves borrow localHeap dropped := by
  have a : localHeap.At 128 (box none) := located.mpr ⟨rfl,rfl⟩
  have gone : ¬ dropped.Local 128 := by simp [World.Local, World.At, dropped]
  refine ⟨⟨⟨_,a,rfl⟩,gone⟩,?_⟩
  intro h
  exact gone ⟨_,h.frame _ _ a (.root (by decide)),rfl⟩

/-- Deliberately bypass the deletion barrier. Slot 3 was reachable from
root 1 before the overwrite. With no log the two scans visit only 1. -/
def broken : GC :=
  let h := { sampleHeap with phase := .mark, refs := fun i => if i = 1 then [1] else sampleHeap.refs i }
  let g : GC := { heap := h, participants := 1, todo := [1] }
  ((run g [.scan,.scan,.publish,.ack 0]).bind enterSweep).getD g

theorem tooth_missing_barrier :
    Reachable sampleHeap [1] 3 ∧ broken.heap.seg.isAllocated 3 = false ∧
    ¬ Epoch (world (some 3) { heap := sampleHeap, participants := 1 }) (world (some 3) broken) := by
  have old : HeapOK (world (some 3) { heap := sampleHeap, participants := 1 }) := world_ok _ _ (by
    intro i h; cases h; exact ⟨rfl,rfl,rfl,rfl⟩)
  have a : (world (some 3) { heap := sampleHeap, participants := 1 }).At 128 (box (some 3)) := located.mpr ⟨rfl,rfl⟩
  have dead : broken.heap.seg.isAllocated 3 = false := by decide +kernel
  refine ⟨tooth_missing_satb_barrier_reclaims_live.1,dead,?_⟩
  intro bad
  have live := satb_live (i := 3) old a rfl bad
  change broken.heap.seg.isAllocated 3 = true at live
  rw [dead] at live
  contradiction

#trjitt_verify_axioms linked_high_bit
#trjitt_verify_axioms ffi_across_collection
#trjitt_verify_axioms tooth_moving
#trjitt_verify_axioms owned_drop
#trjitt_verify_axioms tooth_borrowed_drop
#trjitt_verify_axioms tooth_missing_barrier

/-! ## A recursive sum and the guard on child observations -/

def treeLang : Language :=
  { language with ctors := fun family tag =>
      if family = 0 then
        if tag = 0 then some [.word64]
        else if tag = 1 then some [.mu 0, .mu 0] else none
      else none }

/-- #tooth A bogus raw leaf passes the outer layout check but fails
on the first unfolding, on the very same well-formed heap. -/
theorem tooth_later :
    ValRel treeLang 0 (.mu 0) (.ctor 0 [.scalar 0]) 128 localHeap ∧
    ¬ ValRel treeLang 1 (.mu 0) (.ctor 0 [.scalar 0]) 128 localHeap ∧
    ∀ k, ValRel treeLang k (.mu 0) (.ctor 0 [.scalar bits]) 128 localHeap := by
  have loc : localHeap.At 128 (box none) := located.mpr ⟨rfl,rfl⟩
  refine ⟨?_,?_,?_⟩
  · rw [ValRel]
    intro U h
    exact ⟨⟨_,[.word64],h.grows _ _ loc,rfl,rfl,rfl,.cons trivial .nil⟩,
      fun j lt => (Nat.not_lt_zero j lt).elim⟩
  · intro bad
    obtain ⟨b,ts,a,_,ty,_,fields⟩ := unfold_mu bad
    have shape := borrow_ok.1.unique _ _ _ a loc
    subst b
    have tsEq : [Ty.word64] = ts := Option.some.inj ty
    subst ts
    change VectorRel _ _ [.word64] [.scalar 0] [bits] at fields
    cases fields with
    | cons head _ =>
      have ne : (0 : UInt64) ≠ bits := by decide
      exact ne (PureVal.scalar.inj ((word_iff ..).mp head))
  · intro k
    rw [ValRel]
    intro U h
    have atU := h.grows _ _ loc
    refine ⟨⟨_,[.word64],atU,rfl,rfl,rfl,.cons trivial .nil⟩,?_⟩
    intro j _
    exact ⟨⟨_,[.word64],atU,rfl,rfl,rfl,.cons ((word_iff ..).mpr rfl) .nil⟩,trivial⟩

/-- #tooth A correct mask alone is insufficient when a wrapper gives
the guest the host's view id. -/
theorem tooth_wrong_view :
    localHeap.heap.wf = true ∧
    localHeap.heap.readMasked .w64 true 128 8 = bits ∧
    (localHeap.heap.writeMasked .w64 128 8 0).readMasked .w64 true 128 8 = 0 ∧
    bits ≠ 0 := by decide +kernel

/-! ## PAP with a specialized one-target dispatcher

With one known target, no captures and an identity body the dispatcher
can return register one. Even here fuel differs. The source needs two
ticks for saturation and the body. The SSA specialization takes one.
The proof below quantifies over every permitted argument and future heap.
-/

def identityCode : SinterFunc :=
  SinterFunc.ofSlots "__sinter_apply_1" 2 .i64 #[.i64,.i64,.tok] #[⟨0,1,0,2,2⟩]
    #[.ret .i64 1 2] #[0,1]

def papLang : Language :=
  { language with
    pureCode := [{name := "id", params := [(0,.owned)], body := .ret (.var 0)}]
    machine := closedEnv { funcs := #[identityCode], entryFunc := 0 }
    applySlot := 0 }

def papTy := Ty.arrow .word64 .word64
def papVal := PureVal.pap 0 1 []
def papBlock : Block := ⟨closureObjTag,[packPapMeta 0 1 0],[],some 0,0⟩

private theorem pap_tick (x : UInt64) (vs : Array ArenaView) :
    papLang.machine.tick ⟨0,0,0,#[128,x,0],#[],[],vs,[]⟩ = some (.returned x vs []) := by
  have hf : (0 : UInt16).toNat < papLang.machine.code.funcs.size := by decide
  have he : papLang.machine.code.funcs[(0 : UInt16).toNat] = identityCode := rfl
  have hb : (0 : UInt16).toNat < identityCode.blocks.size := by decide
  have hn : papLang.machine.handlers 0 = none := rfl
  have op : identityCode.getSlot? (0 : UInt32).toNat = some (.ret .i64 1 2) := rfl
  simp only [Environment.tick, hn, stepState, hf, he, hb, op, ↓reduceDIte]
  rfl

private theorem identity_apply {W : World} (a : W.At 128 papBlock)
    (j : Nat) : Apply papLang j (ValRel papLang j) papTy papVal 128 W := by
  intro arg x F pre
  have raw : ValRel papLang j .word64 arg x W := by
    cases pre.argsRel with
    | cons _ tail => cases tail with | cons h _ => exact h
  obtain rfl := (word_iff ..).mp raw
  have shared : ¬ W.Local 128 := by
    rintro ⟨b,h,sl⟩
    have eq := pre.heap.unique _ _ _ a h
    subst b
    contradiction
  have balance : plus F.kept (ticket .word64 x W) = W.owners := by
    have eq := pre.transfer
    simp [charge,ticket,Ty.raw,papTy,shared] at eq ⊢
    exact eq
  let st : ExecState := ⟨0,0,0,#[128,x,0],#[],[],W.views,[]⟩
  have done (i n : Nat) : ExpRel papLang j .word64 F W (i+1)
      (evalPureApply (n+2) papLang.pureCode papVal [.scalar x])
      (start papLang.machine 0 [128,x] #[] W.views) := by
    have tick : papLang.machine.tick st = some (.returned x W.views []) := pap_tick ..
    exact ⟨st,W,_,rfl,.ret rfl pre.heap pre.frame tick,rfl,balance,
      return_tt raw (.stop _ pre.heap pre.frame)⟩
  have timeout (n : Nat) (lt : n < 2) : ExpRel papLang j .word64 F W 0
      (evalPureApply n papLang.pureCode papVal [.scalar x])
      (start papLang.machine 0 [128,x] #[] W.views) := by
    refine ⟨st,W,none,rfl,.timeout rfl pre.heap pre.frame,?_⟩
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> trivial
  constructor
  · intro fuel _
    cases fuel with
    | zero => exact ⟨0,timeout 0 (by decide)⟩
    | succ i => exact ⟨2,done i 0⟩
  · intro n _
    match n with
    | 0 => exact ⟨0,timeout 0 (by decide)⟩
    | 1 => exact ⟨0,timeout 1 (by decide)⟩
    | n+2 => exact ⟨1,done 0 n⟩

theorem pap_related {W : World} (a : W.At 128 papBlock) (k : Nat) :
    ValRel papLang k papTy papVal 128 W := by
  rw [ValRel]
  intro U future
  have atU := future.grows _ _ a
  have layer (R : Rel) : Layer papLang R papTy papVal 128 U :=
    ⟨0,1,[],papBlock,[],identityCode,_,rfl,by decide,by decide,by decide,
      atU,rfl,rfl,rfl,.nil,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨layer _,fun j _ => ⟨layer _,identity_apply atU j⟩⟩

def papView : ArenaView :=
  ⟨0x100000,255,256,ByteArray.mk (Array.replicate 128 0 ++
    #[0,0,0,0,254,255,1,0,1,0,2,0,0,0,0,0] ++ Array.replicate 128 0)⟩

def papWorld : World :=
  ⟨[(128,papBlock)],empty,
    { sync with heap := { sync.heap with tag := fun _ => closureObjTag } },papView,#[papView]⟩

private theorem pap_heap : HeapOK papWorld := by
  have one (p b) : papWorld.At p b → p = 128 ∧ b = papBlock := by
    simp [World.At,papWorld]
  refine ⟨rfl,⟨8,rfl⟩,?_,fun _ pos => (Nat.lt_irrefl _ pos).elim,?_,
    by simp [papWorld],?_,?_,?_,?_,?_,?_,?_⟩
  · intro i v h
    obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp h
    change i < 1 at lt
    obtain rfl : i = 0 := by omega
    subst v
    refine ⟨(by decide +kernel : papWorld.heap.wf = true),
      (by decide +kernel : papWorld.heap.basePtr.toNat + papWorld.heap.bytes.size ≤ 2^64),?_⟩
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
  · intro p b h i w hw
    obtain ⟨rfl,rfl⟩ := one _ _ h
    match i with
    | 0 => cases hw; decide +kernel
    | 1 => cases hw; decide +kernel
    | n+2 => simp [papBlock,Block.words,Block.fields] at hw
  · intro p b q h mem even
    obtain ⟨rfl,rfl⟩ := one _ _ h
    obtain rfl := List.mem_singleton.mp mem
    contradiction
  · intro p b i h sl
    obtain ⟨rfl,rfl⟩ := one _ _ h
    cases sl
    decide +kernel
  · intro p b q c _ h g _ _
    exact (one _ _ h).1.trans (one _ _ g).1.symm

theorem pap_call (k : Nat) (x : UInt64) :
    checkModuleWf papLang.machine.code = true ∧
    ExpRel papLang (k+1) .word64 noRoots papWorld 1 (some (.scalar x))
      (start papLang.machine 0 [128,x] #[] papWorld.views) := by
  have a : papWorld.At 128 papBlock := by simp [World.At,papWorld]
  have args : Enter (ValRel papLang (k+1)) [(papTy,.owned),(.word64,.owned)]
      [papVal,.scalar x] [128,x] noRoots papWorld := by
    refine ⟨pap_heap,⟨fun _ => Nat.le_refl _,fun _ => Nat.zero_le _⟩,
      .cons (pap_related a _) (.cons ((word_iff ..).mpr rfl) .nil),?_,?_⟩
    · have shared : ¬ papWorld.Local 128 := by simp [World.Local,World.At,papWorld,papBlock]
      simp [charge,ticket,Ty.raw,papTy,shared,plus,noRoots,empty]
      rfl
    · exact fun _ => Nat.le_refl _
  have fwd := apply_later (pap_related a (k+2)) (future_refl _) args 1 (by omega)
  obtain ⟨n,st,U,out,init,trace,post⟩ := fwd
  have step : st = ⟨0,0,0,#[128,x,0],#[],[],papWorld.views,[]⟩ := (Option.some.inj init).symm
  subst st
  have value := trace.run
  rw [Environment.run, pap_tick] at value
  change some (StepOutcome.returned x papWorld.views []) = out at value
  subst out
  refine ⟨rfl,_,U,_,init,trace,?_⟩
  match n with
  | 0 => contradiction
  | 1 => contradiction
  | n+2 => exact post

#trjitt_verify_axioms pap_call

end Example
end Sinter.Cert.LogicalRelation
