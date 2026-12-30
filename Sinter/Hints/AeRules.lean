/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.RegisterFacts

/-! A proof-carrying scalar extension of AE. Replay reads both instruction
slabs independently. Slot counts may differ. Only total word operations in
a straight-line entry are admitted, so deleting a dead subterm cannot hide
a trap, an observation or a memory effect. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Sinter.Hints
open Sinter.Ir Sinter.Ir.RegisterFacts

def state (fid b : UInt16) (pc : UInt32) (r u : Words) (frs : List CallFrame) (a : Memory)
    (sn : List ObserveSnap) : ExecState :=
  { funcId := fid, blkId := b, pc, regs := r, regsHi := u,
    frames := frs, arenas := a, snaps := sn }

def FuncAt (m : SinterModule) (fid : UInt16) (f : SinterFunc) : Prop :=
  ∃ h : fid.toNat < m.funcs.size, m.funcs[fid.toNat] = f



inductive AePat where
  | var (r : VReg)
  | lit (w : UInt64)
  | bin (op : AluOp) (x y : AePat)
  deriving DecidableEq, Repr

def evalPat : AePat → (VReg → UInt64) → UInt64
  | .var r, env => env r
  | .lit w, _ => w
  | .bin op x y, env => (evalAlu op (evalPat x env) (evalPat y env)).getD 0

structure UserAeRule where
  name : String
  lhs : AePat
  rhs : AePat
  sound : ∀ env, evalPat lhs env = evalPat rhs env

namespace UserAeRule

abbrev Subst := VReg → AePat

def inst (σ : Subst) : AePat → AePat
  | .var r => σ r
  | .lit w => .lit w
  | .bin op x y => .bin op (inst σ x) (inst σ y)

theorem inst_eval (σ : Subst) (env : VReg → UInt64) (p : AePat) :
    evalPat (inst σ p) env = evalPat p (fun i => evalPat (σ i) env) := by
  induction p <;> simp_all [inst, evalPat]

/-- Infer bindings, then compare the entire instantiated pattern.
This last comparison checks repeated variables, opcodes and constants. -/
def infer : AePat → AePat → Subst → Subst
  | .var i, p, σ => fun j => if i = j then p else σ j
  | .bin _ a b, .bin _ x y, σ => infer b y (infer a x σ)
  | _, _, σ => σ

def cost : AePat → Nat
  | .var _ => 0
  | .lit _ => 1
  | .bin _ a b => cost a + cost b + 1

/-- Each member carries its equivalence to the class representative.
The proof erases, leaving just the expression. -/
abbrev Member (root : AePat) := { q : AePat // ∀ env, evalPat q env = evalPat root env }

def fire {root : AePat} (q : Member root) (r : UserAeRule) : Option (Member root) :=
  let σ := infer r.lhs q.val AePat.var
  if matched : inst σ r.lhs = q.val then
    some ⟨inst σ r.rhs, by
      intro env
      rw [inst_eval, ← r.sound, ← inst_eval, matched, q.property]⟩
  else none

/-- Keep equal-cost intermediates. They can expose another rule on a
later pass. The bound limits search, never the validity of a merge. -/
def expand {root : AePat} (rs : List UserAeRule) (nodes : List (Member root)) :
    List (Member root) :=
  nodes.foldl (init := nodes) fun seen q =>
    rs.foldl (init := seen) fun acc r =>
      if acc.length ≥ 32 then acc
      else match fire q r with
        | none => acc
        | some next =>
          if acc.any (fun p => p.val == next.val) || cost next.val > cost root then acc
          else next :: acc

def saturate {root : AePat} (rs : List UserAeRule) :
    Nat → List (Member root) → List (Member root)
  | 0, nodes => nodes
  | k+1, nodes =>
    let more := expand rs nodes
    if more.length = nodes.length then nodes else saturate rs k more

def extract (rs : List UserAeRule) (p : AePat) : Member p :=
  let seed : Member p := ⟨p,fun _ => rfl⟩
  (saturate rs 4 [seed]).foldl (init := seed) fun best q =>
    if cost q.val < cost best.val then q else best

def rewrite (rs : List UserAeRule) : AePat → AePat
  | .bin op x y => (extract rs (.bin op (rewrite rs x) (rewrite rs y))).val
  | p => (extract rs p).val

theorem rewrite_eval (rs : List UserAeRule) (p : AePat) (env : VReg → UInt64) :
    evalPat (rewrite rs p) env = evalPat p env := by
  induction p with
  | var i => exact (extract rs (.var i)).property env
  | lit w => exact (extract rs (.lit w)).property env
  | bin op x y ihx ihy =>
    rw [rewrite, (extract rs _).property, evalPat, evalPat, ihx, ihy]

end UserAeRule

inductive AeViolation where
  | malformed (fn : UInt16)
  | unsupported (fn : String) (pc : UInt32)
  | signatureMismatch (fn : String)
  | wrongResult (fn : String) (expected actual : AePat)
  | noGain (fn : String)
  deriving DecidableEq, Repr

namespace DomainAe

def total : AluOp → Bool
  | .udiv64 | .urem64 | .sdiv64 | .srem64
  | .udiv32 | .urem32 | .sdiv32 | .srem32 => false
  | _ => true

private theorem total_ok (op : AluOp) (h : total op = true) (x y : UInt64) :
    evalAlu op x y = some ((evalAlu op x y).getD 0) := by
  cases op <;> simp only [total, Bool.false_eq_true] at h <;> try contradiction
  all_goals simp only [evalAlu, Option.getD_some]

abbrev Symbols := VReg → AePat

def put (t : Symbols) (d : VReg) (p : AePat) : Symbols :=
  fun i => if d = i then p else t i

def trace (f : SinterFunc) : Nat → UInt32 → Symbols → Except AeViolation AePat
  | 0, pc, _ => .error (.unsupported f.name pc)
  | k+1, pc, t =>
    match f.getSlot? pc.toNat with
    | some (.alu op d x y) =>
      if total op ∧ d.toNat < f.numRegs.toNat then
        trace f k (pc+1) (put t d (.bin op (t x) (t y)))
      else .error (.unsupported f.name pc)
    | some (.const64 .i64 d w) =>
      if d.toNat < f.numRegs.toNat then trace f k (pc+1) (put t d (.lit w))
      else .error (.unsupported f.name pc)
    | some (.ret .i64 r _) => .ok (t r)
    | _ => .error (.unsupported f.name pc)

def Agrees (env : VReg → UInt64) (t : Symbols) (r : Words) :=
  ∀ i, evalPat (t i) env = rd r i

theorem put_ok {env : VReg → UInt64} {t : Symbols} {r : Words}
    (h : Agrees env t r) (d : VReg) (p : AePat) (hd : d.toNat < r.size) :
    Agrees env (put t d p) (wr r d (evalPat p env)) := by
  intro i
  rw [rd_wr _ _ _ _ hd]
  unfold put
  split <;> first | rfl | apply h

/-- A trace is also a proof of termination within the decoded slot count.
High words may be arbitrary throughout. No accepted slot reads them. -/
theorem trace_sound {m : SinterModule} {f : SinterFunc} (hm : FuncAt m m.entryFunc f)
    (hb : 0 < f.blocks.size) (a : Array ArenaView) (env : VReg → UInt64) (p : AePat)
    (k : Nat) (pc : UInt32) (t : Symbols) (r u : Words)
    (sz : r.size = f.numRegs.toNat) (agree : Agrees env t r)
    (ok : trace f k pc t = .ok p) (extra : Nat) :
    runSteps (extra+k) m (state m.entryFunc 0 pc r u [] a []) =
      some (.returned (evalPat p env) a []) := by
  induction k generalizing pc t r u with
  | zero => simp [trace] at ok
  | succ k ih =>
    obtain ⟨hi, he⟩ := hm
    rw [trace] at ok
    rw [Nat.add_succ, runSteps]
    have hb' : (0 : UInt16).toNat < f.blocks.size := hb
    split at ok
    · rename_i op d x y hs
      split at ok <;> try contradiction
      rename_i safe
      let q := AePat.bin op (t x) (t y)
      have hv : evalAlu op (rd r x) (rd r y) = some (evalPat q env) := by
        rw [← agree x, ← agree y]
        exact total_ok op safe.1 _ _
      have step : stepState m (state m.entryFunc 0 pc r u [] a []) =
          some (.next (state m.entryFunc 0 (pc+1) (wr r d (evalPat q env)) u [] a [])) := by
        unfold stepState stepWith
        simp only [state, hi, he, hb', hs, ↓reduceDIte]
        change (match evalAlu op (rd r x) (rd r y) with
          | some w => some (StepOutcome.next (state m.entryFunc 0 (pc+1) (wr r d w) u [] a []))
          | none => some (.trapped 1 a [])) = _
        rw [hv]
        rfl
      rw [step]
      exact ih _ _ _ _ (by simp [sz]) (put_ok agree d q (sz.symm ▸ safe.2)) ok
    · rename_i d w hs
      split at ok <;> try contradiction
      rename_i safe
      have step : stepState m (state m.entryFunc 0 pc r u [] a []) =
          some (.next (state m.entryFunc 0 (pc+1) (wr r d w) (wr (pad r.size u) d 0) [] a [])) := by
        unfold stepState stepWith
        simp only [state, hi, he, hb', hs, ↓reduceDIte]
        rfl
      rw [step]
      exact ih _ _ _ _ (by simp [sz]) (put_ok agree d (.lit w) (sz.symm ▸ safe)) ok
    · rename_i x tok hs
      cases ok
      rw [agree]
      unfold stepState stepWith
      simp only [state, hi, he, hb', hs, ↓reduceDIte]
    · contradiction

structure Summary where
  name : String
  regs : UInt16
  formals : List VReg
  slots : Nat
  result : AePat

def summarize (m : SinterModule) : Except AeViolation Summary :=
  if hf : m.entryFunc.toNat < m.funcs.size then
    let f := m.funcs[m.entryFunc.toNat]
    if hb : 0 < f.blocks.size then
      let b := f.blocks[0]
      match f.getArgs b.paramsOff b.paramsCnt with
      | some args =>
        match trace f f.numOps.toNat b.startOp AePat.var with
        | .ok p => .ok ⟨f.name,f.numRegs,args,f.numOps.toNat,p⟩
        | .error e => .error e
      | none => .error (.malformed m.entryFunc)
    else .error (.malformed m.entryFunc)
  else .error (.malformed m.entryFunc)

theorem summary_sound {m : SinterModule} {s : Summary} (ok : summarize m = .ok s)
    (args : List UInt64) (a : Array ArenaView) (extra : Nat) :
    evalModule (extra+s.slots) m args a =
      if s.formals.length == args.length then
        let r := bindParams (Array.replicate s.regs.toNat 0) s.formals args
        some (.returned (evalPat s.result (rd r)) a [])
      else none := by
  unfold summarize at ok
  split at ok <;> try contradiction
  rename_i hf
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i hb
  split at ok <;> try contradiction
  rename_i params hp
  split at ok <;> try contradiction
  rename_i p ht
  cases ok
  simp only [evalModule, hf, hb, hp, ↓reduceDIte]
  split
  · let f := m.funcs[m.entryFunc.toNat]
    let r := bindParams (Array.replicate f.numRegs.toNat 0) params args
    exact trace_sound ⟨hf,rfl⟩ hb a (rd r) p _ _ _ r #[] (by simp [r,bind_size,f])
      (fun _ => rfl) ht extra
  · rfl

end DomainAe
open DomainAe

/-- Compare the proof-rewritten source with an independent decoding of the
candidate. A library never supplies an executable Boolean trust flag. -/
def checkAeWithUserRules (rs : List UserAeRule) (src dst : SinterModule) :
    Except AeViolation Unit :=
  match summarize src, summarize dst with
  | .error e, _ | _, .error e => .error e
  | .ok s, .ok t =>
    if s.regs = t.regs ∧ s.formals = t.formals then
      let expected := UserAeRule.rewrite rs s.result
      if expected = t.result then .ok ()
      else .error (.wrongResult s.name expected t.result)
    else .error (.signatureMismatch s.name)

def aeSteps (m : SinterModule) : Nat :=
  match summarize m with
  | .ok s => s.slots
  | .error _ => 0

theorem checkAeWithUserRules_eval_sound (rs : List UserAeRule) (src dst : SinterModule)
    (ok : checkAeWithUserRules rs src dst = .ok ()) (args : List UInt64) (a : Array ArenaView) :
    ∀ fuel, aeSteps src ≤ fuel → aeSteps dst ≤ fuel →
      evalModule fuel dst args a = evalModule fuel src args a := by
  unfold checkAeWithUserRules at ok
  cases hs : summarize src <;> cases ht : summarize dst <;> simp only [hs,ht] at ok <;> try contradiction
  rename_i s t
  split at ok <;> try contradiction
  rename_i sig
  split at ok <;> try contradiction
  rename_i eq
  intro fuel fs ft
  simp only [aeSteps,hs,ht] at fs ft
  have left := summary_sound ht args a (fuel-t.slots)
  have right := summary_sound hs args a (fuel-s.slots)
  rw [Nat.sub_add_cancel ft] at left
  rw [Nat.sub_add_cancel fs] at right
  rw [left, right, ← sig.1, ← sig.2, ← eq]
  simp only [UserAeRule.rewrite_eval]

namespace DomainAe

/-- Rebuild a compact expression DAG. Previously emitted nodes are shared.
Reuse only non-parameter integer registers of the original function. -/
structure Emitter where
  free : List VReg
  code : Array SinterSlot := #[]
  known : List (AePat × VReg) := []

def emitNode (s : Emitter) (p : AePat) (mk : VReg → SinterSlot) :
    Option (VReg × Emitter) :=
  match s.free with
  | [] => none
  | d :: ds => some (d, ⟨ds,s.code.push (mk d),(p,d) :: s.known⟩)

def emit (p : AePat) (s : Emitter) : Option (VReg × Emitter) :=
  match s.known.lookup p with
  | some r => some (r,s)
  | none =>
    match p with
    | .var i => some (i,s)
    | .lit w => emitNode s p (fun d => .const64 .i64 d w)
    | .bin op x y => do
      let (a,t) ← emit x s
      let (b,u) ← emit y t
      emitNode u p (fun d => .alu op d a b)

def patUsesReg (r : VReg) : AePat → Bool
  | .var i => i == r
  | .lit _ => false
  | .bin _ x y => patUsesReg r x || patUsesReg r y

def candidate (m : SinterModule) (s : Summary) (p : AePat) : Option SinterModule := do
  let f ← m.funcs[m.entryFunc.toNat]?
  let b ← f.blocks[0]?
  let free := (List.range f.numRegs.toNat).filterMap fun i =>
    if !s.formals.contains i.toUInt16 && !patUsesReg i.toUInt16 p && f.regTypes[i]? == some .i64 then
      some i.toUInt16
    else none
  let (r,out) ← emit p { free }
  let code := out.code.push (.ret .i64 r b.tokParam)
  guard (code.size < s.slots)
  let block := { b with startOp := 0, endOp := code.size.toUInt32, paramsOff := 0 }
  let g := SinterFunc.ofSlots f.name f.arity .i64 f.regTypes #[block] code s.formals.toArray
  return { m with funcs := m.funcs.setIfInBounds m.entryFunc.toNat g }

end DomainAe

private def propose (rs : List UserAeRule) (m : SinterModule) :
    Except AeViolation SinterModule := do
  if !checkModuleWf m then throw (.malformed m.entryFunc)
  let s ← summarize m
  let some n := candidate m s (UserAeRule.rewrite rs s.result) | throw (.noGain s.name)
  return n

def optimizeAeWithUserRules (rs : List UserAeRule) (m : SinterModule) :
    Except AeViolation SinterModule :=
  match propose rs m with
  | .error e => .error e
  | .ok n =>
    if checkModuleWf n then
      match checkAeWithUserRules rs m n with
      | .ok () => .ok n
      | .error e => .error e
    else .error (.malformed n.entryFunc)

/-- Successful optimization includes well-formedness and replay. -/
theorem optimizeAeWithUserRules_checked {rs : List UserAeRule} {m n : SinterModule}
    (ok : optimizeAeWithUserRules rs m = .ok n) :
    checkModuleWf n = true ∧ checkAeWithUserRules rs m n = .ok () := by
  unfold optimizeAeWithUserRules at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨by assumption, by assumption⟩

namespace Bitboard

def partition : AePat :=
  .bin .or64 (.bin .and64 (.var 0) (.var 1))
    (.bin .and64 (.var 0) (.bin .xor64 (.var 1) (.lit 0xffffffffffffffff)))

def joinMasks : UserAeRule where
  name := "joinMasks"
  lhs := partition
  rhs := .var 0
  sound := by
    intro env
    change (env 0 &&& env 1) ||| (env 0 &&& (env 1 ^^^ 0xffffffffffffffff)) = env 0
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_xor,
      show (0xffffffffffffffff : UInt64).toBitVec = ~~~(0#64) from rfl,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
      BitVec.getLsbD_not, BitVec.getLsbD_zero, hi]
    cases (env 0).toBitVec.getLsbD i <;> cases (env 1).toBitVec.getLsbD i <;> rfl

def moduleOf (slots : Array SinterSlot) : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "join" 2 .i64
    #[.i64,.i64,.tok,.i64,.i64,.i64,.i64,.i64]
    #[⟨0,slots.size.toUInt32,0,2,2⟩] slots #[0,1]] }

def src := moduleOf #[.const64 .i64 3 0xffffffffffffffff,
  .alu .xor64 4 1 3, .alu .and64 5 0 1, .alu .and64 6 0 4,
  .alu .or64 7 5 6, .ret .i64 7 2]

def dst := moduleOf #[.ret .i64 0 2]

theorem compact :
    optimizeAeWithUserRules [joinMasks] src = .ok dst ∧
    src.funcs[0]!.numOps = 6 ∧ dst.funcs[0]!.numOps = 1 := by
  exact ⟨rfl,rfl,rfl⟩

/-- #tooth Returning the mask would be an unsound rule. Both the
registration obligation and forged candidate fail. -/
theorem tooth_wrong_mask :
    (¬ ∀ env, evalPat partition env = evalPat (.var 1) env) ∧
    checkAeWithUserRules [joinMasks] src (moduleOf #[.ret .i64 1 2]) =
      .error (.wrongResult "join" (.var 0) (.var 1)) := by
  refine ⟨fun h => ?_, rfl⟩
  have bad := h (fun r => if r = 0 then 1 else 0)
  exact (by decide : (1 : UInt64) ≠ 0) bad

/-- The cheaper rule needs an equal-cost commutation first. -/
def flipOr : UserAeRule where
  name := "flipOr"
  lhs := .bin .or64 (.var 0) (.var 1)
  rhs := .bin .or64 (.var 1) (.var 0)
  sound env := UInt64.or_comm (env 0) (env 1)

theorem two_step :
    UserAeRule.rewrite [joinMasks,flipOr]
      (.bin .or64 (.bin .and64 (.var 0) (.bin .xor64 (.var 1) (.lit 0xffffffffffffffff)))
        (.bin .and64 (.var 0) (.var 1))) = .var 0 := by decide +kernel

/-- #tooth Even a dead division can trap. Returning the live input
directly would lose that trap for a zero divisor. -/
theorem tooth_dead_division :
    let m := moduleOf #[.alu .udiv64 3 0 1, .ret .i64 0 2]
    checkAeWithUserRules [joinMasks] m dst = .error (.unsupported "join" 0) ∧
    evalModule 2 m [7,0] #[] = some (.trapped 1 #[] []) ∧
    evalModule 2 dst [7,0] #[] = some (.returned 7 #[] []) :=
  ⟨rfl,rfl,rfl⟩

/-- #tooth `candidate` must not allocate an uninitialized register referenced
    in the rewritten pattern as a scratch destination. -/
theorem tooth_candidate_preserves_uninit_reg :
    let m := moduleOf #[.const64 .i64 4 1, .alu .add64 5 3 4, .alu .add64 6 5 0, .ret .i64 6 2]
    let p := AePat.bin .add64 (.lit 1) (.var 3)
    (match DomainAe.summarize m with
    | .ok s =>
      match DomainAe.candidate m s p with
      | some n => match DomainAe.summarize n with
        | .ok t => t.result == p
        | .error _ => false
      | none => false
    | .error _ => false) = true := by decide +kernel

end Bitboard
end Sinter.Hints
