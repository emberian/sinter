-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Splice.VectorOps
import Trjitt.Tactics.ZellicX86Sim

/-! PCLMULQDQ-capable x86. The upstream 0F 3A 44 cell returns .nm.
Extend just that stop, with mandatory 66, REX, register ModRM and imm8=0.
Every other step remains ZellicX86.instruction. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Sinter.Splice.X86
open ZellicX86 hiding Op
open ZellicX86.Decode Trjitt.Tactics.ZellicX86Sim

abbrev V := Fin 16
abbrev Fetch := Nat → Option Byte

def rex (d s : V) : Byte := .ofNat 8 (64 + 4*(d.val / 8) + s.val / 8)
def modrm (d s : V) : Byte := .ofNat 8 (192 + 8*(d.val % 8) + s.val % 8)
def encode (op : Op) (d s : V) : List Byte :=
  let r := rex d s
  let m := modrm d s
  match op with
  | .copy => [0x66, r, 0x0f, 0x6f, m]
  | .swap => [0x66, r, 0x0f, 0x70, m, 0x4e]
  | .xor => [0x66, r, 0x0f, 0xef, m]
  | .pmul => [0x66, r, 0x0f, 0x3a, 0x44, m, 0]

def regular (mn : SseMn) (d s len : Nat) (extra : List Opd := []) : Inst :=
  ⟨.sse mn,16,[.xmm d,.xmm s] ++ extra,len,none,false,none,false,0⟩

def decoded (op : Op) (d s : Nat) : Decoded :=
  match op with
  | .copy => .ok (regular .movdqa d s 5)
  | .swap => .ok (regular .pshufd d s 6 [.imm 8 0x4e])
  | .xor => .ok (regular .pxor d s 5)
  | .pmul => .nm 0x0f3a 0x44

def feed (f : Fetch) (xs : List Byte) : Fetch := fun i =>
  if h : i < xs.length then some xs[i] else f i

theorem feed_eq {f : Fetch} {xs : List Byte} (h : FetchMatches f xs) : feed f xs = f := by
  funext i
  unfold feed
  split
  · exact (h _ _).symm
  · rfl

def dst (r m : Byte) := m.toNat / 8 % 8 + Pfx.r { rex := r.toNat }
def src (r m : Byte) := m.toNat % 8 + Pfx.b { rex := r.toNat }

theorem fields (d s : V) :
    dst (rex d s) (modrm d s) = d.val ∧ src (rex d s) (modrm d s) = s.val ∧
    (modrm d s).toNat / 64 = 3 ∧
    ((rex d s) = 0x40 ∨ (rex d s) = 0x41 ∨ (rex d s) = 0x44 ∨ (rex d s) = 0x45) := by
  revert d s
  decide +kernel

def finishResult (r : Except Stop (Inst × Nat)) : Decoded :=
  match r with
  | .ok (i,_) => .ok i
  | .error .ud => .ud
  | .error .gp => .gp
  | .error (.pf i) => .pf i
  | .error (.nm m o) => .nm m o

def validRex (r : Byte) : Prop := r = 0x40 ∨ r = 0x41 ∨ r = 0x44 ∨ r = 0x45


theorem dec_copy (f : Fetch) (feat : Features) (r m : Byte)
    (hr : validRex r) (hm : m.toNat / 64 = 3) :
    Decode.decode feat (feed f [0x66,r,0x0f,0x6f,m]) = decoded .copy (dst r m) (src r m) := by
  refine Eq.trans (b := finishResult (finishForm feat.hle { osz := true, rex := r.toNat } false 0xf 0x6f
    (some m.toNat) (some (.sse .movdqa)) [.V, .W .dq] {}
    (feed f [0x66,r,0x0f,0x6f,m]) 5)) ?_ ?_
  · rcases hr with rfl|rfl|rfl|rfl <;> rfl
  simp only [finishForm, decodeRM, hm, ↓reduceIte, Bool.and_false, Bool.false_and, D_bind_eval, D_pure]
  rcases hr with rfl|rfl|rfl|rfl <;> rfl

theorem dec_swap (f : Fetch) (feat : Features) (r m : Byte)
    (hr : validRex r) (hm : m.toNat / 64 = 3) :
    Decode.decode feat (feed f [0x66,r,0x0f,0x70,m,0x4e]) = decoded .swap (dst r m) (src r m) := by
  refine Eq.trans (b := finishResult (finishForm feat.hle { osz := true, rex := r.toNat } false 0xf 0x70
    (some m.toNat) (some (.sse .pshufd)) [.V, .W .dq, .I .b] {}
    (feed f [0x66,r,0x0f,0x70,m,0x4e]) 5)) ?_ ?_
  · rcases hr with rfl|rfl|rfl|rfl <;> rfl
  simp only [finishForm, decodeRM, hm, ↓reduceIte, Bool.and_false, Bool.false_and, D_bind_eval, D_pure]
  rcases hr with rfl|rfl|rfl|rfl <;> rfl

theorem dec_xor (f : Fetch) (feat : Features) (r m : Byte)
    (hr : validRex r) (hm : m.toNat / 64 = 3) :
    Decode.decode feat (feed f [0x66,r,0x0f,0xef,m]) = decoded .xor (dst r m) (src r m) := by
  refine Eq.trans (b := finishResult (finishForm feat.hle { osz := true, rex := r.toNat } false 0xf 0xef
    (some m.toNat) (some (.sse .pxor)) [.V, .W .dq] {}
    (feed f [0x66,r,0x0f,0xef,m]) 5)) ?_ ?_
  · rcases hr with rfl|rfl|rfl|rfl <;> rfl
  simp only [finishForm, decodeRM, hm, ↓reduceIte, Bool.and_false, Bool.false_and, D_bind_eval, D_pure]
  rcases hr with rfl|rfl|rfl|rfl <;> rfl

theorem decode (op : Op) (d s : V) (feat : Features) (f : Fetch)
    (h : FetchMatches f (encode op d s)) :
    Decode.decode feat f = decoded op d.val s.val := by
  rw [← feed_eq h]
  obtain ⟨hd,hs,hm,hr⟩ := fields d s
  cases op with
  | copy => exact (dec_copy f feat _ _ hr hm).trans (by rw [hd,hs])
  | swap => exact (dec_swap f feat _ _ hr hm).trans (by rw [hd,hs])
  | xor => exact (dec_xor f feat _ _ hr hm).trans (by rw [hd,hs])
  | pmul =>
    simp only [encode, decoded]
    generalize rex d s = r at *
    rcases hr with rfl|rfl|rfl|rfl <;> rfl

/-- This extension is restricted to the low-by-low register form. -/
def pclmul (f : Fetch) : Option (Nat × Nat) := do
  guard (f 0 == some 0x66)
  let r ← f 1
  guard (r == 0x40 || r == 0x41 || r == 0x44 || r == 0x45)
  guard (f 2 == some 0x0f && f 3 == some 0x3a && f 4 == some 0x44)
  let m ← f 5
  guard (m.toNat / 64 == 3 && f 6 == some 0)
  return (dst r m, src r m)

theorem pclmul_decode (d s : V) (f : Fetch) (h : FetchMatches f (encode .pmul d s)) :
    pclmul f = some (d.val, s.val) := by
  rw [← feed_eq h]
  obtain ⟨hd,hs,hm,hr⟩ := fields d s
  simp only [encode]
  generalize rex d s = r at *
  generalize modrm d s = m at *
  rw [← hd, ← hs]
  rcases hr with rfl|rfl|rfl|rfl <;>
    simp [pclmul, feed, hm, guard] <;> rfl

def instructionPlus (prof : Profile) (s : State) : Req StepResult :=
  let f := fetchByte prof.feat s
  match s.cpu.rflags.tf, Decode.decode prof.feat f with
  | false, .nm 0x0f3a 0x44 =>
    match pclmul f with
    | none => instruction prof s
    | some (d,m) => do
      let s₁ := s.modCpu fun c => { c with rip := c.rip.add 7, rflags := { c.rflags with rf := false } }
      let p := packed prof (.xmm d) (.xmm m) (fun a b => clmul64 (lane 64 a 0) (lane 64 b 0))
      match ← p.run prof.feat prof.linux.splitLock s₁ with
      | .ok .next s₂ => pure (.running s₂ none)
      | _ => instruction prof s
  | _, _ => instruction prof s

def read (s : State) (i : Fin 32) : F := (s.cpu.vec.zmm i).setWidth 128

def put (s : State) (n : Nat) (d : Fin 32) (v : F) : State :=
  let out := (s.cpu.vec.zmm d).extractLsb' 128 384 ++ v.setWidth 128
  s.modCpu fun c => { c with rip := c.rip.add n, vec := { c.vec with zmm := withZmm c.vec.zmm d out } }

theorem shuffle (x : F) : ofDwords (fun i => lane 32 x (0x4e / 4^i % 4)) = swap64 x := by
  change (x.extractLsb' 32 32 ++ x.extractLsb' 0 32 ++ x.extractLsb' 96 32 ++
    x.extractLsb' 64 32) = swap64 x
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i h
  unfold swap64 lo hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases e : i < 32
  · simp [e, show i < 64 by omega]
  by_cases t : i < 64
  · simp [e,t,show i - 32 < 32 by omega, show 96 + (i - 32) = 64 + i by omega]
  · simp [e,t,show ¬ i - 32 < 32 by omega, show i - 32 - 32 = i - 64 by omega]

theorem step (op : Op) (d m : V) (p : Profile) (s : State)
    (ht : s.cpu.rflags.tf = false) (hr : s.cpu.rflags.rf = false)
    (h : FetchMatches (fetchByte p.feat s) (encode op d m)) :
    instructionPlus p s = .pure (.running (put s (encode op d m).length (xmmOf d)
      (op.eval (read s (xmmOf d)) (read s (xmmOf m)))) none) := by
  have hd := decode op d m p.feat _ h
  have hf : { s.cpu.rflags with rf := false } = s.cpu.rflags := by rw [← hr]
  cases op with
  | pmul =>
    simp only [instructionPlus, ht, hd, decoded, pclmul_decode d m _ h]
    simp only [State.modCpu, hf]
    rfl
  | copy | xor =>
    simp only [instructionPlus, ht, hd, decoded, instruction]
    simp only [State.modCpu, hf]
    rfl
  | swap =>
    simp only [instructionPlus, ht, hd, decoded, instruction, Op.eval, ← shuffle]
    simp only [State.modCpu, hf]
    rfl

#trjitt_verify_axioms feed_eq
#trjitt_verify_axioms fields
#trjitt_verify_axioms dec_copy
#trjitt_verify_axioms dec_swap
#trjitt_verify_axioms dec_xor
#trjitt_verify_axioms decode
#trjitt_verify_axioms pclmul_decode
#trjitt_verify_axioms shuffle
#trjitt_verify_axioms step
end Sinter.Splice.X86
