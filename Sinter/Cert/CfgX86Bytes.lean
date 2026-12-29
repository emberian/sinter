/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgX86

/-! # Private-page byte updates for scalar spills

A store changes neither page mappings nor access checks. Track the last
write to each address while folding the actual ZellicX86 byte sequence. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Sinter.Cert.Cfg.X
open ZellicX86

def Private (m : ZellicX86.Memory) : Prop :=
  (∀ p e, m.map p = some e → ∃ f, m.backings e.backing = .priv f) ∧
  (∀ p q e d, m.map p = some e → m.map q = some d → e.backing = d.backing → p = q)

variable {m m' : ZellicX86.Memory}

private theorem address_ext {a b : Addr} (hp : pageOf a = pageOf b)
    (ho : pageOffset a = pageOffset b) : a = b := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  by_cases small : i < 12
  · simpa [pageOffset,BitVec.getLsbD_extractLsb',small] using
      congrArg (BitVec.getLsbD · i) ho
  · have width : i - 12 < 52 := by omega
    simpa [pageOf,BitVec.getLsbD_extractLsb',width,show 12+(i-12)=i by omega] using
      congrArg (BitVec.getLsbD · (i-12)) hp

theorem Private.check (h : Private m) (feat : Features) (key : BitVec 32)
    (acc : Access) (a : Addr) :
    m.check feat key acc a = (m.map (pageOf a)).elim (some .notPresent)
      (Memory.check.rest feat key acc) := by
  unfold Memory.check
  cases hm : m.map (pageOf a) with
  | none => rfl
  | some e =>
    obtain ⟨f,eq⟩ := h.1 _ _ hm
    simp only [eq]
    rfl

structure Stable (m m' : ZellicX86.Memory) : Prop where
  priv : Private m'
  map : m'.map = m.map

theorem Stable.check (h : Stable m m') (hn : Private m) (feat : Features) (key : BitVec 32)
    (acc : Access) (a : Addr) : m'.check feat key acc a = m.check feat key acc a := by
  rw [h.priv.check,hn.check,h.map]

private theorem writeOne (h : Private m) (a : Addr) (v : Byte) :
    Stable m (m.writeByte a v) ∧ ∀ b, (m.writeByte a v).readByte b =
      if b = a ∧ (m.map (pageOf a)).isSome = true then v else m.readByte b := by
  unfold Memory.writeByte
  cases ha : m.map (pageOf a) with
  | none => exact ⟨⟨h,rfl⟩,by simp⟩
  | some e =>
    obtain ⟨f,hf⟩ := h.1 _ _ ha
    simp only [hf]
    refine ⟨⟨⟨?_,h.2⟩,rfl⟩,?_⟩
    · intro p d hd
      by_cases eq : d.backing = e.backing
      · exact ⟨f.set (pageOffset a) v,by simp [Memory.setBacking,eq]⟩
      · obtain ⟨g,hg⟩ := h.1 p d hd
        exact ⟨g,by simp [Memory.setBacking,eq,hg]⟩
    · intro b
      by_cases eq : b = a
      · subst b
        simp [Memory.readByte,Memory.setBacking,ha,hf,Backing.frame,ZellicX86.Frame.set]
      · simp only [eq,false_and,↓reduceIte,Memory.readByte,Memory.setBacking]
        cases hb : m.map (pageOf b) with
        | none => rfl
        | some d =>
          by_cases alias : d.backing = e.backing
          · have diff : pageOffset b ≠ pageOffset a :=
              fun same => eq (address_ext (h.2 _ _ _ _ hb ha alias) same)
            simp [alias,Backing.frame,hf,ZellicX86.Frame.set,diff]
          · simp [alias]

private def putAll (m : ZellicX86.Memory) (l : List (Addr × Byte)) :=
  l.foldl (fun s p => s.writeByte p.1 p.2) m

private theorem unchanged (h : Private m) (l : List (Addr × Byte)) :
    Stable m (putAll m l) ∧ ∀ b, b ∉ l.map Prod.fst → (putAll m l).readByte b = m.readByte b := by
  induction l generalizing m with
  | nil => exact ⟨⟨h,rfl⟩,fun _ _ => rfl⟩
  | cons p l ih =>
    obtain ⟨st,rd⟩ := writeOne h p.1 p.2
    obtain ⟨next,skip⟩ := ih st.priv
    refine ⟨⟨next.priv,next.map.trans st.map⟩,?_⟩
    intro b hb
    simp only [List.map_cons,List.mem_cons,not_or] at hb
    exact (skip _ hb.2).trans ((rd b).trans (ite_eq_right fun eq => hb.1 eq.1))

private theorem readHit (h : Private m) {a : Addr} {v : Byte} {l : List (Addr × Byte)}
    (distinct : (l.map Prod.fst).Nodup) (mem : (a,v) ∈ l) (mapped : (m.map (pageOf a)).isSome) :
    (putAll m l).readByte a = v := by
  induction l generalizing m with
  | nil => contradiction
  | cons p l ih =>
    obtain ⟨sep,rest⟩ := List.nodup_cons.mp distinct
    obtain ⟨st,rd⟩ := writeOne h p.1 p.2
    rcases List.mem_cons.mp mem with rfl | hm
    · exact ((unchanged st.priv l).2 _ sep).trans ((rd a).trans (ite_eq_left ⟨rfl,mapped⟩))
    · exact ih st.priv rest hm (by rw [st.map]; exact mapped)

theorem stable (h : Private m) (a : Addr) (bs : List Byte) :
    Stable m (writeBytes m a bs) := (unchanged h (List.zip (byteAddrs a bs.length) bs)).1

theorem writeCheck (h : Private m) (a : Addr) (bs : List Byte) (key : BitVec 32)
    (acc : Access) (b : Addr) :
    (writeBytes m a bs).check prof.feat key acc b = m.check prof.feat key acc b :=
  (stable h a bs).check h _ _ _ _

theorem untouched (h : Private m) (a b : Addr) (bs : List Byte)
    (outside : ∀ i, i < bs.length → b ≠ a.add i) :
    (writeBytes m a bs).readByte b = m.readByte b := by
  apply (unchanged h (List.zip (byteAddrs a bs.length) bs)).2
  intro hb
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp (List.of_mem_zip hp).1
  exact outside i (List.mem_range.mp hi) eq.symm

theorem written (h : Private m) (a : Addr) (bs : List Byte) (i : Nat) (hi : i < bs.length)
    (bound : a.toNat + bs.length ≤ 2^64) (mapped : (m.map (pageOf (a.add i))).isSome) :
    (writeBytes m a bs).readByte (a.add i) = bs[i] := by
  let l := List.zip (byteAddrs a bs.length) bs
  apply readHit (l := l) h _ _ mapped
  · have eq : l.map Prod.fst = byteAddrs a bs.length :=
      List.map_fst_zip (by simp [byteAddrs])
    rw [eq,byteAddrs,List.Nodup,List.pairwise_iff_getElem]
    intro j k hj hk lt he
    simp only [List.getElem_map,List.getElem_range] at he
    have num := congrArg BitVec.toNat he
    simp only [List.length_map,List.length_range] at hj hk
    simp only [Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat] at num
    omega
  · have lt : i < l.length := by simp [l,byteAddrs,hi]
    have eq : l[i] = (a.add i,bs[i]) := by simp [l,byteAddrs]
    exact eq ▸ List.getElem_mem lt

#trjitt_verify_axioms written
#trjitt_verify_axioms untouched
end Sinter.Cert.Cfg.X
