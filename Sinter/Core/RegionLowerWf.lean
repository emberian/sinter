/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionLower

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Sinter.Core
namespace RegionLower
open Sinter.Ir Sinter.Backend
variable {f t : SinterFunc} {g : Facts} {xs ys : Slots} {ds : List VReg}

def Ready (f : SinterFunc) (ds : List VReg) (g : Facts) : Prop :=
  ∀ b ∈ g.cse.available, b.e.numbered = true ∧
    ∀ x, b.reg = some x → isDefinedNonTok f ds x = true

theorem Ready.next (h : Ready f ds g) (e : Expr) (d : VReg)
    (typed : isDefinedNonTok f (d :: ds) d = true) :
    Ready f (d::ds) (advanceFacts g d e) := by
  intro b hb
  have kept (old : b ∈ (retain g.cse (writes d)).available) :
      b.e.numbered = true ∧ ∀ x, b.reg = some x → isDefinedNonTok f (d :: ds) x = true := by
    obtain ⟨num,defd⟩ := h _ (List.mem_filter.mp old).1
    refine ⟨num,fun x eq => ?_⟩
    have ok := defd x eq
    simp [isDefinedNonTok] at ok ⊢
    exact ⟨.inr ok.1,ok.2⟩
  simp only [advanceFacts,gen] at hb
  split at hb <;> try exact kept hb
  rename_i test
  rcases List.mem_cons.mp (mem_recent hb) with rfl|old
  · exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1,
      fun x hx => Option.some.inj hx ▸ typed⟩
  · exact kept old

inductive Change (f : SinterFunc) (ds : List VReg) : Expr → Expr → Prop
  | same (e) : Change f ds e e
  | reuse (e x) (num : e.numbered = true) (ok : isDefinedNonTok f ds x = true) :
      Change f ds e (.imm .add64 x 0)
  | fold (op x k w) : Change f ds (.imm op x k) (.lit .i64 w)
  | imm (op x y k) : Change f ds (.bin op x y) (.imm op x k)

theorem selected (h : Ready f ds g) (d : VReg) (e : Expr) :
    Change f ds e (encoded (select g d e)) := by
  have lit : Change f ds e (specialize g e) := by
    cases e <;> try exact .same _
    simp only [specialize]
    split <;> constructor
  rw [select]
  split
  · rename_i w h
    cases e <;> first | contradiction | exact .fold ..
  simp only [reuse,scalar,RegionCSE.rule]
  cases found : g.cse.available.find? (fun b => decide (b.e = e)) with
  | none => exact lit
  | some b =>
    obtain ⟨num,ok⟩ := h b (List.mem_of_find?_eq_some found)
    have same := List.find?_some found
    have eq : b.e = e := of_decide_eq_true same
    simp only [Option.map_some,RegionCSE.reuse]
    cases hr : b.reg with
    | none => exact lit
    | some x => exact .reuse e x (eq ▸ num) (ok x hr)

theorem selected_dst (g : Facts) (d : VReg) (e : Expr) : (select g d e).dst = d := by
  unfold select
  split <;> try rfl
  unfold reuse
  split <;> rfl

theorem emit_slot (g : Facts) (d : VReg) (e : Expr) :
    emit (select g d e) = (encoded (select g d e)).slot d := by
  rw [emit_eq,selected_dst]

private abbrev body (xs : Slots) := xs.take (xs.length - 1)

theorem Line.parts (h : Line g xs ys) :
    ∃ ty r tok, xs = body xs ++ [.ret ty r tok] ∧ ys = body ys ++ [.ret ty r tok] := by
  induction h with
  | ret g ty r tok => exact ⟨ty,r,tok,rfl,rfl⟩
  | @obs g xs ys i t _ ih | @set g xs ys i t _ ih =>
    obtain ⟨ty,r,tok,a,b⟩ := ih
    have e (zs : Slots) (s : SinterSlot) (eq : zs = body zs ++ [.ret ty r tok]) :
        s::zs = body (s::zs) ++ [.ret ty r tok] := by
      have l : (body zs).length + 1 = zs.length := by simpa using (congrArg List.length eq).symm
      simp only [body,List.length_cons,Nat.add_sub_cancel]
      rw [← l,List.take_succ_cons,List.cons_append]
      simpa only [body,List.length_take,Nat.min_eq_left (Nat.sub_le _ _)] using congrArg (s :: ·) eq
    exact ⟨_,_,_,e _ _ a,e _ _ b⟩

theorem Line.ne (h : Line g xs ys) : xs ≠ [] ∧ ys ≠ [] := by cases h <;> simp

private theorem body_cons (s : SinterSlot) (h : xs ≠ []) : body (s::xs) = s :: body xs := by
  cases xs <;> first | contradiction | simp [body]

private theorem frame (h : Line g xs ys) (p : Slots) (b : SinterBlock) :
    blockLocalNonTokDefsSlice (pack f p) b ys = blockLocalNonTokDefsSlice f b xs ∧
    (∀ seen, addBlockTokAndGuardDefsSlice ys seen = addBlockTokAndGuardDefsSlice xs seen) ∧
    sliceHasObservePt ys = sliceHasObservePt xs := by
  have args : (pack f p).getArgs = f.getArgs := rfl
  unfold blockLocalNonTokDefsSlice addBlockTokAndGuardDefsSlice sliceHasObservePt
  rw [args]
  generalize f.getArgs b.paramsOff b.paramsCnt = params
  induction h generalizing params with
  | ret => exact ⟨rfl,fun _ => rfl,rfl⟩
  | @obs g xs ys i t rest ih =>
    simp only [show ∀ s, (s :: xs).take ((s :: xs).length-1) = s :: body xs from
        fun s => body_cons s rest.ne.1,
      show ∀ s, (s :: ys).take ((s :: ys).length-1) = s :: body ys from
        fun s => body_cons s rest.ne.2,List.foldlM_cons,List.any_cons,Bool.true_or]
    cases params with
    | none => exact ⟨rfl,(ih none).2.1,trivial⟩
    | some ps => exact ⟨(ih (some ps)).1,(ih none).2.1,trivial⟩
  | @set g xs ys d e rest ih =>
    rw [emit_slot]
    generalize encoded (select g d e) = e'
    have same : ∀ a : List VReg, (e'.slot d :: ys).take ((e'.slot d :: ys).length - 1) =
        e'.slot d :: body ys := fun _ => body_cons _ rest.ne.2
    rw [same [],show (e.slot d :: xs).take ((e.slot d :: xs).length - 1) =
        e.slot d :: body xs from body_cons _ rest.ne.1]
    cases params with
    | none =>
      refine ⟨rfl,fun a => ?_,?_⟩
      · cases e <;> cases e' <;> exact (ih none).2.1 a
      · cases e <;> cases e' <;> exact (ih none).2.2
    | some ps =>
      refine ⟨?_,fun a => ?_,?_⟩
      · cases e <;> cases e' <;> simp only [Expr.slot,List.foldlM_cons]
        all_goals split <;> first | rfl | exact (ih (some (d :: ps))).1
      · cases e <;> cases e' <;> exact (ih none).2.1 a
      · cases e <;> cases e' <;> exact (ih none).2.2


theorem Line.last (h : Line g xs ys) :
    ∃ ty r tok, xs.getLast? = some (.ret ty r tok) ∧ ys.getLast? = some (.ret ty r tok) := by
  obtain ⟨ty,r,tok,a,b⟩ := h.parts
  exact ⟨ty,r,tok,by rw [a]; simp,by rw [b]; simp⟩

def InRange (f : SinterFunc) (s : SinterSlot) :=
  let ok := fun x : VReg => decide (x.toNat < f.numRegs.toNat)
  (slotUses f s).all ok && (slotDefs s).all ok

private def Bounded (f : SinterFunc) (g : Facts) :=
  ∀ b ∈ g.cse.available, ∀ x, b.reg = some x → x.toNat < f.numRegs.toNat

private theorem bounds (h : Line g xs ys) (init : Bounded f g) (p : Slots)
    (ok : xs.all (InRange f)) : ys.all (InRange (pack f p)) = true := by
  induction h with
  | ret => exact ok
  | obs i t _ ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1,ih init ok.2⟩
  | @set g xs ys d e rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok ⊢
    have hd : d.toNat < f.numRegs.toNat := by
      have test := ok.1
      cases e <;> simp [InRange,Expr.slot,slotDefs,slotUses] at test <;> grind
    constructor
    · rw [emit_slot]
      have same : InRange (pack f p) (e.slot d) := by
        cases e <;> exact ok.1
      have lit : InRange (pack f p) ((specialize g e).slot d) = true := by
        cases e <;> try exact same
        simp only [specialize]
        split <;> try exact same
        simp [InRange,Expr.slot,slotDefs,slotUses] at same ⊢
        grind
      rw [select]
      split
      · change InRange f (.const64 .i64 d _) = true
        simp [InRange,slotUses,slotDefs,hd]
      simp only [reuse,scalar,RegionCSE.rule]
      cases found : g.cse.available.find? (fun b => decide (b.e = e)) with
      | none => exact lit
      | some b =>
        simp only [Option.map_some,RegionCSE.reuse]
        cases hr : b.reg with
        | none => exact lit
        | some x =>
          have hx := init b (List.mem_of_find?_eq_some found) x hr
          change InRange f (.aluImm .add64 d x 0) = true
          simp [InRange,slotUses,slotDefs,hd,hx]
    · refine ih ?_ ok.2
      intro b hb x eq
      have old (mem : b ∈ (retain g.cse (writes d)).available) :=
        init _ (List.mem_filter.mp mem).1 x eq
      simp only [advanceFacts,gen] at hb
      split at hb <;> try exact old hb
      rcases List.mem_cons.mp (mem_recent hb) with rfl|mem
      · cases eq; exact hd
      · exact old mem

private def callSlot : SinterSlot → Bool
  | .call .. => true
  | _ => false

private theorem no_calls (h : Line g xs ys) : ys.any callSlot = false := by
  induction h with
  | ret => rfl
  | obs _ _ _ ih => exact ih
  | set d e _ ih =>
    rw [emit_slot]
    generalize encoded (select _ d e) = z
    cases z <;> exact ih

open Liveness in
private theorem valid (h : Line (initial f) xs ys) (dec : f.decodeAllSlots = some xs)
    (b : SinterBlock) (header : f.blocks.toList = [b])
    (ok : Liveness.valid f #[xs]) : Liveness.valid (pack f ys) #[ys] = true := by
  have rg : xs.all (InRange f) = true := by
    simp only [Liveness.valid,dec] at ok
    cases hsol : inputs (flows f #[xs]) <;> rw [hsol] at ok <;> try contradiction
    exact (Bool.and_eq_true_iff.mp ok).1
  let t := pack f ys
  have bs : t.blocks.toList = [b] := header
  have flow : flows t #[ys] = [flowOf t b ys] := by simp [flows,bs]
  obtain ⟨ty,r,tok,_,last⟩ := h.last
  obtain ⟨ins,sol⟩ := Sinter.Opt.Dce.inputs_single (flowOf t b ys) (by simp [flowOf,last])
  change Liveness.valid t #[ys] = true
  simp only [Liveness.valid,flow,sol,show t.decodeAllSlots = some ys from decode_pack dec h.length]
  exact Bool.and_eq_true_iff.mpr ⟨bounds h (by simp [Bounded,initial]) ys rg,by
    simp only [Bool.not_eq_true']
    exact Bool.and_eq_false_iff.mpr (.inl (no_calls h))⟩


private theorem typed {d : VReg} {ty : ValTy}
    (guardFree : f.regTypes.toList.contains .shapeGuard = false)
    (hd : regTy? f d = some ty) (nt : ty ≠ .tok) :
    isDefinedNonTok f (d :: ds) d = true := by
  have ne : ty ≠ .shapeGuard := by
    rintro rfl
    unfold regTy? at hd
    split at hd <;> try contradiction
    rename_i lt
    have mem := Array.getElem_mem lt
    rw [Option.some.inj hd] at mem
    simp [mem] at guardFree
  simp [isDefinedNonTok,hd,nt,ne]

private theorem ops (mods : Array SinterFunc) (p : Slots) (h : Line g xs ys)
    (guardFree : f.regTypes.toList.contains .shapeGuard = false) (types : g.ty = regTy? f) (ready : Ready f ds g)
    {k : VReg} {gs : List GuardFact} {out : VReg × List VReg × List GuardFact}
    (ok : checkBlockOps mods f (body xs) k ds gs = some out) :
    checkBlockOps mods (pack f p) (body ys) k ds gs = some out := by
  induction h generalizing ds with
  | ret => exact ok
  | obs i tok rest ih =>
    rw [body_cons _ rest.ne.1,checkBlockOps] at ok
    rw [body_cons _ rest.ne.2,checkBlockOps]
    simp only [SinterSlot.isTerminator, Bool.false_eq_true,↓reduceIte] at ok ⊢
    split at ok <;> first | contradiction | rename_i eq; rw [ite_eq_left eq]; exact ih types ready ok
  | @set g xs ys d e rest ih =>
    rw [body_cons _ rest.ne.1] at ok
    rw [body_cons _ rest.ne.2,emit_slot]
    have one : ∃ ty, regTy? f d = some ty ∧ ty ≠ .tok ∧ ¬ d ∈ ds ∧
        checkBlockOps mods f (body xs) k (d::ds) gs = some out := by
      cases e <;> simp only [Expr.slot,checkBlockOps,SinterSlot.isTerminator,
        Bool.false_eq_true,↓reduceIte,checkDefineNonTok] at ok
      all_goals
        repeat' first | contradiction | split at ok
        simp_all only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',List.contains_iff_mem,
          beq_iff_eq,Option.some.injEq]
        grind
    obtain ⟨ty,hd,nt,fresh,next⟩ := one
    have tail := ih types (ready.next e d (typed guardFree hd nt)) next
    have eq : regTy? (pack f p) = regTy? f := rfl
    generalize he : encoded (select g d e) = z
    have ch := selected ready d e
    rw [he] at ch
    cases ch with
    | same =>
      cases e <;> simp only [Expr.slot,checkBlockOps,SinterSlot.isTerminator,
        Bool.false_eq_true,↓reduceIte,checkDefineNonTok,isDefinedNonTok,isDefinedTy,eq,hd] at ok ⊢
      all_goals
        repeat' first | contradiction | split at ok
        simp_all only [↓reduceIte,beq_iff_eq,bne_iff_ne,Bool.and_eq_true,Option.some.injEq]
        all_goals try grind
    | reuse _ x num defd =>
      simp [Expr.slot,checkBlockOps,SinterSlot.isTerminator,checkDefineNonTok,
        show isDefinedNonTok (pack f p) ds = isDefinedNonTok f ds from rfl,
        defd,eq,hd,nt,fresh,tail]
    | fold op x k w =>
      have hd' : regTy? f d = some .i64 := by
        unfold select at he
        split at he
        · rename_i v hv
          simp only [fold,Option.bind_eq_bind,Option.bind_eq_some_iff] at hv
          obtain ⟨_,test,_⟩ := hv
          simp [guard,types] at test
          exact test.2
        · unfold reuse at he
          split at he <;> contradiction
      simp [Expr.slot,checkBlockOps,SinterSlot.isTerminator,checkDefineNonTok,eq,hd',fresh,tail]
    | imm o x y w =>
      have dx : isDefinedNonTok f ds x = true := by
        simp only [Expr.slot,checkBlockOps,SinterSlot.isTerminator,
          Bool.false_eq_true,↓reduceIte] at ok
        split at ok <;> first | contradiction | exact (Bool.and_eq_true_iff.mp ‹_›).1
      simp [Expr.slot,checkBlockOps,SinterSlot.isTerminator,checkDefineNonTok,
        show isDefinedNonTok (pack f p) ds = isDefinedNonTok f ds from rfl,
        dx,eq,hd,nt,fresh,tail]


private theorem slices {b : SinterBlock} (blocks : f.blocks.toList = [b])
    (start : b.startOp = 0) (stop : b.endOp = f.numOps) (dec : f.decodeAllSlots = some xs)
    (ne : xs ≠ []) : f.blockSlices = some #[xs] := by
  have bs : f.blocks = #[b] := Array.ext' blocks
  have len := SinterFunc.length_of_decode dec
  have pos : 0 < f.numOps.toNat := len ▸ List.length_pos_iff.mpr ne
  rw [← SinterFunc.blockSlices_eq_windows,SinterFunc.blockSlicesList,dec,SinterFunc.slicesList,bs]
  simp [List.range_succ,start,stop,pos,← len,ne]
  exact ⟨List.length_pos_iff.mpr ne,rfl⟩

theorem Straight.wf {mods : Array SinterFunc} (m : Straight f t)
    (wf : checkFuncWf mods f = true) : checkFuncWf mods t = true := by
  obtain ⟨b,xs,ys,bs,start,stop,guardFree,dec,h,rfl⟩ := m.info
  let t := pack f ys
  have td : t.decodeAllSlots = some ys := decode_pack dec h.length
  have num : t.numOps = f.numOps := UInt32.toNat_inj.mp (by
    rw [← SinterFunc.length_of_decode td,← SinterFunc.length_of_decode dec,h.length])
  have a := slices bs start stop dec h.ne.1
  have z := slices (f := t) bs start (stop.trans num.symm) td h.ne.2
  have bytes : t.opsSlab.size = 16 * t.numOps.toNat := by
    have len := SinterFunc.decoded_length _ _ _ (t.decode_spec.symm.trans td)
    rw [Array.length_toList] at len
    exact len
  have ext : (t.opExt.isEmpty || t.opExt.size == t.numOps.toNat) = true := by
    rw [← SinterFunc.length_of_decode td]
    change ((SinterSlot.extensions ys.toArray).isEmpty ||
      (SinterSlot.extensions ys.toArray).size == ys.length) = true
    unfold SinterSlot.extensions
    split <;> simp
  change checkFuncWf mods t = true
  simp only [checkFuncWf,a,z,checkFuncSlices,Bool.and_eq_true] at wf ⊢
  refine ⟨⟨⟨⟨wf.1.1.1.1,wf.1.1.1.2⟩,ext⟩,beq_iff_eq.mpr bytes⟩,⟨?_,valid h dec b bs wf.2.1.2⟩,?_⟩
  · obtain ⟨ty,r,tok,l,r'⟩ := h.last
    have sz : f.blocks.size = 1 := by rw [← Array.length_toList,bs]; rfl
    have tz : t.blocks.size = 1 := sz
    have obs := wf.2.1.1
    simpa [checkObserveBoundedSlices,sz,tz,List.range_succ,h.length,l,r',h.ne.1,h.ne.2] using obs
  · obtain ⟨ty,r,tok,l,r'⟩ := h.last
    have fb : f.blocks = #[b] := Array.ext' bs
    have tb : t.blocks = #[b] := fb
    obtain ⟨locals,toks,_⟩ := frame (f := f) h ys b
    have preds : blockPredsFromSlices t 1 #[ys] = blockPredsFromSlices f 1 #[xs] := by
      simp [blockPredsFromSlices,List.range_succ,l,r']
    have dom : computeDomDefsFromSlices t #[ys] = computeDomDefsFromSlices f #[xs] := by
      change blockLocalNonTokDefsSlice t _ _ = _ at locals
      simp only [computeDomDefsFromSlices,fb,tb,show #[b].size = 1 from rfl,show #[xs].size = 1 from rfl,show #[ys].size = 1 from rfl,
        List.range_succ,List.range_zero,List.nil_append,List.foldlM_cons,List.foldlM_nil,
        getElem!_pos (i := 0) (by decide : 0 < (#[b]).size),Array.getElem_push_eq]
      simp [preds,locals,toks]
    have pass := wf.2.2
    rw [dom]
    split at pass <;> try contradiction
    rename_i ds he
    rw [he]
    simp only [fb,tb,show #[b].size = 1 from rfl,show #[xs].size = 1 from rfl,show #[ys].size = 1 from rfl,List.range_succ,
      List.range_zero,List.nil_append,List.all_cons,List.all_nil,Bool.and_true] at pass ⊢
    have tok : regTy? t = regTy? f := rfl
    have args : t.getArgs = f.getArgs := rfl
    have ar : t.arity = f.arity := rfl
    have ret : t.retTy = f.retTy := rfl
    simp only [checkBlockWfSlice,show #[xs][0]! = xs from rfl,
      show #[ys][0]! = ys from rfl,num,h.length,l,r',tok,args,ar,ret] at pass ⊢
    repeat' first | contradiction | split at pass
    all_goals
      try assumption
    all_goals
      have step : ∀ {a d z out}, checkBlockOps mods f (body xs) a d z = some out →
          checkBlockOps mods t (ys.take (xs.length - 1)) a d z = some out := by
        intro a d z out ho
        rw [← h.length]
        exact ops mods ys h guardFree rfl (by simp [Ready,initial]) ho
      simp_all only [↓reduceIte,↓reduceDIte,Option.some.injEq,Bool.false_eq_true]
      first | exact pass | skip
      try
        have hh := step (by assumption)
        rw [hh]
        exact pass

/-- Checking a leaf against an empty callee table rules out calls and
    tail calls. Extending that table cannot invalidate a successful check. -/
private theorem leaf_wf (mods : Array SinterFunc) (ok : checkFuncWf #[] f = true) :
    checkFuncWf mods f = true := by
  have ops (xs : Slots) (tok : VReg) (ds : List VReg) (gs : List GuardFact) (out) :
      checkBlockOps #[] f xs tok ds gs = some out →
      checkBlockOps mods f xs tok ds gs = some out := by
    induction xs generalizing tok ds gs with
    | nil => exact id
    | cons s ss ih =>
      intro h
      cases s <;> simp only [checkBlockOps,Array.size_empty,Nat.not_lt_zero,↓reduceDIte] at h ⊢
      all_goals
        repeat' first | contradiction | split at h
        all_goals simp_all only [↓reduceIte,↓reduceDIte,Option.some.injEq,Bool.false_eq_true]
        all_goals first | exact ih _ _ _ h | simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h ⊢; grind
  have block (i : Nat) (b : SinterBlock) (ss : Slots) (ds : List VReg)
      (h : checkBlockWfSlice #[] f i b ss ds = true) :
      checkBlockWfSlice mods f i b ss ds = true := by
    simp only [checkBlockWfSlice] at h ⊢
    repeat' first | contradiction | split at h
    all_goals
      try simp_all only [↓reduceIte,↓reduceDIte,Option.some.injEq,Bool.false_eq_true]
      try
        have pass := ops _ _ _ _ _ (by assumption)
        rw [pass]
        exact h
      all_goals simp [Array.size_empty] at h
  simp only [checkFuncWf,checkFuncSlices,Bool.and_eq_true] at ok ⊢
  refine ⟨ok.1,?_⟩
  have h := ok.2
  split at h <;> try contradiction
  rename_i slices hs
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1,?_⟩
  have rest := h.2
  split at rest <;> try contradiction
  rename_i ds hd
  exact List.all_eq_true.mpr fun i hi => block _ _ _ _ (List.all_eq_true.mp rest i hi)

theorem Modified.wf {mods : Array SinterFunc} (m : Modified f t)
    (wf : checkFuncWf mods f = true) : checkFuncWf mods t = true := by
  cases m with
  | line a => exact a.wf wf
  | loop a => exact leaf_wf mods a.wf

theorem lower_wf {mods : Array SinterFunc} (wf : checkFuncWf mods f = true) :
    checkFuncWf mods (lower f) = true := by
  rcases cases_lower f with same|m
  · rwa [same]
  · exact m.wf wf

end RegionLower
end Sinter.Core
