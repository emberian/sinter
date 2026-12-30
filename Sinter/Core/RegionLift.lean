/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionCall

/-! Composition of open machine regions. A piece either finishes the
computation or exits at a block entry in the same function having spent
at least one unit of fuel. This stronger invariant permits arbitrary
nesting of joins and loops without a global graph correctness test. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Sinter.Core
open Sinter.Ir

def Current (f : SinterFunc) (m : SinterModule) (s : ExecState) :=
  m.funcs[s.funcId.toNat]? = some f ∧ s.blkId.toNat < f.blocks.size

def Entry (f : SinterFunc) (s : ExecState) :=
  ∃ b, f.blocks[s.blkId.toNat]? = some b ∧ s.pc = b.startOp

structure Sim (f : SinterFunc) (m : SinterModule) (n : Nat) (s : ExecState) (x : Result) : Prop where
  done : finish m x = runSteps n m s
  exit : ∀ {k t}, x = some (k,.next t) → k < n ∧ Current f m t ∧ Entry f t

def Starts (f : SinterFunc) (b : UInt16) (r : SRegion) : Prop :=
  ∀ {m s}, Current f m s → Entry f s → s.blkId = b →
    ∀ n ρ, Sim f m n s (evalRegion m ρ r n s)

variable {f : SinterFunc} {m : SinterModule} {s : ExecState} {n : Nat}

theorem noNext (m : SinterModule) (s t : ExecState) (n : Nat) :
    runSteps n m s ≠ some (.next t) := by
  induction n generalizing s with
  | zero => simp [runSteps]
  | succ n ih =>
    rw [runSteps]
    split <;> first | exact ih _ | contradiction | simp_all

theorem cfg_ok (f : SinterFunc) (m : SinterModule) (n : Nat) (s : ExecState) (ρ : Cache) :
    Sim f m n s (evalRegion m ρ .cfg n s) := by
  simp only [evalRegion]
  cases e : runSteps n m s with
  | none => exact ⟨e.symm,by simp⟩
  | some o =>
    cases o with
    | next => exact (noNext _ _ _ _ e).elim
    | _ => exact ⟨e.symm,by simp⟩

theorem Sim.bind {x : Result} (a : Sim f m n s x) {k : Run}
    (b : ∀ j t, x = some (j,.next t) → Sim f m j t (k j t)) :
    Sim f m n s (thenRun x k) := by
  match x with
  | none | some (_,.returned ..) | some (_,.trapped ..) => exact a
  | some (j,.next t) =>
    have c := b j t rfl
    refine ⟨c.done.trans a.done,?_⟩
    intro i u hu
    obtain ⟨lt,rest⟩ := c.exit hu
    exact ⟨Nat.lt_trans lt (a.exit rfl).1,rest⟩

theorem Sim.route {x : Result} {b : UInt16} {k : Run} (a : Sim f m n s x)
    (go : ∀ j t, x = some (j,.next t) → t.blkId = b → Sim f m j t (k j t)) :
    Sim f m n s (thenRun x fun j t =>
      if t.blkId == b then k j t else some (j,.next t)) := by
  match x with
  | none | some (_,.returned ..) | some (_,.trapped ..) => exact a
  | some (j,.next t) =>
    simp only [thenRun]
    split
    next h =>
      have c := go j t rfl (beq_iff_eq.mp h)
      refine ⟨c.done.trans a.done,?_⟩
      intro i u hu
      obtain ⟨lt,rest⟩ := c.exit hu
      exact ⟨Nat.lt_trans lt (a.exit rfl).1,rest⟩
    next => exact a

theorem Starts.join {i j : UInt16} {a b : SRegion}
    (ha : Starts f i a) (hb : Starts f j b) : Starts f i (.join j a b) := by
  intro m s h e bi n ρ
  simp only [evalRegion]
  have p := ha h e bi n ρ
  apply p.route
  intro k t ht id
  exact hb (p.exit ht).2.1 (p.exit ht).2.2 id k ρ

theorem Starts.loop {i : UInt16} {a : SRegion} (ha : Starts f i a)
    (ps xs os : Array VReg) : Starts f i (.loop i ps xs a os) := by
  intro m s h e bi n ρ
  simp only [evalRegion]
  suffices ∀ j k t, k ≤ j → Current f m t → Entry f t → t.blkId = i →
      Sim f m k t (iterate i (evalRegion m ρ a) j k t) from this n n s (Nat.le_refl _) h e bi
  intro j
  induction j with
  | zero =>
    intro k t le _ _ _
    have : k = 0 := by omega
    subst k
    exact ⟨rfl,by simp [iterate]⟩
  | succ j ih =>
    intro k t le ht et bt
    have p := ha ht et bt k ρ
    simp only [iterate]
    apply p.route
    intro l u hu bu
    obtain ⟨lt,c,d⟩ := p.exit hu
    exact ih _ _ (by omega) c d bu

theorem fetch_eq {op : SinterSlot} (cur : Current f m s)
    (fetch : f.getSlot? s.pc.toNat = some op) :
    stepState m s = suppliedStep op m s := by
  obtain ⟨hf,hb⟩ := cur
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
  unfold stepState suppliedStep stepWith
  simp only [dite_eq_left hi,dite_eq_left hb,fetch]

/-- Complete one resolved parallel edge. -/
def edgeOf (f : SinterFunc) (dst off : UInt16) (cnt : UInt8) : SRegion :=
  match f.blocks[dst.toNat]? with
  | some b => match f.getArgs off cnt, f.getArgs b.paramsOff b.paramsCnt with
    | some xs, some ps => .step (.edge ⟨dst,b.startOp,ps.toArray,xs.toArray⟩)
    | _,_ => .cfg
  | none => .cfg

def tableEdge (f : SinterFunc) (dst : UInt16) : SRegion :=
  match f.blocks[dst.toNat]? with
  | some b => if b.paramsCnt == 0 then .step (.edge ⟨dst,b.startOp,#[],#[]⟩) else .cfg
  | none => .cfg

theorem jump_ok {d o : UInt16} {c : UInt8} (cur : Current f m s)
    (step : stepState m s = suppliedStep (.br d o c 0) m s) (n : Nat) (ρ : Cache) :
    Sim f m n s (evalRegion m ρ (edgeOf f d o c) n s) := by
  unfold edgeOf
  split <;> try exact cfg_ok ..
  rename_i b hb
  split <;> try exact cfg_ok ..
  rename_i xs ps hx hp
  obtain ⟨hf,hs⟩ := cur
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
  have hb' := hb
  obtain ⟨hd,rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  cases n with
  | zero => simp only [evalRegion,atomRun]; exact ⟨rfl,by simp⟩
  | succ n =>
    simp only [evalRegion,atomRun]
    constructor
    · rw [runSteps,step]
      simp only [suppliedStep, stepWith,dite_eq_left hi,dite_eq_left hs,dite_eq_left hd,hx,hp,finish,Edge.bind]
      <;> rfl
    · intro k t eq
      cases eq
      exact ⟨Nat.lt_succ_self _,⟨Array.getElem?_eq_getElem hi,hd⟩,_,hb',rfl⟩

theorem table_ok {i o c d tok : UInt16} (cur : Current f m s)
    (step : stepState m s = suppliedStep (.brTable i o c d tok) m s)
    (ts : List UInt16) (get : f.getTable o c = some ts) (n : Nat) (ρ : Cache) :
    Sim f m n s (evalRegion m ρ
      (.switch i (ts.toArray.map (tableEdge f)) (tableEdge f d) #[]) n s) := by
  have choose : evalRegion m ρ
      (.switch i (ts.toArray.map (tableEdge f)) (tableEdge f d) #[]) n s =
      evalRegion m ρ (tableEdge f (tableTarget ts d (rdReg s.regs i))) n s := by
    simp only [evalRegion,Array.getElem?_map,List.getElem?_toArray,tableTarget]
    cases ts[(rdReg s.regs i).toNat]? <;> rfl
  rw [choose]
  unfold tableEdge
  split <;> try exact cfg_ok ..
  rename_i b hb
  split <;> try exact cfg_ok ..
  rename_i hp
  obtain ⟨hf,hs⟩ := cur
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
  have hb' := hb
  obtain ⟨hd,rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  cases n with
  | zero => simp only [evalRegion,atomRun]; exact ⟨rfl,by simp⟩
  | succ n =>
    simp only [evalRegion,atomRun]
    constructor
    · rw [runSteps,step]
      simp only [suppliedStep, stepWith,dite_eq_left hi,dite_eq_left hs,get,dite_eq_left hd,hp,
        finish,Edge.bind,↓reduceIte]
      rfl
    · intro k t eq
      cases eq
      exact ⟨Nat.lt_succ_self _,⟨Array.getElem?_eq_getElem hi,hd⟩,_,hb',rfl⟩

def scalar (d : VReg) (e : Expr) := SRegion.step (.set ⟨d,e,.compute⟩)
def instruction : SinterSlot → SRegion
  | .const64 t d x => scalar d (.lit t x)
  | .mov t d x => scalar d (.mov t x)
  | .alu op d x y => scalar d (.bin op x y)
  | .aluImm op d x k => scalar d (.imm op x k)
  | .cmp cc w d x y => scalar d (.cmp cc w x y)
  | .select t d c x y => scalar d (.mux t c x y)
  | .viewLen d v tok => scalar d (.len v tok)
  | op => .effect op

def advance (m : SinterModule) (op : SinterSlot) (n : Nat) (s : ExecState) :=
  match suppliedStep op m s with
  | none => none
  | some (.next t) => continueStep m op n s t
  | some o => some (n,o)

theorem instruction_eq (op : SinterSlot) (cur : Current f m s) (ρ : Cache) (n : Nat) :
    evalRegion m ρ (instruction op) (n+1) s = advance m op n s := by
  obtain ⟨hf,hs⟩ := cur
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
  cases op <;> simp only [instruction,scalar,evalRegion] <;> try rfl
  all_goals simp only [advance,suppliedStep, stepWith,dite_eq_left hi,dite_eq_left hs,continueStep,transfer,
    atomRun,Assign.value,Expr.eval,put,Bool.false_eq_true,↓reduceIte]
  case alu op d x y => cases evalAlu op (rdReg s.regs x) (rdReg s.regs y) <;> rfl
  case aluImm op d x k =>
    have e : (Int32.ofBitVec k.toBitVec).toBitVec = k.toBitVec := rfl
    rw [e]
    cases evalAlu op (rdReg s.regs x) (UInt64.ofBitVec (k.toBitVec.signExtend 64)) <;> rfl
  case select => split <;> rfl
  case viewLen d v tok =>
    by_cases h : v.toNat < s.arenas.size
    · simp [h]
    · simp [h]

theorem instruction_zero (op : SinterSlot) (m : SinterModule) (s : ExecState) (ρ : Cache) :
    evalRegion m ρ (instruction op) 0 s = none := by
  cases op <;> simp only [instruction,scalar,evalRegion,atomRun,effectRun]

/-- Ordinary operations increment the PC and preserve the current function. -/
theorem ordinary {op : SinterSlot} {t : ExecState} (cur : Current f m s)
    (nt : op.isTerminator = false) (tr : transfer op = false)
    (ok : suppliedStep op m s = some (.next t)) : Current f m t ∧ t.pc = s.pc+1 := by
  obtain ⟨hf,hs⟩ := cur
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
  cases op <;> try contradiction
  all_goals
    simp only [suppliedStep, stepWith,dite_eq_left hi,dite_eq_left hs] at ok
    repeat first | contradiction | split at ok
    all_goals cases ok <;> exact ⟨⟨Array.getElem?_eq_getElem hi,hs⟩,rfl⟩

theorem after_call {ty : ValTy} {d out id off tok : UInt16} {c : UInt8}
    {t : ExecState} {r : SRegion} (cur : Current f m s)
    (step : stepState m s = some (.next t))
    (eq : suppliedStep (.call ty d out id off c tok) m s = some (.next t))
    (ρ : Cache) (rest : ∀ j u, Current f m u → u.pc = s.pc+1 →
      Sim f m j u (evalRegion m ρ r j u)) (n : Nat) :
    Sim f m (n+1) s (thenRun (callUntil m s.frames.length n t) (evalRegion m ρ r)) := by
  have done : finish m (callUntil m s.frames.length n t) = runSteps (n+1) m s := by
    rw [call_done,runSteps,step]
  cases h : callUntil m s.frames.length n t with
  | none => rw [h] at done; exact ⟨done,by simp [thenRun]⟩
  | some x =>
    rw [h] at done
    rcases x with ⟨k,o⟩
    cases o with
    | next u =>
      have stack : t.frames = [] ++ frame s d :: s.frames := call_frame eq
      obtain ⟨lt,ok⟩ := call_exit stack h
      have current : Current f m u := by
        simpa [Current,ok.func,ok.block,frame] using cur
      have tail := rest k u current ok.pc
      refine ⟨tail.done.trans done,?_⟩
      intro j v hv
      obtain ⟨le,p⟩ := tail.exit hv
      exact ⟨by omega,p⟩
    | _ => exact ⟨done,by simp [thenRun]⟩

theorem chain {op : SinterSlot} {r : SRegion} (cur : Current f m s)
    (nt : op.isTerminator = false) (fetch : f.getSlot? s.pc.toNat = some op)
    (ρ : Cache) (rest : ∀ j t, Current f m t → t.pc = s.pc+1 →
      Sim f m j t (evalRegion m ρ r j t)) (n : Nat) :
    Sim f m n s (evalRegion m ρ (.seq (instruction op) r) n s) := by
  rw [evalRegion]
  cases n with
  | zero =>
    simp only [instruction_zero,thenRun]
    exact ⟨rfl,by simp⟩
  | succ n =>
    simp only [instruction_eq op cur,advance]
    have step := fetch_eq cur fetch
    cases eq : suppliedStep op m s with
    | none => exact ⟨by rw [runSteps,step,eq]; rfl,by simp [thenRun]⟩
    | some o =>
      cases o with
      | returned | trapped => exact ⟨by rw [runSteps,step,eq]; rfl,by simp [thenRun]⟩
      | next t =>
        dsimp only [continueStep]
        split
        · exact after_call cur (step.trans eq) eq ρ rest n
        by_cases tr : transfer op = true
        · simp only [tr,↓reduceIte]
          cases e : runSteps n m t with
          | none => exact ⟨by rw [runSteps,step,eq]; exact e.symm,by simp [thenRun]⟩
          | some out =>
            cases out with
            | next => exact (noNext _ _ _ _ e).elim
            | _ => exact ⟨by rw [runSteps,step,eq]; exact e.symm,by simp [thenRun]⟩
        · obtain ⟨c,p⟩ := ordinary cur nt (by simpa using tr) eq
          have next := rest n t c p
          simp only [tr,thenRun]
          refine ⟨by rw [runSteps,step,eq]; exact next.done,?_⟩
          intro j u hu
          obtain ⟨lt,more⟩ := next.exit hu
          exact ⟨by omega,more⟩

def terminator (f : SinterFunc) : SinterSlot → SRegion
  | .br d o c _ => edgeOf f d o c
  | .brCond i t a b z c d _ => .branch i (edgeOf f t a b) (edgeOf f z c d) #[]
  | .brTable i o c d _ => match f.getTable o c with
    | some ts => .switch i (ts.toArray.map (tableEdge f)) (tableEdge f d) #[]
    | none => .cfg
  | op => .effect op

theorem terminate_ok {op : SinterSlot} (cur : Current f m s)
    (term : op.isTerminator = true) (fetch : f.getSlot? s.pc.toNat = some op)
    (n : Nat) (ρ : Cache) :
    Sim f m n s (evalRegion m ρ (terminator f op) n s) := by
  have step := fetch_eq cur fetch
  cases op <;> try contradiction
  case br => exact jump_ok cur step n ρ
  case brCond i t a b z c d tok =>
    simp only [terminator,evalRegion]
    split
    next h =>
      apply jump_ok cur _ n ρ
      rw [step]
      simp only [suppliedStep, stepWith,h,↓reduceIte]
    next h =>
      apply jump_ok cur _ n ρ
      rw [step]
      simp only [suppliedStep, stepWith,h,Bool.false_eq_true,↓reduceIte]
  case brTable =>
    rw [terminator]
    split
    next ts ht => exact table_ok cur step ts ht n ρ
    next => exact cfg_ok ..
  all_goals
    cases n with
    | zero => simp only [terminator,evalRegion,effectRun]; exact ⟨rfl,by simp⟩
    | succ n =>
      simp only [terminator,evalRegion,effectRun,← step]
      cases e : stepState m s with
      | none => exact ⟨by rw [runSteps,e]; rfl,by simp⟩
      | some out =>
        cases out with
        | returned | trapped => exact ⟨by rw [runSteps,e]; rfl,by simp⟩
        | next t =>
          first
          | obtain ⟨hf,hs⟩ := cur
            obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
            rw [step] at e
            simp only [suppliedStep, stepWith,dite_eq_left hi,dite_eq_left hs] at e
            cases e
          | simp only [continueStep,transfer,↓reduceIte]
            cases h : runSteps n m t with
            | none => exact ⟨by rw [runSteps,e]; exact h.symm,by simp⟩
            | some o =>
              cases o with
              | next => exact (noNext _ _ _ _ h).elim
              | _ => exact ⟨by rw [runSteps,e]; exact h.symm,by simp⟩

def readBody (f : SinterFunc) : Nat → UInt32 → SRegion
  | 0,_ => .cfg
  | k+1,pc =>
    match f.slotReader pc.toNat with
    | none => .cfg
    | some op => if op.isTerminator then terminator f op
      else .seq (instruction op) (readBody f k (pc+1))

theorem readBody_ok (cur : Current f m s) (len n : Nat) (ρ : Cache) :
    Sim f m n s (evalRegion m ρ (readBody f len s.pc) n s) := by
  induction len generalizing s n with
  | zero => exact cfg_ok ..
  | succ k ih =>
    rw [readBody,SinterFunc.slotReader_eq]
    split
    · exact cfg_ok ..
    next op fetch =>
      split
      next h => exact terminate_ok cur h fetch n ρ
      next h =>
        apply chain cur (by simpa using h) fetch ρ _ n
        intro j t c ht
        rw [← ht]
        exact ih c j

def block (f : SinterFunc) (i : UInt16) : SRegion :=
  match f.blocks[i.toNat]? with
  | none => .cfg
  | some b => readBody f (b.endOp.toNat - b.startOp.toNat) b.startOp

theorem block_ok (f : SinterFunc) (i : UInt16) : Starts f i (block f i) := by
  intro m s cur en id n ρ
  obtain ⟨b,h,p⟩ := en
  rw [block,← id,h]
  simp only [← p]
  exact readBody_ok cur _ _ _

end Sinter.Core
