/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.Wasm

/-!
A certifying compiler for the integer, single-memory, acyclic Wasm core.
Stacks are top first. The compiler assigns SSA names, lays out blocks and
packs slabs. A separate pass follows the packed instructions from entry,
checking both successors and the parallel copy at every join. Its proof
uses the small-step machine directly, including its fuel and trap behavior.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace Sinter.Frontend.Wasm
open Sinter.Ir
namespace Cfg

abbrev Words := Array UInt64

def read (r : Words) (i : VReg) := if h : i.toNat < r.size then r[i.toNat] else 0
def put (r : Words) (i : VReg) (x : UInt64) :=
  if i.toNat < r.size then r.set! i.toNat x else r

def high (n : Nat) (r : Words) (i : VReg) (x : UInt64) :=
  put (if r.size < n then r ++ Array.replicate (n - r.size) 0 else r) i x

def bindArgs (r : Words) (xs : List VReg) (vs : List UInt64) :=
  (xs.zip vs).foldl (fun a (i,v) => put a i v) r

def bindHigh (n : Nat) (r : Words) (xs : List VReg) (vs : List UInt64) :=
  (xs.zip vs).foldl (fun a (i,v) => high n a i v) r

@[simp] theorem size_put (r : Words) (d : VReg) (x : UInt64) :
    (put r d x).size = r.size := by unfold put; split <;> simp

theorem read_put (r : Words) (d i : VReg) (x : UInt64) (h : d.toNat < r.size) :
    read (put r d x) i = if d = i then x else read r i := by
  have aux (a : Words) : read a i = a[i.toNat]?.getD 0 := by
    by_cases hi : i.toNat < a.size
    · simp [read, hi]
    · rw [Array.getElem?_eq_none (by omega)]; simp [read, hi]
  simp only [aux, put, h, ↓reduceIte, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds, UInt16.toNat_inj]
  split <;> rfl

theorem read_others (r : Words) (d : VReg) (x : UInt64)
    (h : d.toNat < r.size) (xs : List VReg) (fresh : d ∉ xs) :
    xs.map (read (put r d x)) = xs.map (read r) := by
  apply List.map_congr_left
  intro i hi
  exact (read_put r d i x h).trans (ite_eq_right (by rintro rfl; contradiction))

@[simp] theorem size_bind (r : Words) (xs : List VReg) (vs : List UInt64) :
    (bindArgs r xs vs).size = r.size := by
  induction xs generalizing r vs with
  | nil => rfl
  | cons i xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs => exact (ih (put r i v) vs).trans (size_put ..)

theorem bind_skip (r : Words) (xs : List VReg) (vs : List UInt64) (i : VReg)
    (valid : ∀ x ∈ xs, x.toNat < r.size) (hi : i ∉ xs) :
    read (bindArgs r xs vs) i = read r i := by
  induction xs generalizing r vs with
  | nil => rfl
  | cons j xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.mem_cons, not_or] at hi
      refine (ih (put r j v) vs (by simpa using fun x hx => valid x (List.mem_cons_of_mem j hx)) hi.2).trans ?_
      rw [read_put _ _ _ _ (valid j (by simp)), ite_eq_right (Ne.symm hi.1)]

theorem bind_reads (r : Words) (xs : List VReg) (vs : List UInt64)
    (valid : ∀ x ∈ xs, x.toNat < r.size) (nd : xs.Nodup) (len : xs.length = vs.length) :
    xs.map (read (bindArgs r xs vs)) = vs := by
  induction xs generalizing r vs with
  | nil => cases vs <;> simp_all
  | cons i xs ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      have ht : ∀ x ∈ xs, x.toNat < (put r i v).size :=
        fun x hx => by rw [size_put]; exact valid x (by simp [hx])
      obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
      change (i :: xs).map (read (bindArgs (put r i v) xs vs)) = v :: vs
      rw [List.map_cons, ih _ _ ht nd (by simpa using len), bind_skip _ _ _ _ ht fresh,
          read_put _ _ _ _ (valid i (by simp)), ite_eq_left rfl]

structure Env (α : Type) where
  s : List α
  l : List α

def Env.map {α β : Type} (e : Env α) (f : α → β) : Env β := ⟨e.s.map f, e.l.map f⟩
def Env.flat {α : Type} (e : Env α) := e.s ++ e.l

def single (f : SinterFunc) : SinterModule := { entryFunc := 0, funcs := #[f] }

structure Pos where
  b : UInt16
  pc : UInt32

def Pos.next (p : Pos) : Pos := ⟨p.b, p.pc + 1⟩

def state (p : Pos) (r u : Words) (m : ArenaView) : ExecState :=
  { funcId := 0, blkId := p.b, pc := p.pc, regs := r, regsHi := u,
    frames := [], arenas := #[m], snaps := [] }

abbrev Sem := Env UInt64 → ArenaView → StepOutcome
abbrev Test := Env VReg → Pos → Nat → Bool

def Sound (f : SinterFunc) (c : Test) (s : Sem) : Prop :=
  ∀ e p k r u m, r.size = f.numRegs.toNat → c e p k = true →
    runSteps k (single f) (state p r u m) = some (s (e.map (read r)) m)

def fetch (f : SinterFunc) (p : Pos) : Option SinterSlot :=
  if p.b.toNat < f.blocks.size then f.getSlot? p.pc.toNat else none

theorem fetched {f : SinterFunc} {p : Pos} {sl : SinterSlot} (h : fetch f p = some sl) :
    p.b.toNat < f.blocks.size ∧ f.getSlot? p.pc.toNat = some sl := by
  unfold fetch at h; split at h <;> simp_all

/-- Scalar operations that write one fresh name. Operands are in pop order. -/
inductive Prim where
  | const (v : UInt64)
  | bin (op : AluOp)
  | cmp (is32 : Bool) (cc : CmpCond)
  | select
  | len
  | load (w : MemWidth) (z : Bool) (off : UInt32)

def pops : Prim → Nat
  | .const _ | .len => 0
  | .load .. => 1
  | .bin .. | .cmp .. => 2
  | .select => 3

def inst (a : Prim) (d t : VReg) (xs : List VReg) : SinterSlot :=
  match a with
  | .const v => .const64 .i64 d v
  | .bin op => .alu op d (xs[1]?.getD 0) (xs[0]?.getD 0)
  | .cmp b cc => .cmp cc b d (xs[1]?.getD 0) (xs[0]?.getD 0)
  | .select => .select .i64 d (xs[0]?.getD 0) (xs[2]?.getD 0) (xs[1]?.getD 0)
  | .len => .viewLen d 0 t
  | .load w z off => .sliceLoad w z d 0 (xs[0]?.getD 0) t off

def argsOf : SinterSlot → VReg × VReg
  | .const64 _ d _ | .alu _ d .. | .cmp _ _ d .. | .select _ d .. => (d,0)
  | .viewLen d _ t | .sliceLoad _ _ d _ _ t _ => (d,t)
  | _ => (0,0)

def scalar : Prim → Bool
  | .load w .. => w != .w128
  | _ => true

def compute (a : Prim) (xs : List UInt64) (m : ArenaView) : Option UInt64 :=
  match a with
  | .const v => some v
  | .bin op => evalAlu op (xs[1]?.getD 0) (xs[0]?.getD 0)
  | .cmp b cc => some (evalCmp cc b (xs[1]?.getD 0) (xs[0]?.getD 0))
  | .select => some (if xs[0]?.getD 0 != 0 then xs[2]?.getD 0 else xs[1]?.getD 0)
  | .len => some m.byteLen
  | .load w z off => some (m.readMasked w z (xs[0]?.getD 0) off)

def trap (code : UInt32) (m : ArenaView) : StepOutcome := .trapped code #[m] []

def semPrim (a : Prim) (k : Sem) : Sem := fun e m =>
  match compute a e.s m with
  | none => trap 1 m
  | some x => k ⟨x :: e.s.drop (pops a), e.l⟩ m

def testPrim (f : SinterFunc) (a : Prim) (k : Test) : Test := fun e p n =>
  match n, fetch f p with
  | n+1, some sl =>
    let (d,t) := argsOf sl
    scalar a && pops a ≤ e.s.length && d.toNat < f.numRegs.toNat &&
      decide (d ∉ e.flat) && Sinter.Opt.AeGraph.slotEq sl (inst a d t e.s) &&
      k ⟨d :: e.s.drop (pops a), e.l⟩ p.next n
  | _, _ => false

private theorem get_map (r : Words) (xs : List VReg) (i : Nat) (h : i < xs.length) :
    read r (xs[i]?.getD 0) = (xs.map (read r))[i]?.getD 0 := by
  simp [List.getElem?_eq_getElem h]

private theorem prim_step (f : SinterFunc) (a : Prim) (p : Pos) (d t : VReg)
    (xs : List VReg) (r u : Words) (m : ArenaView)
    (hs : scalar a = true) (hl : pops a ≤ xs.length)
    (hf : fetch f p = some (inst a d t xs)) :
    ∃ u', stepState (single f) (state p r u m) =
      match compute a (xs.map (read r)) m with
      | none => some (trap 1 m)
      | some x => some (.next (state p.next (put r d x) u' m)) := by
  obtain ⟨hb,hg⟩ := fetched hf
  unfold stepState
  simp only [state, single, UInt16.toNat_zero, ↓reduceDIte, List.getElem_toArray,
    List.getElem_cons_zero, hb, hg]
  cases a <;> simp only [scalar, pops] at hs hl
  case const v => exact ⟨high r.size u d 0, rfl⟩
  case len => exact ⟨u, rfl⟩
  case bin op =>
    refine ⟨u, ?_⟩
    change (match evalAlu op (read r (xs[1]?.getD 0)) (read r (xs[0]?.getD 0)) with
      | some x => some (StepOutcome.next (state p.next (put r d x) u m))
      | none => some (trap 1 m)) = _
    rw [get_map _ _ _ (by omega), get_map _ _ _ (by omega)]
    simp only [compute]; split <;> rename_i eq <;> rw [eq] <;> rfl
  case cmp b cc =>
    refine ⟨u, ?_⟩
    simp only [compute, ← get_map r xs 1 (by omega), ← get_map r xs 0 (by omega)]
    rfl
  case select =>
    refine ⟨high r.size u d (if read r (xs[0]?.getD 0) != 0 then
      read u (xs[2]?.getD 0) else read u (xs[1]?.getD 0)), ?_⟩
    simp only [compute, ← get_map r xs 2 (by omega), ← get_map r xs 1 (by omega),
      ← get_map r xs 0 (by omega)]
    rfl
  case load w z off =>
    refine ⟨high r.size u d 0, ?_⟩
    cases w <;> first | contradiction | (simp only [compute, ← get_map r xs 0 (by omega)]; rfl)

theorem prim_sound {f : SinterFunc} (a : Prim) {k : Test} {s : Sem} (ih : Sound f k s) :
    Sound f (testPrim f a k) (semPrim a s) := by
  intro e p n r u m sz h
  unfold testPrim at h
  split at h <;> try contradiction
  rename_i n sl hslot
  simp only [Bool.and_eq_true, decide_eq_true_eq,
    Sinter.Opt.AeGraph.slotEq_iff] at h
  obtain ⟨⟨⟨⟨⟨ha, hl⟩, hd⟩, fresh⟩, he⟩, hnext⟩ := h
  have hvalid := hd
  rw [← sz] at hvalid
  obtain ⟨u',step⟩ := prim_step f a p _ _ _ r u m ha hl (hslot.trans (congrArg some he))
  simp only [runSteps, step, semPrim, Env.map]
  cases hh : compute a (e.s.map (read r)) m with
  | none => rfl
  | some x =>
    have go := ih _ _ _ (put r (argsOf sl).1 x) u' m (by simp [sz]) hnext
    simp only [Env.flat, List.mem_append, not_or] at fresh
    simp only [Env.map, List.map_cons, read_put _ _ _ _ hvalid, ↓reduceIte,
      List.map_drop, read_others _ _ _ hvalid _ fresh.1,
      read_others _ _ _ hvalid _ fresh.2] at go
    exact go

/-- The names passed along an edge may alias. Target names must be distinct. -/
def edge (f : SinterFunc) (e : Env VReg) (k : Test)
    (b off : UInt16) (cnt : UInt8) (n : Nat) : Bool :=
  if h : b.toNat < f.blocks.size then
    let dest := f.blocks[b.toNat]
    match f.getArgs off cnt, f.getArgs dest.paramsOff dest.paramsCnt with
    | some xs, some ys =>
      xs == e.flat && xs.length == ys.length && decide ys.Nodup &&
        ys.all (fun i => i.toNat < f.numRegs.toNat) &&
        k ⟨ys.take e.s.length, ys.drop e.s.length⟩ ⟨b,dest.startOp⟩ n
    | _, _ => false
  else false

/-- Reproduce the parallel copy performed by both branch instructions. -/
def jump (f : SinterFunc) (r u : Words) (m : ArenaView)
    (b off : UInt16) (cnt : UInt8) : Option StepOutcome :=
  if h : b.toNat < f.blocks.size then
    let dest := f.blocks[b.toNat]
    match f.getArgs off cnt, f.getArgs dest.paramsOff dest.paramsCnt with
    | some xs, some ys =>
      some (.next (state ⟨b,dest.startOp⟩ (bindArgs r ys (xs.map (read r)))
        (bindHigh r.size u ys (xs.map (read u))) m))
    | _, _ => none
  else none

def resume (f : SinterFunc) (n : Nat) : Option StepOutcome → Option StepOutcome
  | none => none
  | some (.next st) => runSteps n (single f) st
  | some out => some out

theorem edge_sound {f : SinterFunc} {k : Test} {s : Sem} (ih : Sound f k s)
    (e : Env VReg) (r u : Words) (m : ArenaView) (b off : UInt16) (cnt : UInt8)
    (n : Nat) (sz : r.size = f.numRegs.toNat) (h : edge f e k b off cnt n = true) :
    resume f n (jump f r u m b off cnt) = some (s (e.map (read r)) m) := by
  unfold jump edge at *
  split at h <;> try contradiction
  rename_i hb
  rw [dite_eq_left hb]
  dsimp only at h ⊢
  split at h <;> try contradiction
  rename_i xs ys hx hy
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨rflx, len⟩, nd⟩, valid⟩, h⟩ := h
  subst xs
  simp only [resume]
  have hr := bind_reads r ys (e.flat.map (read r)) (by rw [sz]; exact valid) nd
    (by simp [len])
  have go := ih _ _ n (bindArgs r ys (e.flat.map (read r)))
    (bindHigh r.size u ys (e.flat.map (read u))) m (by simp [sz]) h
  simp only [Env.map, List.map_take, List.map_drop, hr] at go
  simp only [Env.flat, List.map_append] at go
  have ha : (e.s.map (read r) ++ e.l.map (read r)).take e.s.length = e.s.map (read r) := by
    simp
  have hd : (e.s.map (read r) ++ e.l.map (read r)).drop e.s.length = e.l.map (read r) := by
    simp
  rw [ha,hd] at go
  simpa only [Env.flat, List.map_append, Env.map] using go

def testJump (f : SinterFunc) (k : Test) : Test := fun e p n =>
  match n, fetch f p with
  | n+1, some (.br b off cnt _) => edge f e k b off cnt n
  | _, _ => false

def testIf (f : SinterFunc) (kt kf : Test) : Test := fun e p n =>
  match n, e.s, fetch f p with
  | n+1, i::xs, some (.brCond j b o c b' o' c' _) =>
    i == j && edge f ⟨xs,e.l⟩ kt b o c n && edge f ⟨xs,e.l⟩ kf b' o' c' n
  | _, _, _ => false

def semIf (kt kf : Sem) : Sem := fun e m =>
  match e.s with
  | i::xs => (if i != 0 then kt else kf) ⟨xs,e.l⟩ m
  | [] => trap 4 m

theorem jump_sound {f : SinterFunc} {k : Test} {s : Sem} (ih : Sound f k s) :
    Sound f (testJump f k) s := by
  intro e p n r u m sz h
  unfold testJump at h
  split at h <;> try contradiction
  rename_i n b o c t hs
  obtain ⟨hb,hg⟩ := fetched hs
  have hstep : stepState (single f) (state p r u m) = jump f r u m b o c := by
    unfold stepState
    simp only [state, single, UInt16.toNat_zero, List.getElem_toArray, List.getElem_cons_zero, hb, hg, ↓reduceDIte]
    rfl
  rw [runSteps,hstep]
  exact edge_sound ih e r u m _ _ _ _ sz h

theorem cond_sound {f : SinterFunc} {kt kf : Test} {st sf : Sem}
    (ht : Sound f kt st) (hf : Sound f kf sf) :
    Sound f (testIf f kt kf) (semIf st sf) := by
  intro e p n r u m sz h
  unfold testIf at h
  split at h <;> try contradiction
  rename_i n i xs j b o c b' o' c' t hx hs
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl,h₁⟩,h₂⟩ := h
  obtain ⟨hb,hg⟩ := fetched hs
  have hstep : stepState (single f) (state p r u m) =
      (let (a,v,w) := if read r i != 0 then (b,o,c) else (b',o',c')
       jump f r u m a v w) := by
    unfold stepState
    simp only [state, single, UInt16.toNat_zero, List.getElem_toArray, List.getElem_cons_zero, hb, hg, ↓reduceDIte]
    rfl
  rw [runSteps,hstep]
  simp only [semIf, Env.map, hx, List.map_cons]
  cases hcond : (read r i != 0) with
  | true => exact edge_sound ht _ r u m _ _ _ _ sz h₁
  | false => exact edge_sound hf _ r u m _ _ _ _ sz h₂

def testStore (f : SinterFunc) (w : MemWidth) (off : UInt32) (k : Test) : Test := fun e p n =>
  match n, e.s, fetch f p with
  | n+1, v::i::xs, some (.sliceStore w' _ a j y _ off') =>
    w != .w128 && w == w' && a == 0 && i == j && v == y && off == off' &&
      k ⟨xs,e.l⟩ p.next n
  | _, _, _ => false

def semStore (w : MemWidth) (off : UInt32) (k : Sem) : Sem := fun e m =>
  match e.s with
  | v::i::xs => k ⟨xs,e.l⟩ (m.writeMasked w i off v)
  | _ => trap 4 m

theorem store_sound {f : SinterFunc} {k : Test} {s : Sem} (w : MemWidth) (off : UInt32)
    (ih : Sound f k s) : Sound f (testStore f w off k) (semStore w off s) := by
  intro e p n r u m sz h
  unfold testStore at h
  split at h <;> try contradiction
  rename_i n v i xs w' t a j y t' off' hx hs
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hw,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,h⟩ := h
  obtain ⟨hb,hg⟩ := fetched hs
  have hstep : stepState (single f) (state p r u m) =
      some (.next (state p.next r u (m.writeMasked w (read r i) off (read r v)))) := by
    unfold stepState
    simp only [state, single, UInt16.toNat_zero, List.getElem_toArray, List.getElem_cons_zero, hb, hg, ↓reduceDIte]
    cases w <;> first | contradiction | rfl
  simp only [runSteps,hstep,semStore,Env.map,hx,List.map_cons]
  exact ih _ _ _ r u _ sz h

/-- Stack and local updates are renamings. For a break the bottom `base`
    entries are the caller's stack, and the top `arity` entries are results. -/
inductive Move where
  | localGet (i : Nat)
  | localSet (i : Nat) (tee : Bool)
  | drop
  | pick (i : Nat)
  | swap
  | exit (base arity : Nat)
  | height (n : Nat)
  | need (n : Nat)
  | invalid

def move {α : Type} (a : Move) (e : Env α) : Option (Env α) :=
  match a with
  | .localGet i => e.l[i]?.map fun v => ⟨v :: e.s,e.l⟩
  | .localSet i tee => match e.s with
    | v::xs => if i < e.l.length then some ⟨if tee then e.s else xs,e.l.set i v⟩ else none
    | _ => none
  | .drop => match e.s with | _::xs => some ⟨xs,e.l⟩ | _ => none
  | .pick i => e.s[i]?.map fun v => ⟨v :: e.s,e.l⟩
  | .swap => match e.s with | x::y::xs => some ⟨y::x::xs,e.l⟩ | _ => none
  | .exit b n => if b+n ≤ e.s.length then
      some ⟨e.s.take n ++ e.s.drop (e.s.length - b),e.l⟩ else none
  | .height n => if e.s.length = n then some e else none
  | .need n => if n ≤ e.s.length then some e else none
  | .invalid => none

theorem move_map (a : Move) (e : Env VReg) (r : Words) :
    move a (e.map (read r)) = (move a e).map (·.map (read r)) := by
  rcases e with ⟨xs,l⟩
  cases a <;> simp [move,Env.map,Function.comp_def]
  all_goals
    cases xs with
    | nil => simp <;> split <;> simp_all [Env.map]
    | cons x xs =>
      cases xs <;> simp <;> (repeat' split) <;> simp_all

inductive Plan where
  | prim (a : Prim) (next : Plan)
  | store (w : MemWidth) (off : UInt32) (next : Plan)
  | rename (a : Move) (next : Plan)
  | cond (yes no : Plan)
  | join (label : List Nat) (next : Plan)
  | fail (code : UInt32)
  | ret

def semMove (a : Move) (s : Sem) : Sem := fun e m =>
  match move a e with
  | some x => s x m
  | none => trap 4 m

def finish : Sem := fun e m =>
  match e.s with
  | [x] => .returned x #[m] []
  | _ => trap 4 m

def denote : Plan → Sem
  | .prim a k => semPrim a (denote k)
  | .store w o k => semStore w o (denote k)
  | .rename a k => semMove a (denote k)
  | .cond t f => semIf (denote t) (denote f)
  | .join _ k => denote k
  | .fail c => fun _ => trap c
  | .ret => finish

def test (f : SinterFunc) : Plan → Test
  | .prim a k => testPrim f a (test f k)
  | .store w o k => testStore f w o (test f k)
  | .rename a k => fun e p n => match move a e with
    | some x => test f k x p n
    | none => false
  | .cond t g => testIf f (test f t) (test f g)
  | .join _ k => testJump f (test f k)
  | .fail c => fun _ p n => match n, fetch f p with
    | _+1, some (.trap d) => c == d
    | _, _ => false
  | .ret => fun e p n => match n, e.s, fetch f p with
    | _+1, [x], some (.ret _ y _) => x == y
    | _, _, _ => false

theorem plan_sound (f : SinterFunc) (q : Plan) : Sound f (test f q) (denote q) := by
  induction q with
  | prim a k ih => exact prim_sound a ih
  | store w o k ih => exact store_sound w o ih
  | cond t g ht hg => exact cond_sound ht hg
  | join label k ih => exact jump_sound ih
  | rename a k ih =>
    intro e p n r u m sz h
    simp only [test] at h
    split at h <;> try contradiction
    rename_i x hx
    simp only [denote, semMove, move_map, hx, Option.map_some]
    exact ih x p n r u m sz h
  | fail c =>
    intro e p n r u m sz h
    simp only [test] at h
    split at h <;> try contradiction
    rename_i n d hs
    obtain rfl := beq_iff_eq.mp h
    obtain ⟨hb,hg⟩ := fetched hs
    simp only [runSteps, stepState, state, single, UInt16.toNat_zero,
      List.getElem_toArray, List.getElem_cons_zero, hb, hg, ↓reduceDIte]
    rfl
  | ret =>
    intro e p n r u m sz h
    simp only [test] at h
    split at h <;> try contradiction
    rename_i n x ty y t hx hs
    obtain rfl := beq_iff_eq.mp h
    obtain ⟨hb,hg⟩ := fetched hs
    simp only [runSteps, stepState, state, single, UInt16.toNat_zero,
      List.getElem_toArray, List.getElem_cons_zero, hb, hg, ↓reduceDIte,
      denote,finish,Env.map,hx,List.map_cons,List.map_nil]
    rfl

#trjitt_verify_axioms size_put
#trjitt_verify_axioms read_put
#trjitt_verify_axioms read_others
#trjitt_verify_axioms size_bind
#trjitt_verify_axioms bind_skip
#trjitt_verify_axioms bind_reads
#trjitt_verify_axioms fetched
#trjitt_verify_axioms get_map
#trjitt_verify_axioms prim_step
#trjitt_verify_axioms prim_sound
#trjitt_verify_axioms edge_sound
#trjitt_verify_axioms jump_sound
#trjitt_verify_axioms cond_sound
#trjitt_verify_axioms store_sound
#trjitt_verify_axioms move_map
#trjitt_verify_axioms plan_sound

/-! ## Structured source and lowering -/

inductive Atom where
  | i64Const (v : UInt64)
  | i32Const (v : UInt32)
  | localGet (i : Nat)
  | localSet (i : Nat)
  | localTee (i : Nat)
  | drop
  | intBin (op : AluOp)
  | cmp (is64 : Bool) (cc : CmpCond)
  | select
  | memLoad (is32 : Bool) (w : MemWidth) (z : Bool) (off : UInt32)
  | memStore (w : MemWidth) (off : UInt32)

inductive Code where
  | done
  | instr (a : Atom) (rest : Code)
  | block (arity : Nat) (body rest : Code)
  | ifElse (arity : Nat) (yes no rest : Code)
  | br (depth : Nat)
  | brIf (depth : Nat) (rest : Code)

def input : Atom → Nat
  | .localGet _ | .i64Const _ | .i32Const _ => 0
  | .select => 3
  | .intBin _ | .cmp .. | .memStore .. => 2
  | _ => 1

def output : Atom → Nat
  | .localSet _ | .drop | .memStore .. => 0
  | _ => 1

def low (x : UInt64) := x &&& 0xffffffff

def evalAtom (a : Atom) (k : Sem) : Sem := fun e m =>
  match a with
  | .localGet i => semMove (.localGet i) k e m
  | .localSet i => semMove (.localSet i false) k e m
  | .localTee i => semMove (.localSet i true) k e m
  | .drop => semMove .drop k e m
  | .i64Const v => k ⟨v::e.s,e.l⟩ m
  | .i32Const v => k ⟨v.toUInt64::e.s,e.l⟩ m
  | .intBin op => match e.s with
    | b::x::xs => match evalAlu op x b with
      | some v => k ⟨v::xs,e.l⟩ m
      | none => trap 1 m
    | _ => trap 4 m
  | .cmp is64 cc => match e.s with
    | b::x::xs => k ⟨evalCmp cc (!is64) x b :: xs,e.l⟩ m
    | _ => trap 4 m
  | .select => match e.s with
    | c::y::x::xs => k ⟨(if low c != 0 then x else y)::xs,e.l⟩ m
    | _ => trap 4 m
  | .memLoad is32 w z off => match e.s with
    | i::xs =>
      if (low i).toNat + off.toNat + w.bytes > m.byteLen.toNat then trap 0x10 m
      else
        let x := m.readMasked w z (low i) off
        k ⟨(if is32 then low x else x)::xs,e.l⟩ m
    | _ => trap 4 m
  | .memStore w off => match e.s with
    | v::i::xs =>
      if (low i).toNat + off.toNat + w.bytes > m.byteLen.toNat then trap 0x10 m
      else k ⟨xs,e.l⟩ (m.writeMasked w (low i) off v)
    | _ => trap 4 m

def narrow (k : Plan) : Plan := .prim (.const 0) (.prim (.bin .zext32) k)

def guarded (w : MemWidth) (off : UInt32) (k : Plan) : Plan :=
  narrow (.rename (.pick 0) (.prim (.const (off.toNat + w.bytes).toUInt64)
    (.prim (.bin .add64) (.prim .len (.prim (.cmp false .ugt) (.cond (.fail 0x10) k))))))

def lowerAtom (a : Atom) (k : Plan) : Plan :=
  match a with
  | .i64Const v => .prim (.const v) k
  | .i32Const v => .prim (.const v.toUInt64) k
  | .localGet i => .rename (.localGet i) k
  | .localSet i => .rename (.localSet i false) k
  | .localTee i => .rename (.localSet i true) k
  | .drop => .rename .drop k
  | .intBin op => .prim (.bin op) k
  | .cmp is64 cc => .prim (.cmp (!is64) cc) k
  | .select => narrow (.prim .select k)
  | .memLoad is32 w z off => guarded w off (.prim (.load w z off) (if is32 then narrow k else k))
  | .memStore w off => .rename .swap (guarded w off (.rename .swap (.store w off k)))

theorem end_offset (x : UInt64) (off : UInt32) (w : MemWidth) :
    (low x + (off.toNat + w.bytes).toUInt64).toNat = (low x).toNat + off.toNat + w.bytes := by
  have hx : (low x).toNat ≤ 4294967295 := by
    unfold low
    rw [UInt64.toNat_and]
    exact Nat.and_le_right
  have hw := w.bytes_le_16
  have ho := off.toNat_lt
  rw [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem cmp_oob (m : ArenaView) (i : UInt64) (w : MemWidth) (off : UInt32) :
    (evalCmp .ugt false (low i + (off.toNat + w.bytes).toUInt64) m.byteLen != 0) = true ↔
      (low i).toNat + off.toNat + w.bytes > m.byteLen.toNat := by
  simp only [evalCmp, Bool.false_eq_true, ↓reduceIte, ne_eq, bne_iff_ne, UInt64.lt_iff_toNat_lt, end_offset, gt_iff_lt]
  split <;> simp_all

theorem narrow_sound (k : Plan) (x : UInt64) (xs l : List UInt64) (m : ArenaView) :
    denote (narrow k) ⟨x::xs,l⟩ m = denote k ⟨low x::xs,l⟩ m := rfl

theorem guarded_sound (w : MemWidth) (off : UInt32) (k : Plan) (i : UInt64)
    (xs l : List UInt64) (m : ArenaView) :
    denote (guarded w off k) ⟨i::xs,l⟩ m =
    if (low i).toNat + off.toNat + w.bytes > m.byteLen.toNat then trap 0x10 m
    else denote k ⟨low i::xs,l⟩ m := by
  change (if evalCmp .ugt false (low i + (off.toNat + w.bytes).toUInt64) m.byteLen != 0
    then (fun _ => trap 0x10) else denote k) ⟨low i::xs,l⟩ m = _
  simp only [cmp_oob]
  split <;> rfl

theorem atom_sound (a : Atom) (k : Plan) (e : Env UInt64) (m : ArenaView)
    (ok : input a ≤ e.s.length) :
    denote (lowerAtom a k) e m = evalAtom a (denote k) e m := by
  rcases e with ⟨xs,l⟩
  cases a <;> try rfl
  case intBin op =>
    match xs with
    | [] | [_] => simp [input] at ok
    | b::x::xs =>
      simp only [lowerAtom,denote,semPrim,compute,evalAtom,List.getElem?_cons_succ,
        List.getElem?_cons_zero,Option.getD_some]
      cases evalAlu op x b <;> rfl
  case cmp b cc =>
    match xs with
    | [] | [_] => simp [input] at ok
    | _::_::_ => rfl
  case select =>
    match xs with
    | [] | [_] | [_,_] => simp [input] at ok
    | _::_::_::_ => rfl
  case memLoad is32 w z off =>
    cases xs with
    | nil => simp [input] at ok
    | cons i xs =>
      rw [lowerAtom, guarded_sound, evalAtom]
      dsimp only
      cases is32 <;> split <;> rfl
  case memStore w off =>
    match xs with
    | [] | [_] => simp [input] at ok
    | v::i::xs =>
      change denote (guarded w off (.rename .swap (.store w off k))) ⟨i::v::xs,l⟩ m = _
      rw [guarded_sound, evalAtom]
      dsimp only
      split <;> rfl

/-- A label takes the branch depth and the innermost accessible stack floor.
    Branches can discard intermediate values but cannot pop across that floor. -/
abbrev Labels (α : Type) := Nat → Nat → α

def extend {α : Type} (ls : Labels α) (here : Nat → α) : Labels α
  | 0 => here
  | d+1 => ls d

def semCond (yes no : Sem) : Sem := fun e m =>
  match e.s with
  | c::xs => (if low c != 0 then yes else no) ⟨xs,e.l⟩ m
  | [] => trap 4 m

def semExit (b n : Nat) (k : Sem) (floor : Nat) :=
  semMove (.need (floor+n)) (semMove (.exit b n) k)

/-- Direct continuation semantics. A normal end must leave exactly the
    specified results. A branch uses the continuation of its target. -/
def evalCode : Code → Nat → Nat → Labels Sem → Sem → Sem
  | .done, _, _, _, k => k
  | .instr a q, b, h, ls, k =>
    semMove (.need (b + input a)) (evalAtom a (evalCode q b (h - input a + output a) ls k))
  | .block n body q, b, h, ls, k =>
    let after := evalCode q b (h+n) ls k
    evalCode body h h (extend ls (semExit h n after)) (semMove (.height (h+n)) after)
  | .ifElse n t g q, b, h, ls, k =>
    let z := h-1
    let after := evalCode q b (z+n) ls k
    let inside := extend ls (semExit z n after)
    let done := semMove (.height (z+n)) after
    semMove (.need (b+1)) (semCond (evalCode t z z inside done) (evalCode g z z inside done))
  | .br d, b, _, ls, _ => ls d b
  | .brIf d q, b, h, ls, k =>
    semMove (.need (b+1)) (semCond (ls d b) (evalCode q b (h-1) ls k))

def planExit (b n : Nat) (k : Plan) (floor : Nat) : Plan :=
  .rename (.need (floor+n)) (.rename (.exit b n) k)

/-- Paths identify join blocks. Only the assembler uses these names for
    sharing. The validator follows the actual edges in the packed function. -/
def lower : Code → List Nat → Nat → Nat → Labels Plan → Plan → Plan
  | .done, _, _, _, _, k => k
  | .instr a q, path, b, h, ls, k =>
    .rename (.need (b + input a)) (lowerAtom a (lower q path b (h - input a + output a) ls k))
  | .block n body q, path, b, h, ls, k =>
    let after := Plan.join path (lower q (0::path) b (h+n) ls k)
    lower body (1::path) h h (extend ls (planExit h n after)) (.rename (.height (h+n)) after)
  | .ifElse n t g q, path, b, h, ls, k =>
    let z := h-1
    let after := Plan.join path (lower q (0::path) b (z+n) ls k)
    let inside := extend ls (planExit z n after)
    let done := Plan.rename (.height (z+n)) after
    .rename (.need (b+1)) (narrow (.cond (lower t (1::path) z z inside done)
      (lower g (2::path) z z inside done)))
  | .br d, _, b, _, ls, _ => ls d b
  | .brIf d q, path, b, h, ls, k =>
    .rename (.need (b+1)) (narrow (.cond (ls d b) (lower q path b (h-1) ls k)))

private theorem test_cond (b : Nat) (t g : Plan) :
    denote (.rename (.need (b+1)) (narrow (.cond t g))) =
    semMove (.need (b+1)) (semCond (denote t) (denote g)) := by
  funext e m
  rcases e with ⟨xs,l⟩
  by_cases h : b+1 ≤ xs.length <;> simp only [denote,semMove,move,h,↓reduceIte]
  cases xs with
  | nil => simp at h
  | cons => rfl

def interp (ls : Labels Plan) : Labels Sem := fun d b => denote (ls d b)

private theorem interp_extend (ls : Labels Plan) (b n : Nat) (k : Plan) :
    interp (extend ls (planExit b n k)) = extend (interp ls) (semExit b n (denote k)) := by
  funext d a
  cases d <;> rfl

theorem lower_sound (q : Code) (path : List Nat) (b h : Nat) (ls : Labels Plan) (k : Plan) :
    denote (lower q path b h ls k) = evalCode q b h (interp ls) (denote k) := by
  induction q generalizing path b h ls k with
  | done | br => rfl
  | instr a q ih =>
    funext e m
    by_cases hn : b + input a ≤ e.s.length <;>
      simp only [lower,evalCode,denote,semMove,move,hn,↓reduceIte]
    rw [atom_sound _ _ _ _ (by omega), ih]
  | block n body q ib iq =>
    simp only [lower,evalCode,ib,interp_extend,denote,iq]
  | ifElse n t g q it ig iq =>
    simp only [lower,evalCode,test_cond,it,ig,interp_extend,denote,iq]
  | brIf d q ih =>
    simp only [lower,evalCode,test_cond,ih,interp]

#trjitt_verify_axioms end_offset
#trjitt_verify_axioms cmp_oob
#trjitt_verify_axioms narrow_sound
#trjitt_verify_axioms guarded_sound
#trjitt_verify_axioms atom_sound
#trjitt_verify_axioms test_cond
#trjitt_verify_axioms interp_extend
#trjitt_verify_axioms lower_sound

def rootLabels : Labels Plan
  | 0 => planExit 0 1 .ret
  | _+1 => fun _ => .rename .invalid .ret

def plan (q : Code) := lower q [] 0 0 rootLabels .ret

def evalStructured (q : Code) (args : List UInt64) (mem : ArenaView) : StepOutcome :=
  evalCode q 0 0 (extend (fun _ _ _ => trap 4) (semExit 0 1 finish)) finish ⟨[],args⟩ mem

theorem root_sound (q : Code) (args : List UInt64) (m : ArenaView) :
    denote (plan q) ⟨[],args⟩ m = evalStructured q args m := by
  have hh : interp rootLabels = extend (fun _ _ _ => trap 4) (semExit 0 1 finish) := by
    funext d b
    cases d <;> rfl
  rw [plan,lower_sound,hh]
  rfl

#trjitt_verify_axioms root_sound

/-! ## From a checked packed function to the module entry point -/

def accepts (q : Code) (arity : Nat) (f : SinterFunc) : Bool :=
  if hb : 0 < f.blocks.size then
    let b := f.blocks[0]
    match f.getArgs b.paramsOff b.paramsCnt with
    | some xs =>
      xs.length == arity && decide xs.Nodup && xs.all (·.toNat < f.numRegs.toNat) &&
        test f (plan q) ⟨[],xs⟩ ⟨0,b.startOp⟩ f.numOps.toNat
    | none => false
  else false

theorem accepts_sound (q : Code) (f : SinterFunc) (args : List UInt64) (m : ArenaView)
    (h : accepts q args.length f = true) :
    evalModule f.numOps.toNat (single f) args #[m] = some (evalStructured q args m) := by
  unfold accepts at h
  split at h <;> try contradiction
  rename_i hb
  dsimp only at h
  split at h <;> try contradiction
  rename_i xs hx
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨len, nd⟩, valid⟩, cert⟩ := h
  let r := Array.replicate f.numRegs.toNat (0 : UInt64)
  have reads := bind_reads r xs args (by simpa [r] using valid) nd len
  have go := plan_sound f (plan q) _ _ _ (bindArgs r xs args) #[] m (by simp [r]) cert
  simp only [Env.map, List.map_nil, reads, root_sound] at go
  simp only [evalModule, single, UInt16.toNat_zero, List.getElem_toArray,
    List.getElem_cons_zero, hb, ↓reduceDIte, hx, len, beq_self_eq_true, ↓reduceIte]
  exact go

#trjitt_verify_axioms accepts_sound

/-! ## Assembly

Finish successors first. Consing the predecessor onto the list then gives
a forward-only layout, including the case where both arms use the same
join. Block references count from the end until the final packing pass. -/

private structure Body where
  paramsOff : UInt16
  paramsCnt : UInt8
  tokParam : VReg
  rev : List SinterSlot := []

private structure Asm where
  types : List ValTy := []
  args : List VReg := []
  blocks : List Body := []
  joins : List (List Nat × UInt16) := []

private def beginBlock (a : Asm) (ns nl : Nat) : Body × Env VReg × Asm :=
  let n := ns + nl
  let ps := (List.range n).map fun i => (a.types.length + i).toUInt16
  let tok := (a.types.length + n).toUInt16
  (⟨a.args.length.toUInt16, n.toUInt8, tok, []⟩, ⟨ps.take ns, ps.drop ns⟩,
    { a with args := a.args ++ ps, types := a.types ++ List.replicate n .i64 ++ [.tok] })

private def closeBlock (a : Asm) (b : Body) (term : SinterSlot) : UInt16 × Asm :=
  (a.blocks.length.toUInt16, { a with blocks := {b with rev := term :: b.rev} :: a.blocks })

private def emit : Plan → Body → Env VReg → VReg → Asm → Option (UInt16 × Asm)
  | .prim op k, b, e, t, a =>
    let d := a.types.length.toUInt16
    emit k {b with rev := inst op d t e.s :: b.rev} ⟨d::e.s.drop (pops op),e.l⟩ t
      {a with types := a.types ++ [.i64]}
  | .store w off k, b, e, t, a =>
    match e.s with
    | v::i::xs =>
      let t' := a.types.length.toUInt16
      emit k {b with rev := .sliceStore w t' 0 i v t off :: b.rev} ⟨xs,e.l⟩ t'
        {a with types := a.types ++ [.tok]}
    | _ => none
  | .rename op k, b, e, t, a => (move op e).bind fun e' => emit k b e' t a
  | .cond yes no, b, e, t, a => do
    let i::xs := e.s | none
    let off := a.args.length.toUInt16
    let args := xs ++ e.l
    let cnt := args.length.toUInt8
    let (byes,ey,a₁) := beginBlock {a with args := a.args ++ args} xs.length e.l.length
    let (y,a₂) ← emit yes byes ey byes.tokParam a₁
    let (bno,en,a₃) := beginBlock a₂ xs.length e.l.length
    let (n,a₄) ← emit no bno en bno.tokParam a₃
    return closeBlock a₄ b (.brCond i y off cnt n off cnt t)
  | .join label k, b, e, t, a => do
    let off := a.args.length.toUInt16
    let cnt := e.flat.length.toUInt8
    let a' := {a with args := a.args ++ e.flat}
    match a.joins.lookup label with
    | some j => return closeBlock a' b (.br j off cnt t)
    | none =>
      let (bj,ej,a₁) := beginBlock a' e.s.length e.l.length
      let (j,a₂) ← emit k bj ej bj.tokParam a₁
      return closeBlock {a₂ with joins := (label,j) :: a₂.joins} b (.br j off cnt t)
  | .fail c, b, _, _, a => some (closeBlock a b (.trap c))
  | .ret, b, e, t, a =>
    match e.s with
    | [v] => some (closeBlock a b (.ret .i64 v t))
    | _ => none

private def resolve (last : UInt16) : SinterSlot → SinterSlot
  | .br j o c t => .br (last-j) o c t
  | .brCond i y o c n p d t => .brCond i (last-y) o c (last-n) p d t
  | s => s

def assemble (q : Code) (arity : Nat) : Option SinterFunc := do
  if arity ≥ 256 then none else
  let (b,e,a) := beginBlock {} 0 arity
  let (last,out) ← emit (plan q) b e b.tokParam a
  if out.types.length ≥ 65536 || out.args.length ≥ 65536 || out.blocks.length > 65536 then none else
  let (blocks, slots) := out.blocks.foldl (init := (([] : List SinterBlock), ([] : List SinterSlot)))
    fun (bs,ops) blk =>
      let ops' := ops ++ blk.rev.reverse.map (resolve last)
      let header : SinterBlock := {
        startOp := ops.length.toUInt32, endOp := ops'.length.toUInt32,
        paramsOff := blk.paramsOff, paramsCnt := blk.paramsCnt, tokParam := blk.tokParam }
      (bs ++ [header], ops')
  return SinterFunc.ofSlots "structured" arity.toUInt8 .i64 out.types.toArray blocks.toArray
    slots.toArray out.args.toArray

/-- All locals are supplied as entry arguments. The checked execution
    budget is the emitted slot count, including both arms of every branch. -/
def compileStructuredWasm (q : Code) (arity : Nat) : Option SinterFunc := do
  let f ← assemble q arity
  if accepts q arity f && checkModuleWf (single f) then some f else none

theorem structuredWasm_to_machSsa_eval_sound (q : Code) (f : SinterFunc)
    (args : List UInt64) (m : ArenaView) (h : compileStructuredWasm q args.length = some f) :
    checkModuleWf (single f) = true ∧
    evalModule f.numOps.toNat (single f) args #[m] = some (evalStructured q args m) := by
  unfold compileStructuredWasm at h
  cases he : assemble q args.length <;> simp [he] at h
  obtain ⟨⟨ok,wf⟩,rfl⟩ := h
  exact ⟨wf, accepts_sound _ _ _ _ ok⟩

#trjitt_verify_axioms structuredWasm_to_machSsa_eval_sound

/-- Break with x when the low word of y is nonzero. Otherwise increment
    the word at x by one or two and return the new value. -/
def diamond : Code :=
  let update := Code.instr (.intBin .add64) <| .instr (.localTee 1) <|
    .instr (.memStore .w64 0) <| .instr (.localGet 1) .done
  let choose := Code.ifElse 1 (.instr (.i64Const 1) .done) (.instr (.i64Const 2) .done) update
  let load := Code.instr (.localGet 0) <| .instr (.localGet 0) <|
    .instr (.memLoad false .w64 true 0) <| .instr (.localGet 0) choose
  .block 1 (.instr (.localGet 0) <| .instr (.localGet 1) <| .brIf 0 (.instr .drop load)) .done

set_option maxRecDepth 65536 in
theorem diamond_compiles : (compileStructuredWasm diamond 2).isSome = true := by decide +kernel

def diamondFn := (compileStructuredWasm diamond 2).get diamond_compiles

theorem diamond_universal (x y : UInt64) (m : ArenaView) :
    evalModule diamondFn.numOps.toNat (single diamondFn) [x,y] #[m] =
      some (evalStructured diamond [x,y] m) :=
  (structuredWasm_to_machSsa_eval_sound diamond diamondFn [x,y] m
    (Option.some_get diamond_compiles).symm).2

/-- `#tooth`: one missing result at fallthrough, or a branch reaching
    below the current block's stack floor, invalidates the whole program. -/
theorem tooth_stack_arity :
    compileStructuredWasm (.block 1 .done (.instr (.i64Const 5) .done)) 0 = none ∧
    compileStructuredWasm (.instr (.i64Const 5) (.block 0 (.br 1) .done)) 0 = none :=
  ⟨rfl,rfl⟩

theorem tooth_oob (m : ArenaView) (h : m.byteLen = 8) :
    evalModule diamondFn.numOps.toNat (single diamondFn) [1,0] #[m] = some (trap 0x10 m) := by
  rw [diamond_universal]
  rcases m with ⟨base,mask,len,bytes⟩
  change len = 8 at h
  subst len
  rfl

theorem diamond_early_exit (x : UInt64) (m : ArenaView) :
    evalModule diamondFn.numOps.toNat (single diamondFn) [x,1] #[m] = some (.returned x #[m] []) := by
  rw [diamond_universal]
  rfl

theorem diamond_update (m : ArenaView) (h : m.byteLen = 8) :
    let v := m.readMasked .w64 true 0 0 + 2
    evalModule diamondFn.numOps.toNat (single diamondFn) [0,0] #[m] =
      some (.returned v #[m.writeMasked .w64 0 0 v] []) := by
  rw [diamond_universal]
  rcases m with ⟨base,mask,len,bytes⟩
  change len = 8 at h
  subst len
  rfl

#trjitt_verify_axioms diamond_compiles
#trjitt_verify_axioms diamond_universal
#trjitt_verify_axioms tooth_stack_arity
#trjitt_verify_axioms tooth_oob
#trjitt_verify_axioms diamond_early_exit
#trjitt_verify_axioms diamond_update

end Cfg
end Sinter.Frontend.Wasm
