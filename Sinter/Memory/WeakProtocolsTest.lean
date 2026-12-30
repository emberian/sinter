-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Memory.WeakRuntimeProofs

/-! # Kernel-checked execution tables

Two linear extensions bound hb from above. Neither needs to order all
communication. In particular the first table has a cycle in po ∪ rf ∪ fr.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
namespace Sinter.Memory.Protocol.Tests
open ChaseLev

variable {E : Type} {g : Graph E}

def Both (i j : E → Nat) (x y : E) := i x < i y ∧ j x < j y

/-- Small certificates for litmus tests with at most one full fence. -/
def Valid (g : Graph E) (i j : E → Nat) :=
  (∀ x y, (g.ev x).tid = (g.ev y).tid → (g.ev x).pc = (g.ev y).pc → x = y) ∧
  (∀ x y, (g.ev x).kind.write = true → (g.ev y).kind.write = true →
    (g.ev x).loc = (g.ev y).loc → (g.ev x).ver = (g.ev y).ver → x = y) ∧
  (∀ r, (g.ev r).kind.read = true →
    (g.ev (g.src r)).kind.write = true ∧ (g.ev (g.src r)).loc = (g.ev r).loc ∧
    (g.ev (g.src r)).val = (g.ev r).val ∧ (g.ev (g.src r)).ver = (g.ev r).ver) ∧
  (∀ r w, g.rmw r w → g.po r w ∧ (g.ev r).kind.read = true ∧
    (g.ev w).kind.write = true ∧ (g.ev r).loc = (g.ev w).loc ∧
    (g.ev w).ver = (g.ev r).ver + 1) ∧
  (∀ r w, g.rmw r w → (g.ev w).pc = (g.ev r).pc + 1) ∧
  (∀ x y, g.po x y ∨ g.sw x y → Both i j x y) ∧
  (∀ x y, Both i j x y → (g.ev x).loc = (g.ev y).loc → g.pos x ≤ g.pos y) ∧
  (∀ x y, (g.ev x).kind = .sc → (g.ev y).kind = .sc → i x = i y → x = y) ∧
  ((∀ x y, (g.ev x).kind = .sc → (g.ev y).kind = .sc → x = y) ∨
    (∀ x y, g.eco x y → i x < i y)) ∧
  (∀ x y, g.eco x y → (g.ev x).loc = (g.ev y).loc ∧ g.pos x < g.pos y)

variable {i j : E → Nat}

theorem Valid.bound (h : Valid g i j) {x y : E} (p : g.hb x y) : Both i j x y := by
  induction p with
  | one l => exact h.2.2.2.2.2.1 _ _ l
  | join _ _ s t => exact ⟨Nat.lt_trans s.1 t.1,Nat.lt_trans s.2 t.2⟩

theorem Valid.weak (h : Valid g i j) : WeakExec g := by
  have bound := @h.bound
  obtain ⟨pc,ver,src,pair,adj,_,loc,inj,single,eco⟩ := h
  refine ⟨pc,ver,src,pair,adj,fun x p => Nat.lt_irrefl _ (bound p).1,
    fun x y p => loc x y (bound p),i,inj,?_⟩
  intro x y l r edge
  rcases single with single | total
  case inr =>
    rcases edge with p | ⟨u,v,p,e,q⟩
    · exact (bound p).1
    exact Nat.lt_trans (bound p).1 (Nat.lt_trans (total u v e) (bound q).1)
  cases single x y l r
  rcases edge with p | ⟨u,v,p,e,q⟩
  · exact (bound p).1
  obtain ⟨same,lt⟩ := eco u v e
  have le := loc v u (bound (q.trans p)) same.symm
  omega

/-- A sufficient ordered-before certificate for the two concrete ARM
tests. Order even internal communication, all dependencies out of reads,
and both sides of releases. The only full barrier is the one in message.
There are no store barriers or other explicit dependencies in these tests. -/
def ArmOrder (g : Graph E) (o : E → Nat) :=
  (∀ x y, g.rf x y ∨ g.co x y ∨ g.fr x y ∨ g.rmw x y → o x < o y) ∧
  (∀ x y, g.po x y → ((g.ev x).kind.read = true ∨ (g.ev x).kind = .rel ∨
    (g.ev y).kind = .rel) → o x < o y) ∧
  (∀ f, (g.ev f).kind = .sc → ∀ x y, g.po x f → g.po f y → o x < o y)

theorem ArmOrder.native (h : ArmOrder g i) : NativeOrder g i := by
  refine ⟨fun x f y before sc => h.2.2 f sc x y before,?_,?_,?_⟩
  · intro x y acq po
    exact h.2.1 x y po (.inl (by rw [acq]; rfl))
  · exact fun x y fr _ => h.1 x y (.inr (.inr (.inl fr)))
  · exact fun _ w x _ _ rf _ => h.1 w x (.inl rf)

structure Row where
  op : Kind
  addr : Loc
  val : Nat
  tid : Nat
  ver : Nat
  src : Nat := 0
  paired : Bool := false

instance : Inhabited Row := ⟨⟨.api,.control,0,0,0,0,false⟩⟩

def row (op : Kind) (addr : Loc) (val tid ver : Nat) (src := 0) (paired := false) : Row :=
  ⟨op,addr,val,tid,ver,src,paired⟩

def graph {n : Nat} (rows : List Row) : Graph (Fin (n+1)) where
  ev x := let e := rows[x.val]!; ⟨e.op,e.addr,e.val,e.tid,x.val,e.ver⟩
  src x := Fin.ofNat _ rows[x.val]!.src
  mate x := if rows[x.val]!.paired then some (Fin.ofNat _ (x.val+1)) else none

macro "check_table" : tactic =>
  `(tactic| (unfold Valid Both Graph.rmw Graph.sw Graph.eco Graph.rf Graph.fr Graph.co Graph.po; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel))

macro "check_arm" : tactic =>
  `(tactic| (unfold ArmOrder Graph.rf Graph.fr Graph.co Graph.rmw Graph.po <;> decide +kernel))

/-- Two puts, a take, then two thieves. The decrement at 11 can remain
buffered until both thieves have read 3. At the second steal the logical
top is 2, although the owner observed 1. -/
def race (full : Bool) : Graph (Fin 30) := graph [
  row .wr .top 1 0 0, row .wr .bottom 1 0 0,
  row .plainW (.field 40 0) 99 0 1, row .acq .top 1 0 0 0,
  row .wr (.buf 1) 40 0 1, row .rel .bottom 2 0 1,
  row .plainW (.field 48 0) 88 0 1, row .acq .top 1 0 0 0,
  row .wr (.buf 0) 48 0 1, row .rel .bottom 3 0 2,
  row .rd .bottom 3 0 2 9, row .wr .bottom 2 0 3,
  row (if full then .sc else .api) .control 0 0 0,
  row .rd .top 1 0 0 0, row .rd (.buf 0) 48 0 1 8,
  row .acq .top 1 1 0 0, row .dep .control 0 1 0,
  row .acq .bottom 3 1 2 9, row .rd (.buf 1) 40 1 1 4,
  row .acq .top 1 1 0 0 true, row .rel .top 2 1 1,
  row .plainR (.field 40 0) 99 1 1 2,
  row .acq .top 2 2 1 20, row .dep .control 0 2 0,
  row .acq .bottom 3 2 2 9, row .rd (.buf 0) 48 2 1 8,
  row .acq .top 2 2 1 20 true, row .rel .top 3 2 2,
  row .plainR (.field 48 0) 88 2 1 6, row .plainR (.field 48 0) 88 0 1 6]

def delayed (x : Fin 30) : Nat := if (10 ≤ x.val ∧ x.val ≤ 14) ∨ x.val = 29 then x.val + 32 else x.val

private theorem race_valid (full : Bool) : WeakExec (race full) := by
  apply Valid.weak (i := Fin.val) (j := delayed)
  cases full <;> check_table

def drainLate (x : Fin 30) : Nat := if x.val = 11 then 32 else x.val

private theorem buffered : ArmOrder (race false) drainLate := by check_arm

macro "shape" : tactic =>
  `(tactic| (repeat' first | rfl | decide +kernel | constructor!))

private theorem race_steals (full : Bool) :
    Steal (race full) 2 1 15 16 17 18 19 20 ∧
    Steal (race full) 2 2 22 23 24 25 26 27 := by
  cases full <;> shape

private theorem take_race (full : Bool) : Fast (race full) 2 full 2 11 13 14 := by
  refine ⟨⟨⟨?_,10,?_⟩,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals cases full
  all_goals try exact fun e => by contradiction
  all_goals try exact fun _ => ⟨12, by shape⟩
  all_goals shape

def isBuf : Loc → Bool
  | .buf _ => true
  | _ => false

/-- Both variants have exactly the same owner history up to the
decrement, including both pushes and all top increments. -/
private theorem raceDeque (full : Bool) : Deque (race full) 2 := by
  let g := race full
  have start : History g 2 1 := .start (by shape) rfl
  have a : Put g 2 .rel 1 40 3 4 5 := by shape
  have b : Put g 2 .rel 2 48 7 8 9 := by shape
  have h : History g 2 5 := .push start a (by shape) rfl
  have j : History g 2 9 := .push h b (by shape) rfl
  refine ⟨by decide,?_,?_,?_,?_⟩
  · cases full <;> decide +kernel
  · intro x wr loc
    have all : ∀ z, (g.ev z).kind.write = true → (g.ev z).loc = .top →
        z = 0 ∨ z = 20 ∨ z = 27 := by unfold g; cases full <;> decide +kernel
    rcases all x wr loc with rfl | rfl | rfl
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨19,1,(race_steals full).1.cas⟩
    · exact .inr ⟨26,2,(race_steals full).2.cas⟩
  · intro x wr loc
    have all : ∀ z, (g.ev z).kind.write = true → (g.ev z).loc = .bottom →
        z = 1 ∨ z = 5 ∨ z = 9 ∨ z = 11 := by unfold g; cases full <;> decide +kernel
    rcases all x wr loc with rfl | rfl | rfl | rfl
    · exact .inl start
    · exact .inl h
    · exact .inl j
    · exact .inr ⟨9,j,rfl,rfl⟩
  · intro s i wr loc
    have all : ∀ z, (g.ev z).kind.write = true → isBuf (g.ev z).loc = true →
        z = 4 ∨ z = 8 := by unfold g; cases full <;> decide +kernel
    rcases all s wr (by change isBuf ((race full).ev s).loc = true; rw [loc]; rfl) with rfl | rfl
    · exact .inr ⟨1,3,5,start,by shape,rfl,a⟩
    · exact .inr ⟨5,7,9,h,by shape,rfl,b⟩

/-- #tooth Removing the owner's full fence admits a double claim,
including successful CAS and the same actual slot source. -/
theorem tooth_store_buffer :
    let g := race false
    WeakExec g ∧ Deque g 2 ∧ NativeOrder g drainLate ∧ Fast g 2 false 2 11 13 14 ∧
    Steal g 2 1 15 16 17 18 19 20 ∧ Steal g 2 2 22 23 24 25 26 27 ∧
    g.src 14 = g.src 25 ∧ (g.ev 13).val < (g.ev 22).val ∧
    (g.ev 11).val = (g.ev 22).val :=
  ⟨race_valid _,raceDeque _,buffered.native,take_race _,(race_steals _).1,(race_steals _).2,rfl,by decide,rfl⟩

/-- #tooth A lone owner fence does not suffice in the common fragment.
This execution is excluded by the additional native ordering rules. -/
theorem tooth_acquire_only :
    WeakExec (race true) ∧ Deque (race true) 2 ∧ Fast (race true) 2 true 2 11 13 14 ∧
    Steal (race true) 2 2 22 23 24 25 26 27 ∧ (race true).src 14 = (race true).src 25 :=
  ⟨race_valid _,raceDeque _,take_race _,(race_steals _).2,rfl⟩

theorem lone_fence_not_native (o : Fin 30 → Nat) : ¬NativeOrder (race true) o :=
  fun hw => fast_steal (race_valid _) (raceDeque _) (take_race _) (race_steals _).2 (.inr ⟨o,hw⟩) rfl

/-- A pointer can be visible even while the first payload write is still
unobserved. Both tables have a full thief fence. -/
def message (safe : Bool) : Graph (Fin 14) := graph [
  row .wr .top 1 0 0, row .wr .bottom 1 0 0,
  row .plainW (.field 40 0) 0 3 0, row .plainW (.field 40 0) 99 0 1,
  row .acq .top 1 0 0 0, row .wr (.buf 1) 40 0 1,
  row (if safe then .rel else .wr) .bottom 2 0 1,
  row .acq .top 1 1 0 0, row .sc .control 0 1 0,
  row .acq .bottom 2 1 1 6, row .rd (.buf 1) 40 1 1 5,
  row .acq .top 1 1 0 0 true, row .rel .top 2 1 1,
  row .plainR (.field 40 0) (if safe then 99 else 0) 1 (if safe then 1 else 0) (if safe then 3 else 2)]

def lateInit (x : Fin 14) := if 3 ≤ x.val ∧ x.val ≤ 6 then x.val + 20 else x.val

theorem tooth_arm_order :
    ArmOrder (race false) drainLate ∧ ArmOrder (message false)
      (fun x => if x.val = 3 then 20 else x.val) :=
  ⟨buffered,by check_arm⟩

private theorem bad_message : Valid (message false) Fin.val lateInit := by check_table

/-- #tooth The relaxed publication permits a successful steal followed
by a read from the older write of zero. This is an unordered plain access. -/
theorem tooth_relaxed_put :
    let g := message false
    WeakExec g ∧ (∃ ob, NativeOrder g ob) ∧ Put g 2 .wr 1 40 4 5 6 ∧
    InitPayload g 3 5 40 0 99 ∧ Steal g 2 1 7 8 9 10 11 12 ∧
    g.po 12 13 ∧ g.atOp 13 .plainR (.field 40 0) 0 ∧ g.rf 2 13 ∧ g.co 2 3 ∧ ¬ g.hb 3 13 := by
  refine ⟨bad_message.weak,⟨_,tooth_arm_order.2.native⟩,
    ?_,?_,?_,?_,?_,?_,?_,fun p => ?_⟩
  all_goals try solve | shape
  exact (by decide : ¬lateInit 3 < lateInit 13) (bad_message.bound p).2

private theorem messageDeque : Deque (message true) 2 := by
  let g := message true
  have start : History g 2 1 := .start (by shape) rfl
  have push : Put g 2 .rel 1 40 4 5 6 := by shape
  have history : History g 2 6 := .push start push (by shape) rfl
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro x wr loc
    have all : ∀ z, (g.ev z).kind.write = true → (g.ev z).loc = .top → z = 0 ∨ z = 12 :=
      by unfold g; decide +kernel
    rcases all x wr loc with rfl | rfl
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨11,1,by shape⟩
  · intro x wr loc
    have all : ∀ z, (g.ev z).kind.write = true → (g.ev z).loc = .bottom → z = 1 ∨ z = 6 :=
      by unfold g; decide +kernel
    rcases all x wr loc with rfl | rfl
    · exact .inl start
    · exact .inl history
  · intro s i wr loc
    have all : ∀ z, (g.ev z).kind.write = true → isBuf (g.ev z).loc = true → z = 5 :=
      by unfold g; decide +kernel
    have eq := all s wr (by change isBuf ((message true).ev s).loc = true; rw [loc]; rfl)
    subst s
    exact .inr ⟨1,4,6,start,by shape,rfl,push⟩

theorem initialized_steal :
    let g := message true
    WeakExec g ∧ Deque g 2 ∧ Claim g 2 1 12 5 ∧ g.hb 3 13 ∧ ¬g.co (g.src 13) 3 := by
  let g := message true
  have ok : WeakExec g := by apply Valid.weak (i := Fin.val) (j := Fin.val); unfold g; check_table
  have h : Steal g 2 1 7 8 9 10 11 12 := by shape
  have store : ∀ z, (g.ev z).kind = .wr → (g.ev z).val = (g.ev 10).val → z = 5 :=
    by unfold g; decide +kernel
  refine ⟨ok,messageDeque,.steal h (.inl rfl),?_⟩
  have result := weakChaseLev_payload_initialized ok messageDeque h (.inl rfl)
    (d := 13) (offset := 0) (by shape) (by shape) (by
      intro j a s w put
      have eq := store s put.store.1 put.store.2.2
      subst s; exact ⟨3,99,by shape⟩)
  obtain ⟨x,v,init,hb,fresh⟩ := result
  have all : ∀ z, (g.ev z).kind = .plainW → (g.ev z).tid = (g.ev (g.src 10)).tid → z = 3 :=
    by unfold g; decide +kernel
  have eq := all x init.1.1 init.2.1
  subst x; exact ⟨hb,fresh⟩

/-- A TSO memory order for the buffered execution. All reads in this
particular run see globally visible writes. Only ordinary store-to-load
order can be dropped. The two locked pairs occupy adjacent positions. -/
theorem tooth_tso_order :
    let g := race false
    let o := drainLate
    (∀ x y, o x = o y → x = y) ∧
    (∀ x y, g.rf x y ∨ g.co x y ∨ g.fr x y → o x < o y) ∧
    (∀ x y, g.po x y → (g.ev y).kind ≠ .api → o x < o y ∨
      ((g.ev x).kind = .wr ∧ (g.ev y).kind.read = true)) ∧
    (∀ x y, g.rmw x y → o y = o x + 1) := by
  dsimp only
  unfold Graph.rf Graph.fr Graph.co Graph.po Graph.rmw
  decide +kernel

/-- Reusing a virtual bottom index is legal even with totally ordered
communication. Both non-CAS returns are of *different* publications. -/
def refill : Graph (Fin 24) := graph [
  row .wr .top 1 0 0, row .wr .bottom 1 0 0,
  row .plainW (.field 40 0) 99 0 1, row .acq .top 1 0 0 0,
  row .wr (.buf 1) 40 0 1, row .rel .bottom 2 0 1,
  row .plainW (.field 48 0) 88 0 1, row .acq .top 1 0 0 0,
  row .wr (.buf 0) 48 0 1, row .rel .bottom 3 0 2,
  row .rd .bottom 3 0 2 9, row .wr .bottom 2 0 3, row .sc .control 0 0 0,
  row .rd .top 1 0 0 0, row .rd (.buf 0) 48 0 1 8,
  row .plainW (.field 56 0) 77 0 1, row .acq .top 1 0 0 0,
  row .wr (.buf 0) 56 0 2, row .rel .bottom 3 0 4,
  row .rd .bottom 3 0 4 18, row .wr .bottom 2 0 5, row .sc .control 0 0 0,
  row .rd .top 1 0 0 0, row .rd (.buf 0) 56 0 2 17]

theorem tooth_reused_index :
    WeakExec refill ∧ Deque refill 2 ∧ History refill 2 20 ∧ Claim refill 2 2 11 8 ∧
    Claim refill 2 2 20 17 ∧ (8 : Fin 24) ≠ 17 := by
  have fst : Fast refill 2 true 2 11 13 14 := by
    refine ⟨⟨⟨?_,10,?_⟩,?_,?_,?_,fun _ => ⟨12,?_⟩⟩,?_,?_,?_,?_⟩ <;> shape
  have snd : Fast refill 2 true 2 20 22 23 := by
    refine ⟨⟨⟨?_,19,?_⟩,?_,?_,?_,fun _ => ⟨21,?_⟩⟩,?_,?_,?_,?_⟩ <;> shape
  have h : History refill 2 1 := .start (by shape) rfl
  have h' : History refill 2 5 := .push h (a := 3) (s := 4) (p := 40) (by shape) (by shape) rfl
  have j : History refill 2 9 := .push h' (a := 7) (s := 8) (p := 48) (by shape) (by shape) rfl
  have k : History refill 2 11 := .pop j rfl fst rfl
  have l : History refill 2 18 := .push k (a := 16) (s := 17) (p := 56) (by shape) (by shape) rfl
  have m : History refill 2 20 := .pop l rfl snd rfl
  refine ⟨?_,?_,m,.fast fst,.fast snd,by decide⟩
  · apply Valid.weak (i := Fin.val) (j := Fin.val); check_table
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro x wr loc
    have all : ∀ z, (refill.ev z).kind.write = true → (refill.ev z).loc = .top → z = 0 :=
      by decide +kernel
    cases all x wr loc; exact .inl ⟨rfl,rfl⟩
  · intro x wr loc
    have all : ∀ z, (refill.ev z).kind.write = true → (refill.ev z).loc = .bottom →
        z = 1 ∨ z = 5 ∨ z = 9 ∨ z = 11 ∨ z = 18 ∨ z = 20 := by decide +kernel
    left
    rcases all x wr loc with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro s i wr loc
    have all : ∀ z, (refill.ev z).kind.write = true → isBuf (refill.ev z).loc = true →
        z = 4 ∨ z = 8 ∨ z = 17 := by decide +kernel
    right
    rcases all s wr (by rw [loc]; rfl) with rfl | rfl | rfl
    · exact ⟨1,3,5,h,by shape,rfl,by shape⟩
    · exact ⟨5,7,9,h',by shape,rfl,by shape⟩
    · exact ⟨11,16,18,k,by shape,rfl,by shape⟩

def restored : Graph (Fin 14) := graph [
  row .wr .top 1 0 0, row .wr .bottom 1 0 0,
  row .plainW (.field 40 0) 99 0 1, row .acq .top 1 0 0 0,
  row .wr (.buf 1) 40 0 1, row .rel .bottom 2 0 1,
  row .rd .bottom 2 0 1 5, row .wr .bottom 1 0 2, row .sc .control 0 0 0,
  row .rd .top 1 0 0 0, row .rd (.buf 1) 40 0 1 4,
  row .acq .top 1 0 0 0 true, row .rel .top 2 0 1, row .wr .bottom 2 0 3]

theorem last_take :
    WeakExec restored ∧ Last restored 2 1 7 9 10 11 12 13 ∧ Claim restored 2 1 12 4 := by
  have last : Last restored 2 1 7 9 10 11 12 13 := by
    refine ⟨⟨⟨?_,6,?_⟩,?_,?_,?_,fun _ => ⟨8,?_⟩⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> shape
  refine ⟨?_,last,.last last⟩
  apply Valid.weak (i := Fin.val) (j := Fin.val)
  check_table

/-- Publication cut points in the linked runtime, with two producers
sharing the remote list and two distinct acknowledgement bits. -/
def runtime : Graph (Fin 34) := graph [
  row .wr (inbox 1) 0 0 0, row .plainW (.word 0 33808) 77 0 1,
  row .acq (inbox 1) 0 0 0 0 true, row .rel (inbox 1) 33792 0 1,
  row .acq (inbox 1) 33792 1 1 3 true, row .rel (inbox 1) 0 1 2,
  row .plainR (.word 0 33808) 77 1 1 1,
  row .wr (.word 0 33616) 0 0 0, row .plainW (.word 0 33800) 0 1 1,
  row .acq (.word 0 33616) 0 1 0 7 true, row .rel (.word 0 33616) 33792 1 1,
  row .plainW (.word 0 33832) 33792 2 1,
  row .acq (.word 0 33616) 33792 2 1 10 true, row .rel (.word 0 33616) 33824 2 2,
  row .acq (.word 0 33616) 33824 0 2 13 true, row .rel (.word 0 33616) 0 0 3,
  row .plainR (.word 0 33832) 33792 0 1 11, row .plainR (.word 0 33800) 0 0 1 8,
  row .plainW (.word 0 33584) 0 0 1, row .rel (.word 0 120) 32768 0 1,
  row .acq (.word 0 120) 32768 1 1 19 true, row .rel (.word 0 120) 1 1 2,
  row .plainR (.word 0 33584) 0 1 1 18,
  row .rel (.word 0 152) 0 0 1, row .plainW (.word 3 16) 40 0 1,
  row .acq (.word 0 152) 0 0 1 23 true, row .rel (.word 0 152) 1 0 2,
  row .acq (.word 0 152) 1 1 2 26 true, row .rel (.word 0 152) 3 1 3,
  row .plainR (.word 3 16) 40 1 1 24,
  row .rel (.word 0 128) 3 1 1, row .rel (.word 0 136) 8 1 1,
  row .acq (.word 0 136) 8 0 1 31, row .acq (.word 0 128) 3 0 1 30]

theorem runtime_handoffs :
    WeakExec runtime ∧ runtime.hb 1 6 ∧ runtime.hb 8 17 ∧ runtime.hb 18 22 ∧
      runtime.hb 24 29 ∧ runtime.hb 30 33 := by
  have ok : WeakExec runtime := by
    apply Valid.weak (i := Fin.val) (j := Fin.val)
    check_table
  have ch := channel_transfer_hb_payload_safe ok (dst := 1) (ptr := 33792) (old := 33792)
    (a := 2) (b := 3) (c := 4) (d := 5) (x := 1) (y := 6) (addr := 33808)
    (by shape) (by decide) (by shape) (by shape) (by shape) (by shape) (by shape) (by shape)
  have links : Batch runtime (.word 0 33616) 10 13 :=
    .next (prev := 10) (rd := 12) (i := 33792) (j := 33824)
      (.head (v := 33792) (by shape)) (by shape) (by shape)
  have remote := remote_free_drain_hb ok (a := 9) (r := 14) (w := 15) (x := 8) (y := 17)
    (old := 0) (new := 33792) (by shape) (by shape) links (by shape) (by shape) (by shape)
  have pool := word_lease_handoff_hb ok (old := 32768) (b := 19) (r := 20) (w := 21)
    (x := 18) (y := 22) (by shape) (by shape) (by shape) (by shape) (by shape)
  have votes : Batch runtime (.word 0 152) 26 28 :=
    .next (prev := 26) (rd := 27) (i := 1) (j := 3)
      (.head (v := 1) (by shape)) (by shape) (by shape)
  have ack := satb_ack_hb ok (old := 0) (new := 1) (r := 25) (x := 24) (y := 29)
    (by shape) (by shape) votes (by shape)
  have phase := satb_phase_cut ok (a := 30) (b := 31) (c := 32) (d := 33)
    (old := 8) (new := 3) (by shape) (by shape) (by shape) (by shape) (by shape) (by shape) (by shape)
  exact ⟨ok,ch.2.2.1,remote,pool,ack,phase.1⟩

def header (published : Bool) : Graph (Fin 5) := graph [
  row .plainW (.word 0 33576) 0 2 0, row .plainW (.word 0 33576) 1024 0 1,
  row (if published then .rel else .plainW) (.word 0 33792) 0 0 1,
  row .acq (.word 0 33792) 0 1 1 2,
  row .plainR (.word 0 33576) (if published then 1024 else 0) 1
    (if published then 1 else 0) (if published then 1 else 0)]

/-- #tooth Isolate the header edge. No independent mailbox or epoch
edge is assumed in this test. -/
theorem tooth_header_alone :
    WeakExec (header false) ∧ (header false).rf 2 3 ∧ ¬(header false).hb 1 4 ∧
    WeakExec (header true) ∧ (header true).hb 1 4 := by
  have pre : Valid (header false) Fin.val (fun i => if ((header false).ev i).tid = 0 then
      i.val + 8 else i.val) := by check_table
  have post : Valid (header true) Fin.val Fin.val := by check_table
  refine ⟨pre.weak,by shape,fun p => ?_,post.weak,?_⟩
  · have h := (pre.bound p).2
    change 9 < 4 at h; omega
  · exact promotion_hb_layout (b := 2) (c := 3) (old := 33792) (new := 0)
      (by shape) (by shape) (by shape) (by shape) (by shape)

/-- The owner pops the first bit of its private remainder. -/
def lease : Graph (Fin 2) := graph [
  row .plainW (.word 0 33584) 40 0 1, row .plainR (.word 0 33584) 40 0 1 0]

theorem lease_live : WeakExec lease ∧
    Sinter.Runtime.IncineratorFastInline.testBit (40 &&& (40 - 1)) 3 = false := by
  have ok : WeakExec lease := by
    apply Valid.weak (i := Fin.val) (j := Fin.val)
    check_table
  have only : ∀ z, ¬lease.co 0 z := by unfold Graph.co; decide +kernel
  have h := lease_pop ok (x := 0) (y := 1) (old := 40)
    (Graph.po.hb (by shape)) 32768 40 (by shape) (by shape)
    (fun z hz => (only z hz).elim) (by decide)
  exact ⟨ok,h.2.2.1⟩

namespace GPU
open DeviceBridge Sinter.Gpu.VulkanModel Sinter.Gpu.VulkanHostApi

def releaseToHost : VkBufferMemoryBarrier2 :=
  ⟨(Litmus.view 0).span,[.computeShader],[.shaderStorageWrite],[.host],[.hostRead]⟩

def tape : List Command :=
  [.vkBeginCommandBuffer false,.vkCmdBindPipeline Litmus.atomicShader,
   .vkCmdBindDescriptorSet 0 [⟨0,0,.storageBuffer,Litmus.view 0⟩],
   .vkCmdDispatch ⟨1,1,1⟩,.vkCmdPipelineBarrier2 releaseToHost,.vkEndCommandBuffer]

def uploaded := (hostWriteMappedBuffer {} (Litmus.view 0) [41]).getD {}
def ready := (run uploaded (Sinter.Gpu.VulkanHostApi.Sinter.commands tape)).getD {}
def pending := (vkQueueSubmit2 ready 0 0 1).getD {}
def finalHost := (retire pending 1).getD {}

theorem valid : Submission (Litmus.view 0) [41] tape 1 ready finalHost :=
  ⟨⟨uploaded,rfl,rfl⟩,pending,rfl,rfl⟩

def load : Touch := ⟨(Litmus.view 0).span,.computeShader,.shaderAtomicRead⟩
def store : Touch := ⟨(Litmus.view 0).span,.computeShader,.shaderAtomicWrite⟩

theorem covered : HostScope (ready.buffers 0).ops store (0,0) :=
  ⟨[],[load,store],[],[],releaseToHost,rfl,.tail _ (.head _),by decide,rfl,by decide,
    by decide,by decide,by decide,by decide⟩

/-- The external write is the cache fill at the mapped address. -/
def cpu : Graph (Fin 5) := graph [
  row .plainW (.word 0 0) 41 0 1, row .api .control 1 0 0,
  row .plainW (.word 0 0) 44 1 2, row .api .control 1 0 0,
  row .plainR (.word 0 0) 44 0 2 2]

def sent := submit .scoped Litmus.plusThree
  (hostWrite (initial (fun _ => Litmus.arena)) (Litmus.view 0).span [41]) 1 (ready.buffers 0).ops

theorem coherent_round_trip :
    let cross := Path (Edge cpu 1 3 (ready.buffers 0).ops (0,0) finalHost.sem 1)
    WeakExec cpu ∧ cross (.cpu 0) (.shader load) ∧ cross (.shader store) (.cpu 4) ∧
    DRF Litmus.plusThree {} (initial (fun _ => Litmus.arena)) (actions (Litmus.view 0) [41] tape 1) ∧
    sent.mapped (0,0) = 41 ∧ (cpu.ev 4).val = (sent.current (0,0)).toNat ∧
    (vkWaitSemaphores finalHost.sem sent 1).map (fun out => out.mapped (0,0)) = some 44 := by
  have ok : WeakExec cpu := by
    apply Valid.weak (i := Fin.val) (j := Fin.val)
    check_table
  obtain ⟨drf,_,_,publish,back,_,observe⟩ := cpu_gpu_queueSubmit_timeline_hb ok
    (fun _ => Litmus.arena) Litmus.plusThree valid (j := 0) (x := 0) (a := 1) (b := 3) (y := 4)
    (by decide) (by decide) (by shape) (by shape) (0,0) (Litmus.view 0)
    (by decide) (by decide) (by shape) (by shape) (by shape) (by shape) (by shape)
  obtain ⟨seen,value⟩ := observe store covered
  exact ⟨ok,publish load (.head _),back store covered,drf,rfl,value rfl,seen⟩

end GPU

#print axioms WeakExec.sc_per_location
#print axioms WeakExec.rmw_atomic
#print axioms WeakExec.rmw_unique
#print axioms weakChaseLev_no_double_claim
#print axioms weakChaseLev_payload_initialized
#print axioms tooth_store_buffer
#print axioms tooth_tso_order
#print axioms tooth_arm_order
#print axioms lone_fence_not_native
#print axioms tooth_relaxed_put
#print axioms tooth_acquire_only
#print axioms tooth_reused_index
#print axioms initialized_steal
#print axioms last_take
#print axioms channel_transfer_hb_payload_safe
#print axioms remote_free_drain_hb
#print axioms word_lease_handoff_hb
#print axioms exclusive_word
#print axioms lease_pop
#print axioms lease_live
#print axioms satb_ack_hb
#print axioms satb_phase_cut
#print axioms promotion_hb_layout
#print axioms tooth_header_alone
#print axioms runtime_handoffs
#print axioms Audit.mailbox
#print axioms Audit.lists
#print axioms Audit.spans
#print axioms Audit.tracing
#print axioms Audit.marker_layout_order
#print axioms Audit.handshake
#print axioms cpu_gpu_queueSubmit_timeline_hb
#print axioms DeviceBridge.computeRaster_tape_drf
#print axioms GPU.coherent_round_trip
end Sinter.Memory.Protocol.Tests
