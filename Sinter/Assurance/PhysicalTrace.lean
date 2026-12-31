/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LinkedOwnership
import Sinter.Assurance.PhysicalReplay
import Sinter.Assurance.PhysicalSteps

/-! A compositional trace records the real machine state at each call
boundary. The injection and the logical heap can change between boundaries.
The final edge is checked separately so a trap code cannot stand in for an
allocator failure edge. -/
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.HeapSim
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation Sinter.Runtime
open HeapInjection (Injection)
variable {m : SinterModule} {s t u : ExecState} {k n : Nat} {w z : World}
    {ρ σ : Injection} {h g : RcHeap} {r : Run}

/-- A cut is justified by a successful symbolic replay and a local heap
rule. The successor must have the exact views produced by the rule. -/
inductive Chain (m : SinterModule) (base : Arenas) :
    Nat → ExecState → ExecState → RcHeap → Injection → World → Prop where
  | start {s : ExecState} {h : RcHeap} {ρ : Injection} {w : World} : s.arenas = base → base = w.views → Physical h ρ w →
      Chain m base 0 s s h ρ w
  | next {s t u : ExecState} {k n : Nat} {h g : RcHeap} {ρ σ : Injection}
      {w z : World} {bs : Path.Path} :
      Chain m base k s t h ρ w →
      (prefixSteps n m t bs).1 → (prefixSteps n m t bs).2 = some u →
      (Physical h ρ w → Physical g σ z) → u.arenas = z.views →
      Chain m base (k+n) s u g σ z

theorem Chain.sound {base} (c : Chain m base k s t h ρ w) :
    SafeSteps m base k s t ∧ t.arenas = w.views ∧ Physical h ρ w := by
  induction c with
  | start e f im =>
    exact ⟨.zero _ (by rw [e,f]; exact .refl im.valid.spatial),e.trans f,im⟩
  | next _ guard last post views ih =>
    obtain ⟨steps,_,im⟩ := ih
    exact ⟨steps.append (prefix_sound steps.last.1 guard last),views,post im⟩

theorem Chain.answer {v : RcVal} {y : UInt64} (c : Chain m r.initial.views k s t h ρ w)
    (entry : LogicalRelation.start (CompositionalLink.closedEnv m) m.entryFunc r.args #[] r.initial.views = some s)
    (fuel : k < r.fuel) (result : r.result = .answer y) (final : t.arenas = r.final)
    (ret : stepState m t = some (.returned y r.final r.log)) (word : EncodedWord w ρ v y) :
    r.safe m ∧ r.decoded v h := by
  obtain ⟨steps,views,im⟩ := c.sound
  refine ⟨⟨s,entry,?_⟩,final ▸ steps.last,w,views.symm.trans final,im.valid,?_⟩
  · rw [result]; exact ⟨k,t,fuel,steps,ret⟩
  · rw [result]; exact ⟨ρ,im,word⟩

theorem Chain.failure (c : Chain m r.initial.views k s t h ρ w)
    (entry : LogicalRelation.start (CompositionalLink.closedEnv m) m.entryFunc r.args #[] r.initial.views = some s)
    (fuel : k+1 < r.fuel) (result : r.result = .outOfMemory) (final : t.arenas = r.final)
    (edge : stepState m t = some (.next u)) (oom : OomEdge t u)
    (trap : stepState m u = some (.trapped 10 r.final r.log))
    (limit : baReadU64LE w.heap.bytes 8 = w.heap.byteLen) (v : RcVal) (g : RcHeap) :
    r.safe m ∧ r.decoded v g := by
  obtain ⟨steps,views,im⟩ := c.sound
  refine ⟨⟨s,entry,?_⟩,final ▸ steps.last,w,views.symm.trans final,im.valid,?_⟩
  · rw [result]; exact ⟨k,t,u,fuel,steps,edge,oom,trap⟩
  · rw [result]; exact limit

namespace Pair
open Allocator (rd wr skip eq32)

open AllocBuildM in
def driver := buildProc "retain_release" 1 do
  let entry ← reserveBlock [.i64]
  enterBlock entry
  let pointer := entry.params[0]!
  let copy ← callI64 procDupIdx [pointer]
  let _ ← callI64 procDropLazyIdx [copy]
  endRet pointer

def code : SinterModule := {funcs := runtimeFuncs.push driver,entryFunc := runtimeFuncs.size.toUInt16}

def beginAt (p : UInt64) (vs : Arenas) :=
  (start (CompositionalLink.closedEnv code) code.entryFunc [p] #[] vs).getD default

def path : Path.Path := [false,false,false]
def after (s : ExecState) := (prefixSteps 16 code s path).2.getD default

def checks (p x y : UInt64) :=
  skip p = false ∧ eq32 x 0 = false ∧ eq32 x y = false ∧ True

def inc (v : ArenaView) (p : UInt64) := wr v p (rd v p + 1)
def dec (v : ArenaView) (p : UInt64) := wr v p (rd v p - 1)

set_option maxHeartbeats 4000000
set_option maxRecDepth 131072

theorem driver_path (p : UInt64) (v work guest : ArenaView) :
    let vs := #[v,work,guest]
    let v' := inc v p
    ∃ s t u : ExecState,
    start (CompositionalLink.closedEnv code) code.entryFunc [p] #[] vs = some s ∧
    s.arenas = vs ∧
    prefixSteps 16 code s path = (checks p (rd v p) 0xffffffff,some t) ∧
    t.arenas = #[v',work,guest] ∧
    prefixSteps 16 code t path = (checks p (rd v' p) 1,some u) ∧
    u.arenas = #[dec v' p,work,guest] ∧
    stepState code u = some (.returned p u.arenas []) := by
  rw [← indexedStep_eq]
  let s := beginAt p #[v,work,guest]
  exact ⟨s,after s,after (after s),by path_refl,by path_refl,by path_refl,by path_refl,
    by path_refl,by path_refl,by path_refl⟩

set_option maxHeartbeats 500000
/-- Both calls use the same stack and an arbitrary third arena. The second
guard is derived from the incremented bytes, including for split layouts. -/
theorem run {a : Nat} {pl : ObjPayload} {work guest : ArenaView}
    (im : Physical h ρ w) (live : h.getCell a = .live n pl) (pos : 0 < n)
    (room : n+1 < 2^32) (vs : w.views = #[w.heap,work,guest]) :
    ∃ r : Run, r.initial = w ∧ r.args = [ρ a] ∧ r.result = .answer (ρ a) ∧
      r.exec code ∧ r.safe code ∧ r.decoded (.ptr a) h := by
  let p := ρ a
  obtain ⟨b,atP,rc,_⟩ := im.cells _ _ _ live
  have loc : b.slot = none := by
    cases e : b.slot <;> first | rfl | simp [World.rc,e] at rc; omega
  have sum : w.owners p + w.incoming p = n := by simpa [World.rc,loc,p] using rc
  let g := h.setCell a (.live (n+1) pl)
  let z := recount w p b (n+1)
  let f := recount z p b n
  have up : Physical h ρ w → Physical g ρ z :=
    fun old => (recount_physical old live atP loc (by omega) room (by change w.incoming p ≤ n+1; omega)).1
  have now : g.getCell a = .live (n+1) pl :=
    getCell_setCell_self h (live_implies_lt_size h live) _
  have down : Physical g ρ z → Physical h ρ f := by
    intro mid
    have paid : z.incoming p ≤ n := Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq sum)
    have post : Physical (g.setCell a (.live n pl)) ρ f :=
      (recount_physical mid now (b := b) atP loc pos (by omega) paid).1
    have same (i) : (g.setCell a (.live n pl)).getCell i = h.getCell i := by
      by_cases eq : a = i
      · subst i; rw [getCell_setCell_self _ (live_implies_lt_size g now),live]
      rw [getCell_setCell_ne _ eq]; exact getCell_setCell_ne h eq _
    exact ⟨post.valid,fun i j hi hj => post.distinct _ _ (by rwa [same]) (by rwa [same]),
      fun i k d hd => post.cells i k d (by rwa [same])⟩
  have read : rd w.heap p = hdr b n := (header_read im.valid atP).trans (congrArg (hdr b) rc)
  have plus : inc w.heap p = z.heap := by unfold inc; rw [read,header_add b room]; rfl
  have read' : rd z.heap p = hdr b (n+1) := by
    have atZ : z.At p b := atP
    rw [header_read (up im).valid atZ]
    obtain ⟨c,hc,eq,_⟩ := (up im).cells _ _ _ now
    cases (up im).valid.unique _ _ _ atZ hc
    exact congrArg _ eq
  have minus : dec z.heap p = f.heap := by
    unfold dec; rw [read',← header_add b room,UInt64.add_sub_cancel]; rfl
  obtain ⟨lo,al,_⟩ := im.valid.bounds _ _ atP
  have ptr : skip p = false := (Allocator.skip_of_ptr lo al).1
  have low (j : Nat) (lt : j < 2^32) : (hdr b j).toUInt32.toNat = j := by
    rw [hdr,Allocator.lowRc]; exact Nat.mod_eq_of_lt lt
  have first : checks p (rd w.heap p) 0xffffffff := by
    rw [read]
    refine ⟨ptr,?_,?_,trivial⟩ <;> rw [Allocator.eq32_iff] <;> apply decide_eq_false <;>
      rw [← UInt32.toNat_inj,low n (by omega)]
    · exact Nat.ne_of_gt pos
    · change n ≠ 4294967295; omega
  have second : checks p (rd z.heap p) 1 := by
    rw [read']
    refine ⟨ptr,?_,?_,trivial⟩ <;> rw [Allocator.eq32_iff] <;> apply decide_eq_false <;>
      rw [← UInt32.toNat_inj,low _ room]
    · change n+1 ≠ 0; omega
    · change n+1 ≠ 1; omega
  obtain ⟨s,t,u,init,base,e1,v1,e2,v2,ret⟩ := driver_path p w.heap work guest
  rw [plus] at v1 e2 v2
  rw [minus] at v2
  have c0 : Chain code w.views 0 s s h ρ w := .start (base.trans vs.symm) rfl im
  have c1 : Chain code w.views (0+16) s t g ρ z := by
    refine .next (n := 16) (bs := path) c0 (by rw [e1]; exact first) (by rw [e1]) up ?_
    exact v1.trans (by simp only [z,recount,update,vs]; rfl)
  have c2 : Chain code w.views (0+16+16) s u h ρ f := by
    refine .next (n := 16) (bs := path) c1 (by rw [e2]; exact second) (by rw [e2]) down ?_
    exact v2.trans (by simp only [f,z,recount,update,vs]; rfl)
  let r : Run := ⟨[p],w,33,u.arenas,[],.answer p⟩
  have entry : start (CompositionalLink.closedEnv code) code.entryFunc [p] #[] w.views = some s := by
    rw [vs]; exact init
  have done := c2.answer (r := r) (v := .ptr a) entry
    (by change 0+16+16 < 33; decide) rfl rfl ret rfl
  exact ⟨r,rfl,rfl,rfl,Run.exec_of_safe done.1,done⟩

end Pair
end Sinter.Assurance.HeapSim
