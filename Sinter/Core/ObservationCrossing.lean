/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.Observation

/-!
# Reporting an earlier observation at a later cut

A run may stop between observation points. The permitted advance to a
crossing must preserve enough history for the requested plan. Decoding a
historic answer does not move the machine. Resumption uses a second trip,
starting at the actual crossing, with its own permission and budget.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation.Crossing
open Sinter.Core.Omni Sinter.Towers Trjitt.SkewSpan

variable {A M : Comp} {X Y Z H K : Type}

/-- The decoder sees only the retained record and the later payload.
    The run indexes the evidence that this record was retained. -/
structure History (M : Comp) (want : M.State → X) (late : M.State → Y) (H : Type) where
  kept : ∀ {x y}, M.Run x y → H → Prop
  read : H → Y → X
  correct : ∀ {x y} {f : M.Run x y} {h}, kept f h → read h (late y) = want x

variable {want : M.State → X} {middle : M.State → Y} {late : M.State → Z}

namespace History

def ready (a : History M want middle H) : Test M := fun f => ∃ h, a.kept f h

/-- Each decoder consumes its own record. Keep the boundary witness in
    the specification, so there is no need to infer where the run split. -/
def comp (a : History M want middle H) (b : History M middle late K) :
    History M want late (H × K) where
  kept := fun {x z} p h => ∃ y, ∃ (f : M.Run x y) (g : M.Run y z),
    p = M.seq f g ∧ a.kept f h.1 ∧ b.kept g h.2
  read h v := a.read h.1 (b.read h.2 v)
  correct := by
    rintro x z p h ⟨y,f,g,_,hf,hg⟩
    rw [b.correct hg, a.correct hf]

theorem comp_ready (a : History M want middle H) (b : History M middle late K) :
    ComposableTests a.ready b.ready (a.comp b).ready := by
  rintro x y z f g ⟨h,hf⟩ ⟨k,hg⟩
  exact ⟨(h,k),y,f,g,rfl,hf,hg⟩

/-- Compress an accumulated record using the payload available at the
    far end. The law is required only for compatible record/payload pairs. -/
def recode (a : History M want middle H) (pack : H → K) (decode : K → Y → X)
    (law : ∀ {x y} {f : M.Run x y} {h}, a.kept f h →
      decode (pack h) (middle y) = a.read h (middle y)) :
    History M want middle K where
  kept := fun f k => ∃ h, a.kept f h ∧ pack h = k
  read := decode
  correct := by
    rintro x y f _ ⟨h,ok,rfl⟩
    exact (law ok).trans (a.correct ok)

theorem recode_ready (a : History M want middle H) (pack : H → K) (decode : K → Y → X)
    (law : ∀ {x y} {f : M.Run x y} {h}, a.kept f h →
      decode (pack h) (middle y) = a.read h (middle y))
    {x y} (f : M.Run x y) : (a.recode pack decode law).ready f ↔ a.ready f := by
  constructor
  · rintro ⟨_,h,ok,_⟩
    exact ⟨h,ok⟩
  · rintro ⟨h,ok⟩
    exact ⟨pack h,h,ok,rfl⟩

end History

/-- Authority is independent of silence. Costs include all charged steps
    between the request and the observation point. -/
def permit (auth : Test M) (e : Effect M Bill) (budget : Nat) : Test M :=
  fun f => auth f ∧ (e.of f).trace = [] ∧ (e.of f).cost ≤ budget

variable {e : Effect M Bill} {i j : Nat} {P Q W : Test M}

theorem permit_comp (account : e.add = Grade.seq) (auth : ComposableTests P Q W) :
    ComposableTests (permit P e i) (permit Q e j) (permit W e (i+j)) := by
  rintro x y z f g ⟨a,s,u⟩ ⟨b,t,v⟩
  refine ⟨auth f g a b,?_,?_⟩
  · simp [e.of_seq,account,Grade.seq,s,t]
  · rw [e.of_seq,account]
    exact Nat.add_le_add u v

/-- Both checkpoints must be represented in the composed history. -/
theorem History.permit_comp (a : History M want middle H) (b : History M middle late K)
    (account : e.add = Grade.seq) (auth : ComposableTests P Q W) :
    ComposableTests (permit (fun f => P f ∧ a.ready f) e i)
      (permit (fun g => Q g ∧ b.ready g) e j)
      (permit (fun p => W p ∧ (a.comp b).ready p) e (i+j)) := by
  apply Crossing.permit_comp account
  exact fun f g h k => ⟨auth f g h.1 k.1, a.comp_ready b f g h.2 k.2⟩

variable {I : Skew A M} {r : I.RealizePt} {z : M.State}
    {f : M.Run (I.down.at_ (I.realizeAt r)) z}

/-- A crossing accounts for the whole requested prefix and a specific
    permitted suffix. No global choice of observation point is required. -/
structure Cut (I : Skew A M) (P : Test M) (r : I.RealizePt) {z : M.State}
    (f : M.Run (I.down.at_ (I.realizeAt r)) z) where
  point : I.ObservePt
  path : I.B.Run (I.realizeAt r) (I.observeAt point)
  suffix : M.Run z (I.down.at_ (I.observeAt point))
  allowed : P suffix
  factors : I.down.run path = M.seq f suffix

theorem reach (travel : I.Observes P) (r : I.RealizePt) {z}
    (f : M.Run (I.down.at_ (I.realizeAt r)) z) : Nonempty (Cut I P r f) := by
  obtain ⟨o,g,k,ok,eq⟩ := travel r f
  exact ⟨⟨o,g,k,ok,eq⟩⟩

theorem Cut.bill (c : Cut I (permit P e i) r f) (account : e.add = Grade.seq) :
    (e.of (I.down.run c.path)).trace = (e.of f).trace ∧
    (e.of (I.down.run c.path)).cost ≤ (e.of f).cost + i := by
  rw [c.factors, e.of_seq, account]
  exact ⟨by simp [Grade.seq,c.allowed.2.1], Nat.add_le_add_left c.allowed.2.2 _⟩

/-- Recover just the plan input. The source-side view must expose the
    later payload at the chosen cut. Every continuation of the old
    answer then gets exactly its original interaction tree. -/
theorem report {E : EffectSig} {source : M.State → OmniTree E X} {ask : X → Y}
    (plan : Plan source ask) (a : History M plan.project late H)
    (view : A.State → Z)
    (expose : ∀ o : I.ObservePt, view (I.up.at_ (I.observeAt o)) = late (I.down.at_ (I.observeAt o)))
    (account : e.add = Grade.seq)
    (travel : I.Observes (permit (fun k => P k ∧ a.ready k) e i))
    (r : I.RealizePt) {z} (f : M.Run (I.down.at_ (I.realizeAt r)) z) :
    ∃ (c : Cut I (permit P e i) r f) (h : H), a.kept c.suffix h ∧
      (e.of (I.down.run c.path)).trace = (e.of f).trace ∧
      (e.of (I.down.run c.path)).cost ≤ (e.of f).cost + i ∧
      Answers (source z) ask (plan.run (a.read h (view (I.up.at_ (I.observeAt c.point))))) := by
  obtain ⟨o,g,k,⟨⟨ok,h,saved⟩,silent,le⟩,eq⟩ := travel r f
  let c : Cut I (permit P e i) r f := ⟨o,g,k,⟨ok,silent,le⟩,eq⟩
  refine ⟨c,h,saved,(c.bill account).1,(c.bill account).2,?_⟩
  change Answers _ _ (plan.run (a.read h (view (I.up.at_ (I.observeAt o)))))
  rw [expose, a.correct saved]
  exact plan.correct z

/-- Resumption starts at the actual observation point. Even an empty
    request in the other direction may have to advance to a realize point. -/
theorem Cut.resume (c : Cut I P r f) {Q : Test A} (live : I.Realizes Q)
    {w : A.State} (next : A.Run (I.up.at_ (I.observeAt c.point)) w) :
    ∃ d : Cut (converse I) Q c.point next,
      I.down.run (I.B.seq c.path d.path) = M.seq (M.seq f c.suffix) (I.down.run d.path) ∧
      I.up.run (I.B.seq c.path d.path) = A.seq (I.up.run c.path) (A.seq next d.suffix) := by
  obtain ⟨d⟩ := reach (I := converse I) (P := Q) live c.point next
  refine ⟨d,?_,?_⟩
  · exact (I.down.run_seq c.path d.path).trans
      (congrArg (fun g => M.seq g (I.down.run d.path)) c.factors)
  · exact (I.up.run_seq c.path d.path).trans
      (congrArg (A.seq (I.up.run c.path)) d.factors)

/-- A source budget only bounds the returning machine leg if the
    implementation preserves that cost comparison. Charge both advances,
    including when either requested prefix is empty. -/
theorem Cut.resume_bill (c : Cut I (permit P e i) r f)
    {Q : Test A} {t : Effect A Bill}
    (concrete : e.add = Grade.seq) (abstract : t.add = Grade.seq)
    (live : I.Realizes (permit Q t j))
    (bound : ∀ (o : I.ObservePt) (u : I.RealizePt)
      (g : I.B.Run (I.observeAt o) (I.realizeAt u)),
      (t.of (I.up.run g)).covers (e.of (I.down.run g)))
    {w : A.State} (next : A.Run (I.up.at_ (I.observeAt c.point)) w) :
    ∃ d : Cut (converse I) (permit Q t j) c.point next,
      let actual := e.of (I.down.run (I.B.seq c.path d.path))
      let requested := (e.of f).seq (t.of next)
      actual.trace = requested.trace ∧ actual.cost ≤ requested.cost + (i+j) := by
  obtain ⟨d,_,_⟩ := c.resume live next
  refine ⟨d,?_⟩
  have first := c.bill concrete
  have second : (t.of (I.up.run d.path)).trace = (t.of next).trace ∧
      (t.of (I.up.run d.path)).cost ≤ (t.of next).cost + j := d.bill abstract
  have cover := bound c.point d.point d.path
  have eq : e.of (I.down.run (I.B.seq c.path d.path)) =
      (e.of (I.down.run c.path)).seq (e.of (I.down.run d.path)) :=
    (congrArg (fun k => e.of k) (I.down.run_seq c.path d.path)).trans
      ((e.of_seq _ _).trans (congrFun (congrFun concrete _) _))
  dsimp only
  rw [eq]
  refine ⟨?_,?_⟩
  · simp only [Grade.seq,first.1]
    exact congrArg (fun xs => (e.of f).trace ++ xs) (cover.1.symm.trans second.1)
  have le := Nat.add_le_add first.2 (Nat.le_trans cover.2 second.2)
  rw [Nat.add_add_add_comm] at le
  exact le

end Sinter.Core.Observation.Crossing
