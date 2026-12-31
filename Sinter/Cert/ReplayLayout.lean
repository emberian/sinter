/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.NativeLayout
import Std.Data.HashMap.Lemmas

/-! Replay each body at its claimed absolute entry. Only publication needs
the preceding bytes, the observation tail and the index of folded bodies. -/
set_option autoImplicit false
namespace Sinter.Cert.Replay
open Sinter.Ir Sinter.Backend

def prepend (before part : NativeLayout) : NativeLayout :=
  { part with text := before.text ++ part.text, obsRev := part.obsRev ++ before.obsRev, bodies := before.bodies }

private theorem push (before part : NativeLayout) (e : Encoding) :
    (prepend before part).push e = prepend before (part.push e) := by
  have bytes : (e.write {bytes := before.text ++ part.text}).bytes =
      before.text ++ (e.write {bytes := part.text}).bytes := by
    apply ByteArray.ext
    apply Array.ext'
    simp only [e.writes {bytes := before.text ++ part.text},e.writes {bytes := part.text},
      ByteArray.data_append,Array.toList_append,List.append_assoc]
  simp only [prepend,NativeLayout.push,bytes]

private def lift (l : NativeLayout) (p : NativeLayout × Nat) := (prepend l p.1,p.2)

private theorem walk {α β : Type} {f g : β → α → Option β}
    (h : β → β) (xs : List α) (z : β)
    (step : ∀ s x, x ∈ xs → g (h s) x = (f s x).map h) :
    xs.foldlM g (h z) = (xs.foldlM f z).map h := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons,step z x List.mem_cons_self]
    cases f z x with
    | none => rfl
    | some s => exact ih s fun t y hy => step t y (by simp [hy])

private theorem bind {α β γ : Type} {x : Option α} {f : α → Option β} {g : α → Option γ}
    {h : β → γ} (eq : ∀ a, x = some a → g a = (f a).map h) :
    (x >>= g) = (x >>= f).map h := by
  cases x with
  | none => rfl
  | some a => exact eq a rfl

private theorem mapped {α β : Type} {x y : Option α} {f g : α → Option β}
    {l : α → α} {h : β → β} (mapEq : y = x.map l) (eq : ∀ a, g (l a) = (f a).map h) :
    (y >>= g) = (x >>= f).map h := by
  subst y
  cases x with
  | none => rfl
  | some a => exact eq a

/-- The only external inputs of an instruction are its body and terminator
encoders. Agreement is needed just on the instructions in these windows. -/
theorem layout (fn : SinterFunc) (t : Templates) (before start : NativeLayout)
    (windows : Option (Array (List SinterSlot)))
    (body : Nat → SinterSlot → Option Encoding)
    (term : Nat → Nat → SinterSlot → Option Encoding)
    (same : ∀ slices, windows = some slices → ∀ xs ∈ slices, ∀ sl ∈ xs,
      (∀ pc, body pc sl = t.body pc sl) ∧ (∀ bi pc, term bi pc sl = t.term bi pc sl)) :
    layoutFunc fn { t with body, term } (prepend before start) windows =
      (layoutFunc fn t start windows).map (prepend before) := by
  unfold layoutFunc
  refine bind fun _ _ => bind fun slices hs => ?_
  rw [push]
  refine mapped (l := lift before) ?_ (fun ⟨o,k⟩ => bind fun _ _ => rfl)
  refine walk (lift before) _ (start.push t.prologue,0) ?_
  rintro ⟨cur,first⟩ bi _
  refine bind fun blk _ => bind fun off _ => bind fun _ _ => bind fun xs hx =>
    bind fun last hl => ?_
  have eq := same slices hs xs (Array.mem_of_getElem? hx)
  refine mapped (l := lift before) ?_ ?_
  · refine walk (lift before) _ (cur,blk.startOp.toNat) ?_
    rintro ⟨l,pc⟩ sl hsl
    have eb := (eq sl (List.mem_of_mem_take hsl)).1
    refine bind fun _ _ => ?_
    simp only [show ∀ s, (prepend before s).cursor = s.cursor from fun _ => rfl, eb]
    refine bind fun bytes _ => bind fun _ _ => ?_
    rw [push]
    cases sl with
    | observePt => exact bind fun _ _ => bind fun ⟨_,_,_,_⟩ _ => rfl
    | _ => rfl
  · rintro ⟨l,pc⟩
    have et := (eq last (List.mem_of_getLast? hl)).2
    refine bind fun _ _ => ?_
    simp only [show ∀ s, (prepend before s).cursor = s.cursor from fun _ => rfl, et]
    refine bind fun bytes _ => bind fun _ _ => ?_
    rw [push]
    rfl

end Sinter.Cert.Replay

namespace Sinter.Cert.Replay
open Sinter.Ir Sinter.Backend

/-- The worker runs at the *absolute* entry, including for an alias. -/
structure Piece where
  entry : Nat
  arity : UInt8
  offsets : Array Nat
  part : NativeLayout

private def body (p : Piece) : ReplayedBody :=
  ⟨p.entry,p.arity,p.offsets,p.part.obsRev,p.part.text⟩

def place (heap : Bool) (l : NativeLayout) (p : Piece) : Option NativeLayout := do
  if p.entry == l.cursor then
    let out := prepend l p.part
    return {out with bodies := if heap then body p :: l.bodies else l.bodies}
  guard (heap && decide (p.entry < l.cursor))
  let b ← l.bodies.find? (·.entry == p.entry)
  guard (b.arity == p.arity && b.offsets == p.offsets && b.points == p.part.obsRev &&
    b.text == p.part.text)
  return {l with obsRev := p.part.obsRev ++ l.obsRev}

private theorem plain (fn : SinterFunc) (t : Templates) (l : NativeLayout)
    (windows : Option (Array (List SinterSlot))) :
    (layoutFunc fn t {cursor := t.entry} windows).bind
      (fun part => place false l ⟨t.entry,fn.arity,t.offsets,part⟩) =
      layoutFunc fn t l windows := by
  by_cases h : t.entry = l.cursor
  · have eq := layout fn t l {cursor := t.entry} windows t.body t.term
      (by intros; exact ⟨fun _ => rfl,fun _ _ => rfl⟩)
    have empty : l.text ++ ByteArray.empty = l.text := by apply ByteArray.ext; simp
    have start : prepend l {cursor := t.entry} = l := by simp [prepend,h,empty]
    rw [start] at eq
    change layoutFunc fn t l windows = _ at eq
    rw [eq,h]
    cases layoutFunc fn t {cursor := l.cursor} windows with
    | none => rfl
    | some part =>
      simp only [place,Option.bind_some,Option.bind_eq_bind,beq_self_eq_true,ite_true,
        Option.map_some,Option.pure_def]
      rfl
  · have ne : (l.cursor == t.entry) = false := by simp [Ne.symm h]
    have reject : layoutFunc fn t l windows = none := by
      simp [layoutFunc,ne,guard]
    rw [reject]
    cases layoutFunc fn t {cursor := t.entry} windows <;> simp [place,h,guard]

theorem place_eq (heap : Bool) (fn : SinterFunc) (t : Templates) (l : NativeLayout)
    (windows : Option (Array (List SinterSlot))) :
    let run := if heap then layoutPrivate else @layoutFunc
    (run fn t {cursor := t.entry} windows).bind
      (fun part => place heap l ⟨t.entry,fn.arity,t.offsets,part⟩) =
      run fn t l windows := by
  cases heap with
  | false => exact plain ..
  | true =>
    simp only [ite_true,layoutPrivate]
    cases layoutFunc fn t {cursor := t.entry} windows with
    | none => rfl
    | some part =>
      have empty : ByteArray.empty ++ part.text = part.text := by apply ByteArray.ext; simp
      simp only [Option.bind_eq_bind,Option.bind_some,beq_self_eq_true,ite_true,
        empty,List.append_nil,place,Bool.true_and]
      rfl

private abbrev Index := Std.HashMap Nat ReplayedBody

private structure State where
  out : NativeLayout := {}
  index : Index := {}
  valid : ∀ i, index[i]? = out.bodies.find? (·.entry == i) := by simp

private def insertBody (s : State) (p : Piece) (heap : Bool) : State :=
  if heap then
    ⟨{prepend s.out p.part with bodies := body p :: s.out.bodies},
      s.index.insert p.entry (body p), by
        intro i
        simp only [Std.HashMap.getElem?_insert,List.find?_cons,s.valid,body]
        cases p.entry == i <;> rfl⟩
  else ⟨{prepend s.out p.part with bodies := s.out.bodies},s.index,s.valid⟩

private def put (heap : Bool) (s : State) (r : Option Piece) : Option State := do
  let p ← r
  if p.entry == s.out.cursor then return insertBody s p heap
  guard (heap && decide (p.entry < s.out.cursor))
  let b ← s.index[p.entry]?
  guard (b.arity == p.arity && b.offsets == p.offsets && b.points == p.part.obsRev &&
    b.text == p.part.text)
  return ⟨{s.out with obsRev := p.part.obsRev ++ s.out.obsRev},s.index,s.valid⟩

def publish (heap : Bool) (l : NativeLayout) (r : Option Piece) := r.bind (place heap l)

private theorem put_eq (heap : Bool) (s : State) (r : Option Piece) :
    (put heap s r).map State.out = publish heap s.out r := by
  cases r with
  | none => rfl
  | some p =>
    simp only [put,publish,place,Option.bind_eq_bind,Option.bind_some,s.valid]
    split
    · cases heap <;> rfl
    · simp only [Option.map_bind,Function.comp_def,Option.map_some,Option.pure_def]

def assemble (heap : Bool) (rows : List (Option Piece)) : Option NativeLayout :=
  (rows.foldlM (put heap) ({} : State)).map State.out

theorem assemble_eq (heap : Bool) (rows : List (Option Piece)) :
    assemble heap rows = rows.foldlM (publish heap) {} := by
  suffices ∀ s, (rows.foldlM (put heap) s).map State.out =
      rows.foldlM (publish heap) s.out from this {}
  induction rows with
  | nil => intro s; rfl
  | cons r rs ih =>
    intro s
    rw [List.foldlM_cons,List.foldlM_cons,← put_eq]
    cases put heap s r with
    | none => rfl
    | some t => exact ih t

end Sinter.Cert.Replay
