/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.ModuleObject
import Sinter.Opt.PruneRuntime

/-! Semantic rows for the static linker. The input ordinal distinguishes
private slots of different objects, even when their local numbers agree. -/
set_option autoImplicit false
namespace Sinter.Object.ThinLink

open Sinter.Frontend Sinter.Backend Sinter.Runtime Sinter.Ir ModuleObject
open Opt.CodeLayout (callee)

/-- Every field used to execute the original function is preserved.
Only the target operands of direct calls and tail calls are renamed. -/
structure Renamed (ρ : UInt16 → UInt16) (src dst : SinterFunc) : Prop where
  name : src.name = dst.name
  arity : src.arity = dst.arity
  ret : src.retTy = dst.retTy
  regs : src.numRegs = dst.numRegs
  types : src.regTypes = dst.regTypes
  ops : src.numOps = dst.numOps
  blocks : src.blocks = dst.blocks
  args : src.getArgs = dst.getArgs
  table : src.getTable = dst.getTable
  slots : ∀ pc, dst.getSlot? pc = (src.getSlot? pc).map (Opt.RuntimeSlice.rename ρ)

abbrev Key := Nat × Nat

/-- An indexed view of the original procedure records. -/
structure Source where
  bytes : ByteArray
  obj : ModuleObject
  procedures : Array Procedure
  decoded : decodeForLink bytes = some obj
  indexed : procedures = obj.procedures.toArray

def runtimeSource (io : Bool) : SinterModule :=
  {funcs := if io then processRuntime else runtimeFuncs, entryFunc := procDropLazyIdx}

/-- The source of each final user slot and the compacted runtime prefix. -/
structure Layout where
  units : Array Source
  origins : Array Key
  rt : Opt.RuntimeSlice
  pruned : ∃ io roots, Opt.pruneUnreachableRuntime (runtimeSource io).funcs.size roots
    (runtimeSource io) = some rt

def Layout.origin (l : Layout) (j : Nat) : Option Key :=
  if j < l.rt.rtCount then none else l.origins[j-l.rt.rtCount]?

def Layout.Exports (l : Layout) (j : Nat) (n : KName) (v : ExportView) : Prop :=
  ∃ k u, l.origin j = some k ∧ l.units[k.1]? = some u ∧
    v.row ∈ u.obj.interface.exports ∧ readExport v.row = some v ∧
    v.row.slot = k.2 ∧ v.row.name = n

/-- Witnesses the same slot, arity, ABI and pinned unfolding that the
object requested, without identifying a signature with a behavior. -/
inductive Target (l : Layout) (unit : Nat) (src : Source) (old new : UInt16) : Prop where
  | helper : old.toNat < processRuntime.size →
      l.rt.relocate? old.toNat = some new.toNat → new.toNat < l.rt.rtCount →
      Target l unit src old new
  | external (s : Symbol) (v : ExportView) : processRuntime.size ≤ old.toNat →
      src.obj.imports[old.toNat - processRuntime.size]? = some s →
      l.Exports new.toNat s.name v →
      v.abi = s.abiSigHash → v.decl.params.length = s.arity →
      (s.unfoldingHash.isEmpty = true ∨ Sha256.sha256 v.row.summary = s.unfoldingHash) →
      Target l unit src old new
  | internal : processRuntime.size + src.obj.imports.length ≤ old.toNat →
      l.origin new.toNat = some (unit,old.toNat - processRuntime.size - src.obj.imports.length) →
      Target l unit src old new

/-- A real object record and its decoded SSA, with every direct call
in the source related to the target actually installed at that PC. -/
def Layout.Row (l : Layout) (m : SinterModule) (j : Nat) : Prop :=
  ∃ k u p e f ρ, l.origin j = some k ∧ l.units[k.1]? = some u ∧
    u.obj.procedures[k.2]? = some p ∧ Evidence.decode p.certificate = some e ∧
    m.funcs[j]? = some f ∧ Renamed ρ e.fn f ∧
    ∀ pc op id, e.fn.getSlot? pc = some op → callee op = some id →
      Target l k.1 u id (ρ id)

structure Installed (l : Layout) (inputs : List ByteArray) (entry : KName) (m : SinterModule) : Prop where
  inputs_eq : l.units.toList.map Source.bytes = inputs
  prefixSize : l.rt.ir.funcs.size = l.rt.rtCount
  helpers : ∀ j, j < l.rt.rtCount → m.funcs[j]? = l.rt.ir.funcs[j]?
  size : m.funcs.size = l.rt.rtCount + l.origins.size
  entrypoint : ∃ v, l.Exports m.entryFunc.toNat entry v
  unique : l.origins.toList.Nodup
  rows : ∀ j, l.rt.rtCount ≤ j → j < m.funcs.size → l.Row m j
  providers : ∃ index : KName → Option Key, ∀ i u r, l.units[i]? = some u →
    r ∈ u.obj.interface.exports → index r.name = some (i,r.slot)
  abi : ∀ j name v, l.Exports j name v → ∃ f, m.funcs[j]? = some f ∧
    f.arity.toNat = v.decl.params.length ∧ f.retTy = .i64
  bounded : m.funcs.size ≤ 65535

namespace Installed
variable {l : Layout} {inputs : List ByteArray} {entry : KName} {m : SinterModule}

theorem source (h : Installed l inputs entry m) {i : Nat} {u : Source} (hu : l.units[i]? = some u) :
    inputs[i]? = some u.bytes ∧ decodeForLink u.bytes = some u.obj := by
  rw [← h.inputs_eq,List.getElem?_map,Array.getElem?_toList,hu]
  exact ⟨rfl,u.decoded⟩

theorem origin_bound (h : Installed l inputs entry m) {i k} (hk : l.origin i = some k) :
    l.rt.rtCount ≤ i ∧ i < m.funcs.size := by
  unfold Layout.origin at hk
  split at hk <;> try contradiction
  have := (Array.getElem_of_getElem? hk).choose
  rw [h.size]
  omega

theorem origin_injective (h : Installed l inputs entry m) {i j k}
    (a : l.origin i = some k) (b : l.origin j = some k) : i = j := by
  have ai := (h.origin_bound a).1
  have bj := (h.origin_bound b).1
  simp only [Layout.origin,Nat.not_lt_of_le ai,Nat.not_lt_of_le bj,↓reduceIte] at a b
  obtain ⟨hi,ei⟩ := Array.getElem_of_getElem? a
  obtain ⟨hj,ej⟩ := Array.getElem_of_getElem? b
  have : i-l.rt.rtCount = j-l.rt.rtCount :=
    List.nodup_iff_eq_of_getElem_eq.mp h.unique _ _ hi hj (ei.trans ej.symm)
  omega

theorem exports_unique (h : Installed l inputs entry m) (i j n u v)
    (a : l.Exports i n u) (b : l.Exports j n v) : i = j := by
  obtain ⟨idx,lookup⟩ := h.providers
  obtain ⟨k,a,ka,ua,ea,_,sa,na⟩ := a
  obtain ⟨p,b,kb,ub,eb,_,sb,nb⟩ := b
  have ha := lookup _ _ _ ua ea
  have hb := lookup _ _ _ ub eb
  rw [sa,na] at ha
  rw [sb,nb] at hb
  have eq : k = p := Option.some.inj (ha.symm.trans hb)
  exact h.origin_injective ka (eq.symm ▸ kb)

theorem target_unique (h : Installed l inputs entry m) {i u old x y}
    (a : Target l i u old x) (b : Target l i u old y) : x = y := by
  apply UInt16.toNat_inj.mp
  cases a with
  | helper lt ea _ =>
    cases b with
    | helper _ eb _ => exact Option.some.inj (ea.symm.trans eb)
    | _ => omega
  | external s v le hs ex =>
    have bound := (List.getElem_of_getElem? hs).choose
    cases b with
    | external t w _ ht ey =>
      have eq := Option.some.inj (hs.symm.trans ht)
      subst t
      exact h.exports_unique _ _ _ _ _ ex ey
    | _ => omega
  | internal le ea =>
    cases b with
    | helper => omega
    | external _ _ _ hs => have := (List.getElem_of_getElem? hs).choose; omega
    | internal _ eb => exact h.origin_injective ea eb

end Installed

/-- The correspondence is computed once per placed body. The map and
the source IR are proof witnesses; only its actual calls are retained. -/
structure Body where
  cert : ByteArray
  fn : SinterFunc
  calls : List (UInt16 × UInt16)
  valid : ∃ e ρ, Evidence.decode cert = some e ∧ Renamed ρ e.fn fn ∧
    ∀ pc op id, e.fn.getSlot? pc = some op → callee op = some id → (id,ρ id) ∈ calls

/-- Attach the builder's decode certificate to the relocated slab. The
object owns its extension words and count, so retain those fields even
for noncanonical inputs that need the ordinary byte decoder. -/
private def relocatedFunc (f : SinterFunc) (slots : List SinterSlot) : SinterFunc :=
  let ss := slots.toArray
  let bytes := SinterFunc.encodeOps slots
  let decoded : SinterFunc.Decode f.numOps bytes f.opExt :=
    if h : ss.size.toUInt32 = f.numOps ∧ SinterSlot.extensions ss = f.opExt then
      h.1 ▸ SinterFunc.fromSlots ss bytes f.opExt (by simp [ss,bytes]) h.2
    else .raw
  {f with opsSlab := bytes, decoded}

/-- Read back the relocated slots before publishing the semantic row.
This also covers foreign, noncanonical extension-word encodings. -/
def Body.relocate (cert : ByteArray) (e : Evidence) (dec : Evidence.decode cert = some e)
    (xs : List SinterSlot) (src : e.fn.decodeAllSlots = some xs)
    (ρ : UInt16 → UInt16) : Option Body := do
  let ys := xs.map (Opt.RuntimeSlice.rename ρ)
  let fn := relocatedFunc e.fn ys
  if dst : fn.decodeAllSlots = some ys then
    return ⟨cert,fn,(xs.filterMap callee).map fun i => (i,ρ i),by
      refine ⟨e,ρ,dec,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,?_⟩
      · intro pc
        rw [SinterFunc.getSlot?_eq_getElem? src,SinterFunc.getSlot?_eq_getElem? dst]
        exact List.getElem?_map
      · intro pc op id hop hid
        rw [SinterFunc.getSlot?_eq_getElem? src] at hop
        exact List.mem_map.mpr ⟨id,List.mem_filterMap.mpr ⟨op,List.mem_of_getElem? hop,hid⟩,rfl⟩⟩
  none

private def exported (l : Layout) (j : Nat) (n : KName) :
    Option {v // l.Exports j n v} := do
  let some ⟨k,hk⟩ := (l.origin j).attach | none
  let some ⟨u,hu⟩ := l.units[k.1]?.attach | none
  let some ⟨r,hr⟩ := (u.obj.interface.exports.find? fun x => x.name == n && x.slot == k.2).attach | none
  let some ⟨v,hv⟩ := (readExport r).attach | none
  have h : v.row = r := by
    simp only [readExport,Option.bind_eq_bind,Option.bind_eq_some_iff] at hv
    obtain ⟨env,_,hv⟩ := hv
    split at hv <;> try contradiction
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hv
    obtain ⟨_,_,_,_,rfl⟩ := hv
    rfl
  return ⟨v,by
    have e := List.find?_some hr
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    exact ⟨k,u,hk,hu,h.symm ▸ List.mem_of_find?_eq_some hr,by rw [h]; exact hv,
      h ▸ e.2,h ▸ e.1⟩⟩

private def target (l : Layout) (i : Nat) (u : Source) (x y : UInt16) :
    Option {_u : Unit // Target l i u x y} := do
  if h : x.toNat < processRuntime.size then
    if ok : l.rt.relocate? x.toNat = some y.toNat ∧ y.toNat < l.rt.rtCount then
      return ⟨(),.helper h ok.1 ok.2⟩
    none
  else
    match hs : u.obj.imports[x.toNat - processRuntime.size]? with
    | some s =>
      let ⟨v,hv⟩ ← exported l y.toNat s.name
      if ok : v.abi = s.abiSigHash ∧ v.decl.params.length = s.arity ∧
          (s.unfoldingHash.isEmpty = true ∨ Sha256.sha256 v.row.summary = s.unfoldingHash) then
        return ⟨(),.external s v (by omega) hs hv ok.1 ok.2.1 ok.2.2⟩
      none
    | none =>
      if ok : l.origin y.toNat = some (i,x.toNat - processRuntime.size - u.obj.imports.length) then
        have := List.getElem?_eq_none_iff.mp hs
        return ⟨(),.internal (by omega) ok⟩
      none

private theorem success {p : Prop} {a : Option {_u : Unit // p}} (h : a.isSome = true) : p :=
  (Option.isSome_iff_exists.mp h).choose.property

private def row (l : Layout) (m : SinterModule) (bodies : Array Body) (j : Nat) :
    Option {_u : Unit // l.Row m j} := do
  let some ⟨k,hk⟩ := (l.origin j).attach | none
  let some ⟨u,hu⟩ := l.units[k.1]?.attach | none
  let some ⟨p,hp⟩ := u.procedures[k.2]?.attach | none
  let some ⟨f,hf⟩ := m.funcs[j]?.attach | none
  let b ← bodies[j-l.rt.rtCount]?
  if ok : Opt.Dce.exactFuncEq b.fn f && Opt.Dce.byteArrayEq b.cert p.certificate &&
      b.calls.all (fun t => (target l k.1 u t.1 t.2).isSome) then
    return ⟨(),by
      obtain ⟨e,ρ,hd,rel,edges⟩ := b.valid
      simp only [Bool.and_eq_true,List.all_eq_true] at ok
      rw [Opt.Dce.byteArrayEq_eq ok.1.2] at hd
      rw [Opt.Dce.exactFuncEq_eq ok.1.1] at rel
      rw [u.indexed,List.getElem?_toArray] at hp
      exact ⟨k,u,p,e,f,ρ,hk,hu,hp,hd,hf,rel,fun pc op id get call =>
        success (ok.2 _ (edges pc op id get call))⟩⟩
  none

private def matchesAt (m : SinterModule) (j : Nat) (r : Export) : Bool :=
  match readExport r,m.funcs[j]? with
  | some v,some f => f.arity.toNat == v.decl.params.length && f.retTy == .i64
  | _,_ => false

private def bindings (l : Layout) (m : SinterModule) (indices : Std.HashMap Key Nat)
    (lookup : KName → Option Key) (i : Nat) (r : Export) : Bool :=
  lookup r.name == some (i,r.slot) &&
    indices[(i,r.slot)]?.all fun j => matchesAt m (l.rt.rtCount+j) r

private theorem binding_abi (l : Layout) (m : SinterModule) (indices : Std.HashMap Key Nat)
    (lookup : KName → Option Key)
    (hi : (List.range l.origins.size).all (fun j =>
      l.origins[j]?.any fun k => indices[k]? == some j) = true)
    (checks : ∀ i u r, l.units[i]? = some u → r ∈ u.obj.interface.exports →
      bindings l m indices lookup i r = true)
    (j : Nat) (name : KName) (v : ExportView) (e : l.Exports j name v) :
    ∃ f, m.funcs[j]? = some f ∧ f.arity.toNat = v.decl.params.length ∧ f.retTy = .i64 := by
  obtain ⟨k,u,hk,hu,hr,hv,slot,_⟩ := e
  unfold Layout.origin at hk
  split at hk <;> try contradiction
  rename_i bound
  have nj := (Array.getElem_of_getElem? hk).choose
  have inv := List.all_eq_true.mp hi _ (List.mem_range.mpr nj)
  simp only [hk,Option.any_some,beq_iff_eq] at inv
  have eq := (Bool.and_eq_true_iff.mp (checks _ _ _ hu hr)).2
  rw [slot,show (k.1,k.2) = k from rfl,inv,Option.all_some,Nat.add_sub_of_le (Nat.le_of_not_gt bound)] at eq
  unfold matchesAt at eq
  rw [hv] at eq
  cases h : m.funcs[j]? with
  | none => rw [h] at eq; contradiction
  | some f =>
    simp only [h,Bool.and_eq_true,beq_iff_eq] at eq
    exact ⟨f,rfl,eq⟩

def certify (l : Layout) (inputs : List ByteArray) (entry : KName) (m : SinterModule)
    (indices : Std.HashMap Key Nat) (lookup : KName → Option Key)
    (bodies : Array Body) : Option {_u : Unit // Installed l inputs entry m} := do
  let ⟨v,hv⟩ ← exported l m.entryFunc.toNat entry
  if hi : decide (m.funcs.size ≤ 65535) &&
      (List.range l.origins.size).all (fun j =>
      l.origins[j]?.any fun k => indices[k]? == some j) &&
      (List.range l.units.size).all (fun i => l.units[i]?.all fun u =>
        u.obj.interface.exports.all (bindings l m indices lookup i)) then
    have ⟨pair,providers⟩ := Bool.and_eq_true_iff.mp hi
    have ⟨bounded,hi⟩ := Bool.and_eq_true_iff.mp pair
    if h : l.units.toList.map Source.bytes == inputs &&
        l.rt.ir.funcs.size == l.rt.rtCount &&
        m.funcs.size == l.rt.rtCount + l.origins.size &&
        (List.range l.rt.rtCount).all (fun i =>
          match m.funcs[i]?,l.rt.ir.funcs[i]? with
          | some f,some g => Opt.Dce.exactFuncEq f g
          | _,_ => false) &&
        (List.range l.origins.size).all (fun i => (row l m bodies (l.rt.rtCount+i)).isSome) then
      return ⟨(),by
        simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
        have checks : ∀ i u r, l.units[i]? = some u → r ∈ u.obj.interface.exports →
            bindings l m indices lookup i r = true := by
          intro i u r hu hr
          have t := List.all_eq_true.mp providers i
            (List.mem_range.mpr (Array.getElem_of_getElem? hu).choose)
          rw [hu,Option.all_some] at t
          exact List.all_eq_true.mp t r hr
        refine ⟨h.1.1.1.1,h.1.1.1.2,?_,h.1.1.2,⟨v,hv⟩,?_,?_,⟨lookup,?_⟩,
          binding_abi l m indices lookup hi checks,of_decide_eq_true bounded⟩
        · intro j hj
          have q := h.1.2 j (List.mem_range.mpr hj)
          split at q <;> try contradiction
          rename_i f g hf hg
          rw [hf,hg,Opt.Dce.exactFuncEq_eq q]
        · rw [List.nodup_iff_eq_of_getElem_eq]
          intro a b ha hb he
          have aa := List.all_eq_true.mp hi a (List.mem_range.mpr ha)
          have bb := List.all_eq_true.mp hi b (List.mem_range.mpr hb)
          simp only [Array.getElem?_eq_getElem ha,Array.getElem?_eq_getElem hb,
            Option.any_some,beq_iff_eq] at aa bb
          exact Option.some.inj (aa.symm.trans ((congrArg (fun k => indices[k]?) he).trans bb))
        · intro j hj bound
          have sz := h.1.1.2
          have q := h.2 (j-l.rt.rtCount) (List.mem_range.mpr (by omega))
          rw [Nat.add_sub_of_le hj] at q
          exact success q
        · intro i u r hu hr
          exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (checks i u r hu hr)).1⟩
    none
  none

end Sinter.Object.ThinLink
