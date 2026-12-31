/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.Relocation
import Sinter.Cert.ThinLinkSound

/-! Reorder installed object procedures by origin. Object files have
their own local slot spaces. Relate them only at the operands actually
read by each row. The comparison uses decoded object certificates and
resolved imports, independently of native addresses and layout. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

namespace Sinter.Cert.Relocation
open Ir CompositionalLink LogicalRelation Object.ThinLink Frontend
open Opt.RuntimeSlice Opt.RuntimeSlice.Embedding
open Opt.CodeLayout (callee)

/-- Two object-local maps induce a global map when their destinations
agree at each call site. Other entries of the maps are irrelevant. -/
theorem join_rows {f g h : SinterFunc} {σ τ ρ : UInt16 → UInt16}
    (left : Renamed σ f g) (right : Renamed τ f h)
    (wire : ∀ pc op i, f.getSlot? pc = some op → callee op = some i → ρ (σ i) = τ i) :
    Row ρ h g := by
  refine ⟨right.regs.symm.trans left.regs,right.blocks.symm.trans left.blocks,
    right.args.symm.trans left.args,right.table.symm.trans left.table,?_⟩
  intro pc
  rw [right.slots,left.slots]
  cases eq : f.getSlot? pc with
  | none => rfl
  | some op =>
    cases op <;> try rfl
    all_goals simp only [Option.map_some,rename,wire pc _ _ eq rfl]

private def checkTargets (m : SinterModule) : Bool :=
  m.funcs.toList.all fun f => f.decodeAllSlots.any fun slots => slots.all fun op =>
    (callee op).all fun i => i.toNat < m.funcs.size

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1800000 in
private theorem runtime_targets (io : Bool) : checkTargets (runtimeSource io) = true := by
  cases io <;> decide +kernel

private theorem target_bound {m : SinterModule} (h : checkTargets m = true)
    {i : Nat} (ok : i < m.funcs.size) {pc op id}
    (fetch : m.funcs[i].getSlot? pc = some op) (calls : callee op = some id) :
    id.toNat < m.funcs.size := by
  have row := List.all_eq_true.mp h m.funcs[i] (by simp)
  obtain ⟨slots,dec,each⟩ := (Option.any_eq_true _ _).mp row
  rw [SinterFunc.getSlot?_eq_getElem? dec] at fetch
  have yes := List.all_eq_true.mp each _ (List.mem_of_getElem? fetch)
  simpa [calls] using yes

/-- The helper prefix is itself closed under calls. Prove it for
both complete runtime images, then reflect bounds through the real
pruning certificate. No user code can become a runtime call target. -/
theorem prefix_closed (l : Layout) (size : l.rt.ir.funcs.size = l.rt.rtCount) :
    ∀ (i : UInt16) (f : SinterFunc), l.rt.ir.funcs[i.toNat]? = some f →
      ∀ pc op id, f.getSlot? pc = some op → callee op = some id → id.toNat < l.rt.rtCount := by
  obtain ⟨io,roots,pruned⟩ := l.pruned
  have map := Opt.RuntimeSlice.embedding (Option.filter_eq_some_iff.mp pruned).2
  intro i f get pc op id fetch calls
  obtain ⟨ok,rfl⟩ := Array.getElem?_eq_some_iff.mp get
  rcases map i with ⟨_,bad⟩ | ⟨atF,_,row⟩
  · contradiction
  have slot := row.slots pc
  rw [fetch,Option.map_some] at slot
  have dst : callee (rename l.rt.original op) = some (l.rt.original id) := by
    cases op <;> cases calls <;> rfl
  have inside := target_bound (runtime_targets io) atF slot dst
  rw [← size]
  rcases map id with ⟨bad,_⟩ | ⟨_,atG,_⟩
  · contradiction
  exact atG

/-- Place each old ordinal in the new order. The marker for a missing
slot cannot alias a live target in a representable table. -/
def index (a b : Layout) (i : UInt16) : UInt16 :=
  if i.toNat < a.rt.rtCount then i else
    match a.origin i.toNat with
    | none => 65535
    | some k => (b.rt.rtCount + b.origins.toList.idxOf k).toUInt16

variable {a b : Layout} {inputs : List ByteArray} {entry : KName} {m n : SinterModule}

structure Reorder (a b : Layout) (inputs : List ByteArray) (entry : KName)
    (m n : SinterModule) : Prop where
  before : Object.ThinLink.Installed a inputs entry m
  after : Object.ThinLink.Installed b inputs entry n
  runtime : a.rt = b.rt
  keep : ∀ k ∈ a.origins.toList, k ∈ b.origins.toList

namespace Reorder
variable (h : Reorder a b inputs entry m n)
include h

private theorem unit_at {i : Nat} {u : Source} (hit : a.units[i]? = some u) :
    b.units[i]? = some u := by
  have same := congrArg (fun ds : List ByteArray => ds[i]?)
    (h.before.inputs_eq.trans h.after.inputs_eq.symm)
  simp only [List.getElem?_map,Array.getElem?_toList,hit,Option.map_some] at same
  obtain ⟨v,here,eq⟩ := Option.map_eq_some_iff.mp same.symm
  have : u = v := by
    obtain ⟨xs,x,ps,hx,hps⟩ := u
    obtain ⟨ys,y,qs,hy,hqs⟩ := v
    dsimp only at eq
    subst ys
    rw [hx] at hy
    cases hy
    subst ps qs
    rfl
  exact this.symm ▸ here

private theorem origin {i : UInt16} {k : Key} (hit : a.origin i.toNat = some k) :
    b.origin (index a b i).toNat = some k := by
  unfold Layout.origin at hit
  split at hit
  · contradiction
  rename_i outside
  have mem := h.keep k (by rw [← Array.getElem?_toList] at hit; exact List.mem_of_getElem? hit)
  have lt := List.idxOf_lt_length_iff.mpr mem
  rw [Array.length_toList] at lt
  have bound := h.after.bounded
  rw [h.after.size] at bound
  have src : a.origin i.toNat = some k := by simp [Layout.origin,outside,hit]
  rw [index,ite_eq_right outside,src]
  simp only [Layout.origin,Nat.toUInt16,UInt16.toNat_ofNat',Nat.mod_eq_of_lt (by omega :
    b.rt.rtCount + b.origins.toList.idxOf k < 2^16),Nat.not_lt.mpr (Nat.le_add_right _ _),
    ↓reduceIte,Nat.add_sub_cancel_left]
  rw [← Array.getElem?_toList,List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr mem),
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)]

private theorem export_at {i : UInt16} {name v} (hit : a.Exports i.toNat name v) :
    b.Exports (index a b i).toNat name v := by
  obtain ⟨k,u,old,src,data⟩ := hit
  exact ⟨k,u,h.origin old,h.unit_at src,data⟩

private theorem target_at {i u old j} (edge : Target a i u old j) :
    Target b i u old (index a b j) := by
  cases edge with
  | helper bound get inside =>
    have eq : index a b j = j := by simp [index,inside]
    rw [eq]
    rw [h.runtime] at get inside
    exact .helper bound get inside
  | external s v le sym ex abi arity unfoldOk =>
    exact .external s v le sym (h.export_at ex) abi arity unfoldOk
  | internal le orig => exact .internal le (h.origin orig)

private theorem user {i : UInt16} (old : a.rt.rtCount ≤ i.toNat) (ok : i.toNat < m.funcs.size) :
    ∃ t, n.funcs[(index a b i).toNat]? = some t ∧
      t.name = m.funcs[i.toNat].name ∧ Row (index a b) t m.funcs[i.toNat] := by
  obtain ⟨k,u,p,e,f,σ,atK,atU,atP,dec,atF,left,edges⟩ := h.before.rows _ old ok
  have k' := h.origin (i := i) atK
  obtain ⟨low,small⟩ := h.after.origin_bound k'
  obtain ⟨l,v,q,d,g,τ,atL,atV,atQ,dec',atG,right,links⟩ :=
    h.after.rows _ low small
  rw [k'] at atL
  cases atL
  rw [h.unit_at atU] at atV
  cases atV
  rw [atP] at atQ
  cases atQ
  rw [dec] at dec'
  cases dec'
  rw [Array.getElem?_eq_getElem ok] at atF
  cases atF
  refine ⟨_,atG,right.name.symm.trans left.name,join_rows left right ?_⟩
  intro pc op id slot cal
  exact h.after.target_unique (h.target_at (edges pc op id slot cal)) (links pc op id slot cal)

private theorem helper {i : UInt16} (low : i.toNat < a.rt.rtCount) (ok : i.toNat < m.funcs.size) :
    ∃ t, n.funcs[(index a b i).toNat]? = some t ∧
      t.name = m.funcs[i.toNat].name ∧ Row (index a b) t m.funcs[i.toNat] := by
  have get := (h.before.helpers _ low).symm.trans (Array.getElem?_eq_getElem ok)
  have dst := h.after.helpers i.toNat (h.runtime ▸ low)
  rw [← h.runtime,get] at dst
  have ix : index a b i = i := by simp [index,low]
  rw [ix]
  refine ⟨_,dst,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro pc
  cases hit : m.funcs[i.toNat].getSlot? pc with
  | none => rfl
  | some op =>
    cases op <;> try rfl
    all_goals
      have lt := prefix_closed a h.before.prefixSize i _ get pc _ _ hit rfl
      simp only [Option.map_some,rename,index,lt,↓reduceIte]

private theorem absent {i : UInt16} (miss : ¬i.toNat < m.funcs.size) :
    ¬(index a b i).toNat < n.funcs.size := by
  rw [h.before.size] at miss
  have no : a.origin i.toNat = none := by
    rw [Layout.origin,ite_eq_right (by omega)]
    exact Array.getElem?_eq_none (by omega)
  rw [index,ite_eq_right (by omega),no]
  exact Nat.not_lt_of_ge h.after.bounded

private theorem found {i : UInt16} (ok : i.toNat < m.funcs.size) :
    ∃ t, n.funcs[(index a b i).toNat]? = some t ∧
      t.name = m.funcs[i.toNat].name ∧ Row (index a b) t m.funcs[i.toNat] :=
  if low : i.toNat < a.rt.rtCount then h.helper low ok
  else h.user (Nat.le_of_not_gt low) ok

theorem embedding :
    Embedding (index a b) m n := by
  intro i
  by_cases ok : i.toNat < m.funcs.size
  · obtain ⟨t,get,_,row⟩ := h.found ok
    obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp get
    exact .inr ⟨bound,ok,row⟩
  exact .inl ⟨h.absent ok,ok⟩

theorem dispatcher (i : UInt16) : Dispatcher (index a b) (closedEnv m) (closedEnv n) i := by
  unfold Dispatcher
  simp only [closedEnv]
  by_cases ok : i.toNat < m.funcs.size
  · obtain ⟨t,get,name,_⟩ := h.found ok
    simp [get,ok,name]
  simp [ok,h.absent ok]

theorem entry_slot : index a b m.entryFunc = n.entryFunc := by
  obtain ⟨v,left⟩ := h.before.entrypoint
  obtain ⟨u,right⟩ := h.after.entrypoint
  exact UInt16.toNat_inj.mp (h.after.exports_unique _ _ _ _ _ (h.export_at left) right)

/-- The checked slot correspondence transports executions for any
budget, including allocation, traps and nonempty observation logs. -/
theorem eval (fuel : Nat) (xs : List UInt64) (vs : Array ArenaView) :
    evalModule fuel n xs vs = (evalModule fuel m xs vs).map (outcome (index a b)) :=
  h.embedding.eval h.entry_slot fuel xs vs

theorem export_linked {C : Language} {spec : BoundarySig}
    (body : LogicalRelation.Linked {C with machine := closedEnv m} m spec) :
    LogicalRelation.Linked (language C (closedEnv n) (index a b)) n (boundary (index a b) spec) :=
  Relocation.linked h.embedding (h.dispatcher _) body

end Reorder
/-- A successful object link yields a physical layout. Verify semantic
components once at a reference order of these same objects. Subsequent
orders can include additional users. They need neither the old slots
nor a new proof of the caller contracts at the physical addresses. -/
theorem thinLink_reorder {abi : EntryABI} {img : Image}
    (link : linkMods abi inputs entry = some img) :
    checkModuleWf img.ir = true ∧ ∃ b : Layout, Object.ThinLink.Installed b inputs entry img.ir ∧
      ∀ (a : Layout) (m : SinterModule), Object.ThinLink.Installed a inputs entry m →
        a.rt = b.rt → (∀ k ∈ a.origins.toList, k ∈ b.origins.toList) →
        (∀ fuel xs vs, evalModule fuel img.ir xs vs =
          (evalModule fuel m xs vs).map (outcome (index a b))) ∧
        ∀ (C : Language) (As : List Interface), (∀ A ∈ As, Verified C A) →
          Compatible C (As.flatMap Interface.imports) (As.flatMap Interface.exports) →
          checkInstalled m (As.map Interface.component) = true →
          ∀ s ∈ As.flatMap Interface.exports,
            LogicalRelation.Linked (language C (closedEnv img.ir) (index a b)) img.ir
              (boundary (index a b) s) := by
  obtain ⟨b,after⟩ := linkMods_linked link
  refine ⟨thinLink_wf link,b,after,?_⟩
  intro a m before runtime keep
  have move : Reorder a b inputs entry m img.ir := ⟨before,after,runtime,keep⟩
  refine ⟨move.eval,?_⟩
  intro C As checked wire rows s hs
  exact move.export_linked (checkInstalled_sound checked wire rows s hs)

end Sinter.Cert.Relocation
