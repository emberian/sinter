/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.OpenWorldLink

/-!
# Linking while imports remain open

The loader removes every import for which it finds an equal external
signature. To perform that cut in the logical relation we must also
justify the imported call contract. Other contracts stay in the open
interface, with their original order and multiplicity. Link order need
not be a topological order, even within a mutually recursive group.
-/

set_option autoImplicit false
namespace Sinter.Cert.LogicalRelation
open Sinter.Ir Sinter.Perceus Sinter.Cert.CompositionalLink Sinter.Ir.Slab

variable {A B : Interface} {C : Language}

/-- At each ABI match the provider must justify the imported call.
Suppliers may prove stronger contracts than their clients require. -/
def Compatible (C : Language) (imports exports : List BoundarySig) :=
  ∀ t ∈ imports, ∀ s ∈ exports, s.abi = t.abi →
    ∀ e k, Calls { C with machine := e } k s → Calls { C with machine := e } k t

theorem Compatible.of_eq {ins outs : List BoundarySig}
    (agree : ∀ t ∈ ins, ∀ s ∈ outs, s.abi = t.abi → s = t) :
    Compatible C ins outs := by
  intro t ht s hs eq
  rw [agree t ht s hs eq]
  exact fun _ _ h => h

def Interface.merge (A B : Interface) : Interface :=
  { component := CompositionalLink.merge A.component B.component
    imports := (A.imports ++ B.imports).filter fun t =>
      !(A.component.exports ++ B.component.exports).contains t.abi
    exports := A.exports ++ B.exports }

/-- The induction hypothesis handles internal edges only. On an external
edge the original smaller-fuel assumption remains available unchanged. -/
theorem Verified.merge (left : Verified C A) (right : Verified C B)
    (wire : Compatible C (A.imports ++ B.imports) (A.exports ++ B.exports)) :
    Verified C (A.merge B) := by
  have outs : (A.exports ++ B.exports).map BoundarySig.abi =
      A.component.exports ++ B.component.exports := by
    rw [List.map_append, left.outputs, right.outputs]
  constructor
  · unfold Interface.merge CompositionalLink.merge
    dsimp only
    rw [← left.inputs, ← right.inputs, ← List.map_append, List.filter_map]
    rfl
  · simpa [Interface.merge, CompositionalLink.merge, OpenComponent.exports] using outs
  · intro s hs
    exact (List.mem_append.mp hs).elim (left.abi s) (right.abi s)
  intro e installed fuel
  have a : Installed A.component e := fun d h => installed d (List.mem_append_left _ h)
  have b : Installed B.component e := fun d h => installed d (List.mem_append_right _ h)
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro ext s hs
    have imports (j) (lt : j < fuel) (t) (ht : t ∈ A.imports ++ B.imports) :
        Calls { C with machine := e } j t := by
      by_cases found : t.abi ∈ A.component.exports ++ B.component.exports
      · rw [← outs] at found
        obtain ⟨u,hu,eq⟩ := List.mem_map.mp found
        exact wire t ht u hu eq e j
          (ih j lt (fun i hi => ext i (Nat.lt_trans hi lt)) u hu)
      · exact ext j lt t (List.mem_filter.mpr ⟨ht, by simp [found]⟩)
    rcases List.mem_append.mp hs with l | r
    · exact left.bodies e a fuel (fun j lt t ht =>
        imports j lt t (List.mem_append_left _ ht)) s l
    · exact right.bodies e b fuel (fun j lt t ht =>
        imports j lt t (List.mem_append_right _ ht)) s r

/-- Closing a component discharges all residual call assumptions, also
for entry with a nonempty high register bank. -/
theorem Verified.close_calls {m : SinterModule} (ok : Verified C A)
    (close : closeComponent A.component = .ok m) (fuel : Nat) :
    ∀ s ∈ A.exports, Calls { C with machine := closedEnv m } fuel s := by
  obtain ⟨empty,_,adm⟩ := seal_sound close
  have none : A.imports = [] := List.map_eq_nil_iff.mp (ok.inputs.trans empty)
  have installed : Installed A.component (closedEnv m) := by
    rintro ⟨s,f⟩ hd
    exact body_at adm s f hd
  exact ok.bodies _ installed fuel (by simp [none])

/-- An all-fuel call proof for the chosen physical slot suffices for
external execution. The final image may also contain unrelated code. -/
theorem Linked.of_calls {m : SinterModule} {s : BoundarySig} (abi : ABIValid s)
    (calls : ∀ fuel, Calls { C with machine := closedEnv m } fuel s) :
    Linked { C with machine := closedEnv m } m s := by
  refine ⟨abi, ?_⟩
  intro fuel credit vs xs F W args
  obtain ⟨st,U,out,init,trace,post⟩ :=
    calls fuel credit vs xs F W #[] args
  have path := trace.path
  refine ⟨st, U, out, init, trace, ?_, post, path.summary.2.2.1, path.summary.2.2.2.2,
    fun _ _ _ a i => path.survives a i⟩
  rw [← eval_closed, eval_start, init]
  exact trace.run

/-- A verified interface can be sealed directly, including a singleton. -/
theorem Verified.close {m : SinterModule} (ok : Verified C A)
    (close : closeComponent A.component = .ok m) :
    checkModuleWf m = true ∧ m.entryFunc = A.component.entry ∧
    ∀ s ∈ A.exports, Linked { C with machine := closedEnv m } m s := by
  obtain ⟨_,entry,adm⟩ := seal_sound close
  refine ⟨adm.wf, entry, ?_⟩
  intro s hs
  exact .of_calls (C := C) (ok.abi s hs) (fun fuel => ok.close_calls close fuel s hs)

/-! ## Iterated linking -/

/-- Execute the production linker once per additional component. -/
def linkMany (root : OpenComponent) : List OpenComponent → Except LinkError OpenComponent
  | [] => .ok root
  | next :: rest =>
    match linkComponents root next with
    | .error err => .error err
    | .ok c => linkMany c rest

def Interface.mergeMany (root : Interface) (rest : List Interface) : Interface :=
  rest.foldl Interface.merge root

variable {root : Interface} {rest : List Interface} {c : OpenComponent}

theorem Interface.mergeMany_exports (root : Interface) (rest : List Interface) :
    (root.mergeMany rest).exports = (root :: rest).flatMap Interface.exports := by
  induction rest generalizing root with
  | nil => simp [mergeMany]
  | cons next rest ih =>
    change ((root.merge next).mergeMany rest).exports = _
    rw [ih]
    simp [Interface.merge, List.append_assoc]

private theorem merge_inputs {s : BoundarySig} {next : Interface}
    (hs : s ∈ (root.merge next :: rest).flatMap Interface.imports) :
    s ∈ (root :: next :: rest).flatMap Interface.imports := by
  simp only [List.flatMap_cons, List.mem_append] at hs ⊢
  rcases hs with h | h
  · exact (List.mem_append.mp (List.mem_filter.mp h).1).imp_right Or.inl
  · exact .inr (.inr h)

/-- After at least one link, the residual list is exactly the filter
of all original imports by all definitions, in order. Without a link,
even self-imports remain, as in the executable loader. -/
theorem Interface.mergeMany_imports (root next : Interface) (rest : List Interface) :
    (root.mergeMany (next :: rest)).imports =
      ((root :: next :: rest).flatMap Interface.imports).filter fun t =>
        !((root :: next :: rest).flatMap (·.component.exports)).contains t.abi := by
  induction rest generalizing root next with
  | nil => simp only [mergeMany, List.foldl_cons, List.foldl_nil, Interface.merge,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
  | cons a rest ih =>
    change ((root.merge next).mergeMany (a :: rest)).imports = _
    rw [ih]
    have out : (root.merge next).component.exports =
        root.component.exports ++ next.component.exports := by
      simp [Interface.merge, CompositionalLink.merge, OpenComponent.exports]
    simp only [List.flatMap_cons, out]
    simp only [Interface.merge, List.append_assoc,
      List.filter_append, List.filter_filter]
    have drop (t : BoundarySig) (more : List ExternSig) :
        (!(root.component.exports ++ (next.component.exports ++ more)).contains t.abi &&
          !(root.component.exports ++ next.component.exports).contains t.abi) =
        !(root.component.exports ++ (next.component.exports ++ more)).contains t.abi := by
      simp only [List.contains_append]
      cases root.component.exports.contains t.abi <;>
        cases next.component.exports.contains t.abi <;> simp
    simp only [drop]

theorem Interface.mergeMany_inputs {s : BoundarySig}
    (hs : s ∈ (root.mergeMany rest).imports) : s ∈ (root :: rest).flatMap Interface.imports := by
  cases rest with
  | nil => simp [mergeMany] at hs ⊢; exact hs
  | cons next rest =>
    rw [mergeMany_imports] at hs
    exact (List.mem_filter.mp hs).1

/-- No new ABI obligations are introduced at an unresolved boundary. -/
theorem Interface.mergeMany_abi
    (valid : ∀ A ∈ root :: rest, ∀ s ∈ A.imports, ABIValid s) :
    ∀ s ∈ (root.mergeMany rest).imports, ABIValid s := by
  intro s hs
  obtain ⟨A,hA,h⟩ := List.mem_flatMap.mp (mergeMany_inputs hs)
  exact valid A hA s h

theorem Verified.mergeMany
    (checked : ∀ A ∈ root :: rest, Verified C A)
    (wire : Compatible C ((root :: rest).flatMap Interface.imports)
      ((root :: rest).flatMap Interface.exports)) :
    Verified C (root.mergeMany rest) := by
  induction rest generalizing root with
  | nil => exact checked root (by simp)
  | cons next rest ih =>
    apply ih (root := root.merge next)
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | h
      · refine (checked root (by simp)).merge (checked next (by simp)) ?_
        intro t ht s hs
        apply wire t _ s _
        · simp only [List.flatMap_cons, List.mem_append] at ht ⊢
          exact ht.imp_right Or.inl
        · simp only [List.flatMap_cons, List.mem_append] at hs ⊢
          exact hs.imp_right Or.inl
      · exact checked A (by simp [h])
    · intro t ht s hs
      apply wire t (merge_inputs ht) s _
      simpa [Interface.merge,List.append_assoc] using hs

/-- The executable link agrees with the logical fold. In particular the
private arenas of all original components are pairwise disjoint. -/
theorem linkMany_sound
    (link : linkMany root.component (rest.map Interface.component) = .ok c) :
    c = (root.mergeMany rest).component ∧ c.entry = root.component.entry ∧
    (root :: rest).Pairwise (fun a b =>
      ∀ i ∈ a.component.privateArenas, i ∉ b.component.privateArenas) := by
  induction rest generalizing root with
  | nil =>
    simp only [List.map_nil, linkMany, Except.ok.injEq] at link
    subst c
    exact ⟨rfl,rfl,by simp⟩
  | cons next rest ih =>
    simp only [List.map_cons, linkMany] at link
    cases h : linkComponents root.component next.component with
    | error err => rw [h] at link; contradiction
    | ok merged =>
      rw [h] at link
      obtain ⟨rfl,_,_,_,apart⟩ := link_sound h
      obtain ⟨eq,entry,disjoint⟩ := ih (root := root.merge next) link
      obtain ⟨fresh,pairwise⟩ := List.pairwise_cons.mp disjoint
      refine ⟨eq,entry,List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,pairwise⟩⟩⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact apart
        · exact fun i hi => fresh a h i (List.mem_append_left _ hi)
      · exact fun a ha i hi => fresh a ha i (List.mem_append_right _ hi)

theorem open_world_link_many_sound {m : SinterModule}
    (checked : ∀ A ∈ root :: rest, Verified C A)
    (wire : Compatible C ((root :: rest).flatMap Interface.imports)
      ((root :: rest).flatMap Interface.exports))
    (link : linkMany root.component (rest.map Interface.component) = .ok c)
    (close : closeComponent c = .ok m) :
    checkModuleWf m = true ∧ m.entryFunc = root.component.entry ∧
    (root :: rest).Pairwise (fun a b =>
      ∀ i ∈ a.component.privateArenas, i ∉ b.component.privateArenas) ∧
    ∀ s ∈ (root :: rest).flatMap Interface.exports,
      Linked { C with machine := closedEnv m } m s := by
  obtain ⟨rfl,entry,disjoint⟩ := linkMany_sound link
  obtain ⟨wf,start,calls⟩ := (Verified.mergeMany checked wire).close close
  rw [Interface.mergeMany_exports] at calls
  exact ⟨wf,start.trans entry,disjoint,calls⟩

/-! ## Calling an open import by a tail instruction -/

/-- At a tail site with no saved continuations or observations, a callee
contract suffices for any actual register list. The callee may itself
use a host handler. Its entry shape follows from the call contract. -/
theorem Calls.tailCall {s : BoundarySig} {fuel credit : Nat} {vs F W}
    {st : ExecState} {f : SinterFunc} {off count tok} {actual : List VReg}
    (call : Calls C fuel s)
    (args : Enter (ValRel C (credit + fuel)) s.params vs (actual.map (rdReg st.regs)) F W)
    (code : C.machine.code.funcs[st.funcId.toNat]? = some f)
    (localCode : C.machine.handlers st.funcId = none)
    (block : st.blkId.toNat < f.blocks.size)
    (op : f.getSlot? st.pc.toNat = some (.tailCall s.abi.slot off count tok))
    (read : f.getArgs off count = some actual)
    (frames : st.frames = []) (arenas : st.arenas = W.views) (snaps : st.snaps = []) :
    ExpRel C credit s.result F W (fuel+1) (s.source fuel vs) (some st) := by
  have allowed : Allowed W W C.machine st := by
    simp [Allowed, current, code, op]
  have idle : Transition F W W :=
    ⟨args.heap,args.heap,args.frame,args.frame,.refl ..,.inl rfl,
      fun _ => ⟨rfl,rfl⟩, fun _ l n => (n l).elim⟩
  have enter := call credit vs (actual.map (rdReg st.regs)) F W
  obtain ⟨_,_,_,ready,_⟩ := enter #[] args
  unfold start at ready
  cases h : C.machine.code.funcs[s.abi.slot.toNat]? with
  | none => simp [h] at ready
  | some g =>
    by_cases hb : 0 < g.blocks.size
    · cases rs : g.getArgs g.blocks[0].paramsOff g.blocks[0].paramsCnt with
      | none => simp [h,hb,rs] at ready
      | some regs =>
        let bank := bindParamsHi g.numRegs.toNat (Array.replicate g.numRegs.toNat 0)
          regs (actual.map (rdReg st.regsHi))
        obtain ⟨t,U,out,init,trace,post⟩ := enter bank args
        refine ⟨st,U,out,rfl,.next arenas ?_ allowed (.inl rfl) idle trace,post⟩
        have len : regs.length = actual.length := by
          apply Classical.byContradiction; intro ne
          simp [h,hb,rs,ne] at ready
        simp [start,h,hb,rs,len] at init
        subst t
        obtain ⟨hf,ef⟩ := getElem?_eq_some_iff.mp code
        obtain ⟨hg,eg⟩ := getElem?_eq_some_iff.mp h
        simp only [Environment.tick,localCode,stepState,stepWith,hf,ef,block,op,hg,eg,hb,
          read,rs,↓reduceDIte,frames,arenas,snaps]
        rfl
    · simp [h,hb] at ready

/-- A one-argument tail wrapper. The parameter may be borrowed or owned. -/
def forwardBody (name : String) (target : UInt16) : SinterFunc :=
  SinterFunc.ofSlots name 1 .i64 #[.i64,.tok] #[⟨0,1,0,1,1⟩]
    #[.tailCall target 0 1 1] #[0]

def Interface.forwarder (out dep : BoundarySig) : Interface :=
  ⟨⟨[dep.abi], [(out.abi,forwardBody out.abi.name dep.abi.slot)], [], out.abi.slot⟩,
    [dep], [out]⟩

theorem Verified.forwarder {out dep : BoundarySig} {p : Param}
    (abi : ABIValid out) (unary : out.params = [p]) (params : out.params = dep.params)
    (result : out.result = dep.result)
    (source : ∀ e credit k vs xs F W,
      Enter (ValRel { C with machine := e } (credit+k)) dep.params vs xs F W →
      out.source k vs = match k with
        | 0 => none
        | j+1 => dep.source j vs) :
    Verified C (.forwarder out dep) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact abi
  intro e installed fuel imp s hs
  have eq : s = out := List.mem_singleton.mp hs
  subst s
  intro credit vs xs F W hi args
  have shape : ∃ x, xs = [x] := by
    have rel := args.argsRel
    rw [unary] at rel
    cases rel with
    | cons _ tail => cases tail; exact ⟨_,rfl⟩
  obtain ⟨x,rfl⟩ := shape
  rw [params] at args
  let f := forwardBody out.abi.name dep.abi.slot
  obtain ⟨code,hn⟩ := installed (out.abi,f) (List.mem_cons_self ..)
  change e.code.funcs[out.abi.slot.toNat]? = some f at code
  let st : ExecState := ⟨out.abi.slot,0,0,#[x,0],hi,[],W.views,[]⟩
  have init : start e out.abi.slot [x] hi W.views = some st := by
    unfold start
    rw [code]
    rfl
  change ExpRel _ _ _ _ _ _ _ (start e out.abi.slot [x] hi W.views)
  rw [init, source e credit fuel _ _ _ _ args, result]
  cases fuel with
  | zero => exact ⟨_,W,none,rfl,.timeout rfl args.heap args.frame,trivial⟩
  | succ k =>
    have sub : Enter (ValRel { C with machine := e } (credit+k))
        dep.params vs [x] F W :=
      ⟨args.heap,args.frame,
        (heap_mono ⟨args.heap,args.argsRel⟩ (future_refl _) args.heap (by omega)).2,
        args.transfer,args.lend⟩
    have call := imp k (Nat.lt_succ_self k) dep (List.mem_cons_self ..)
    have block : (0 : UInt16).toNat < f.blocks.size := Nat.zero_lt_succ 0
    have decoded : f.decodeAllSlots = some [.tailCall dep.abi.slot 0 1 1] := rfl
    have op := SinterFunc.getSlot?_of_decode decoded 0 (Nat.zero_lt_succ 0)
    exact call.tailCall (st := st) (actual := [0]) (off := 0) (count := 1) (tok := 1)
      (f := f) (credit := credit) (vs := vs) (F := F) (W := W)
      sub code hn block op rfl rfl rfl rfl

namespace Example
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

def relayABI : ExternSig := { passABI with slot := 2, name := "relay" }

/-- A client may describe the imported operation directly on scalar
payloads. No code or names from the provider appear in this contract. -/
def relayInput : BoundarySig :=
  ⟨passABI, [(.box .word64,.borrowed)], .word64, fun k vs =>
    match k, vs with
    | _+3, [.scalar x] => some (.scalar x)
    | _, _ => none⟩

def relaySource : List AnfFunDecl :=
  source ++ [{ name := "relay", params := [(0,.borrowed)], body := .tailCall 1 [.var 0] }]

def relaySpec : BoundarySig :=
  { relayInput with abi := relayABI, source := fun fuel vs =>
      evalPureModule fuel ⟨relaySource, 2⟩ (vs.map fun x => .ctor 0 [x]) }

def relay : Interface := .forwarder relaySpec relayInput

private theorem payload {n vs xs F W}
    (args : Enter (ValRel C n) relayInput.params vs xs F W) :
    ∃ x p, vs = [.scalar x] ∧ xs = [p] := by
  have rel := args.argsRel
  change VectorRel _ _ [.box .word64] _ _ at rel
  cases rel with
  | cons h tail =>
    cases tail
    rw [ValRel] at h
    obtain ⟨x,_,rfl,_⟩ := (h W (future_refl W)).1
    exact ⟨x,_,rfl,rfl⟩

/-- The contracts differ on inputs outside the relation. Substitution is
justified by the actual entry condition, even at logical index zero. -/
theorem relay_substitution :
    relayInput.source 3 [.ctor 0 []] ≠ (spec passABI).source 3 [.ctor 0 []] ∧
    ∀ k, Calls C k (spec passABI) → Calls C k relayInput := by
  refine ⟨by intro h; contradiction, ?_⟩
  intro k supplied credit vs xs F W hi args
  obtain ⟨x,p,rfl,rfl⟩ := payload args
  have eq : relayInput.source k [.scalar x] = (spec passABI).source k [.scalar x] := by
    match k with
    | 0 | 1 | 2 | _+3 => rfl
  rw [eq]
  exact supplied credit _ _ _ _ hi args

theorem relay_verified (C : Language) : Verified C relay := by
  unfold relay
  refine Verified.forwarder ⟨rfl,rfl⟩ (p := (.box .word64,.borrowed)) rfl rfl rfl ?_
  intro e credit k vs xs F W args
  obtain ⟨x,p,rfl,rfl⟩ := payload args
  match k with
  | 0 | 1 | 2 | 3 | _+4 => rfl

private theorem relay_wire (C : Language) :
    Compatible C [relayInput,spec readABI] [relaySpec,spec passABI,spec readABI] := by
  intro t ht s hs eq e k
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht hs
  rcases ht with rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> try contradiction
  · exact relay_substitution.2 k
  · exact id

/-- Linking the two callers discharges the abstract forwarder contract.
The physical linker and the open proof both retain the unbox import. -/
theorem relay_open (C : Language) :
    linkComponents relay.component client.component = .ok (relay.merge client).component ∧
    closeComponent (relay.merge client).component = .error .unresolved ∧
    (relay.merge client).imports = [spec readABI] ∧
    (∀ s ∈ (relay.merge client).imports, ABIValid s) ∧
    Verified C (relay.merge client) := by
  refine ⟨rfl, rfl, rfl, ?_, (relay_verified C).merge (client_verified C) ?_⟩
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨rfl,rfl⟩
  · exact fun t ht s hs => relay_wire C t ht s (List.mem_append_left [spec readABI] hs)

def relayLinked := (relay.mergeMany [client,provider]).component
def relayProgram := image relayLinked

theorem relay_linked (C : Language) :
    Linked { C with machine := closedEnv relayProgram } relayProgram relaySpec := by
  have checked : ∀ A ∈ [relay,client,provider], Verified C A := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro A (rfl | rfl | rfl)
    · exact relay_verified C
    · exact client_verified C
    · exact reader_verified C
  have link : linkMany relay.component [client.component,provider.component] = .ok relayLinked := rfl
  have close : closeComponent relayLinked = .ok relayProgram := rfl
  exact (open_world_link_many_sound checked (relay_wire C) link close).2.2.2 _
    (List.mem_cons_self ..)

/-- Read the high-bit payload through both callers and recover the loan. -/
theorem relay_high_bit :
    ∃ views snaps,
      evalModule 4 relayProgram [128] localHeap.views = some (.returned bits views snaps) ∧
      ∃ v, views[0]? = some v ∧ v.basePtr = localHeap.heap.basePtr ∧
        ∀ off, off < 16 → v.bytes[128 + off]? = localHeap.heap.bytes[128 + off]? := by
  obtain ⟨_,U,out,_,trace,ev,post,ok,_,_⟩ :=
    (relay_linked language).execution 4 1 _ _ _ _ (admitted _ 5)
  change evalModule 4 relayProgram [128] localHeap.views = out at ev
  change Answer _ .word64 borrow localHeap U (some (.scalar bits)) out at post
  match out with
  | none | some (.next _) | some (.trapped ..) => contradiction
  | some (.returned y views snaps) =>
    obtain ⟨rfl,_,tt⟩ := post
    have result := observe_word tt
    subst y
    have a : localHeap.At 128 (box none) := by simp [World.At,localHeap,world]
    have pin : Pinned borrow 128 (box none) := .inr (by decide)
    obtain ⟨_,_,_,read⟩ := nonmoving_ffi_borrow_sound trace.path a pin
    refine ⟨_,_,ev,_,ok.arena,trace.path.summary.2.2.2.2.base.symm,?_⟩
    intro off ho
    obtain ⟨_,_,_,old,new⟩ := read off ho
    exact new.trans old.symm

/-! ### An ABI-compatible but divergent implementation

Instead of reading the word at slot zero, tail-call the relay. This
closes a three-way cycle. All three procedures can be verified against
the cyclic source, but the original client's reader contract will fail.
-/
namespace Cycle

def source : List AnfFunDecl :=
  [{ name := "unbox", params := [(0,.borrowed)], body := .tailCall 2 [.var 0] },
   { name := "forward", params := [(0,.borrowed)], body := .tailCall 0 [.var 0] },
   { name := "relay", params := [(0,.borrowed)], body := .tailCall 1 [.var 0] }]

def contract (a : ExternSig) : BoundarySig :=
  { relayInput with abi := a, source := fun k vs =>
      evalPureModule k ⟨source, a.slot.toNat⟩ (vs.map fun x => .ctor 0 [x]) }

def first := Interface.forwarder (contract readABI) (contract relayABI)
def second := Interface.forwarder (contract relayABI) (contract passABI)
def third := Interface.forwarder (contract passABI) (contract readABI)
def group := first.mergeMany [second,third]
def program := image group.component

theorem verified (C : Language) : Verified C group := by
  unfold group
  apply Verified.mergeMany
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro A (rfl | rfl | rfl)
    all_goals
      simp only [first,second,third]
      refine Verified.forwarder ⟨rfl,rfl⟩ (p := (.box .word64,.borrowed)) rfl rfl rfl ?_
      intro e credit k vs xs F W args
      obtain ⟨x,p,rfl,rfl⟩ := payload args
      cases k <;> rfl
  · apply Compatible.of_eq
    intro t ht s hs eq
    change t ∈ [contract relayABI,contract passABI,contract readABI] at ht
    change s ∈ [contract readABI,contract relayABI,contract passABI] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht hs
    rcases ht with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> first | rfl | contradiction

theorem assembled :
    linkMany first.component [second.component,third.component] = .ok group.component ∧
    closeComponent group.component = .ok program := ⟨rfl,rfl⟩

private theorem timeout (k : Nat) (x : UInt64) :
    (contract readABI).source k [.scalar x] = none ∧
    (contract relayABI).source k [.scalar x] = none ∧
    (contract passABI).source k [.scalar x] = none := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih => exact ⟨ih.2.1,ih.2.2,ih.1⟩

/-- At every finite fuel the cyclic execution is safe through timeout. -/
theorem runs (k : Nat) :
    evalModule k program [128] localHeap.views = none ∧
    ∃ st U, start (closedEnv program) 0 [128] #[] localHeap.views = some st ∧
      Trace (closedEnv program) borrow k st localHeap U none ∧ Preserves borrow localHeap U := by
  have linked := ((verified language).close assembled.2).2.2 (contract readABI)
    (List.mem_cons_self ..)
  obtain ⟨st,U,out,init,trace,ev,post,_,keep,_⟩ :=
    linked.execution k 0 _ _ _ _ (admitted _ (0+k))
  rw [(timeout k bits).1] at post
  cases out with
  | none => exact ⟨ev,st,U,init,trace,keep⟩
  | some out => contradiction

/-- Physical agreement and valid types cannot turn a timeout into a return. -/
theorem wrong_reader (C : Language) :
    (contract readABI).abi = (spec readABI).abi ∧ ABIValid (contract readABI) ∧
    ¬ Compatible C [spec readABI] [contract readABI] := by
  refine ⟨rfl, ⟨rfl,rfl⟩, ?_⟩
  intro wire
  have supplied := (verified C).close_calls assembled.2 2 (contract readABI) (List.mem_cons_self ..)
  have bad := wire _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) rfl _ _ supplied
  obtain ⟨st,U,out,init,trace,post⟩ := bad 0 _ _ _ _ #[] (admitted _ 2)
  have eq : evalModule 2 program [128] localHeap.views = out := by
    change evalModule 2 { program with entryFunc := (spec readABI).abi.slot } _ _ = out
    rw [← eval_closed, eval_start, init]
    exact trace.run
  rw [(runs 2).1] at eq
  subst out
  change Answer _ .word64 _ _ _ (some (.scalar bits)) none at post
  contradiction

end Cycle
end Example
end Sinter.Cert.LogicalRelation
