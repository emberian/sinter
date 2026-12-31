/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CheckNative

/-! Cache the checked rows of a linked runtime template. Target addresses
include the heap entry adjustment. The inlined retain call also depends
on the identity of the callee, even when its address is unchanged. -/
set_option autoImplicit false
namespace Sinter.Cert.Replay
open Sinter.Ir Sinter.Backend Sinter.Backend.X64 Sinter.Backend.Arm64

private def callee : SinterSlot → Option UInt16
  | .call _ _ _ id .. | .tailCall id .. => some id
  | _ => none

private def Same (m n : SinterModule) (a b : Array Nat) (sl : SinterSlot) : Prop :=
  ∀ i, callee sl = some i → a[i.toNat]? = b[i.toNat]? ∧ isRetain m i = isRetain n i

section
open X64

private def normalX64 (heap : Bool) (image : Option SinterModule) (live : TreeScan.RegRows)
    (fn : SinterFunc) (plan : AllocPlan) (offs : Array Nat) : Nat → SinterSlot → Option Encoding :=
  if heap then fun pc sl =>
      let fallback := fun _ : Unit => X64.heapBodySlotWith? live fn plan offs pc sl
      match sl with
      | .call .i64 dst _ id off 1 _ =>
        if image.any (isRetain · id) then
          match fn.getArgs off 1 with
          | some [arg] => some (X64.retainWord plan arg dst)
          | _ => none
        else fallback ()
      | _ => fallback ()
    else X64.emitBodySlotWith? live fn plan offs

private theorem normalX64_eq (m n : SinterModule) (a b : Array Nat) (sl : SinterSlot)
    (same : Same m n a b sl) (heap : Bool) (live : TreeScan.RegRows)
    (fn : SinterFunc) (plan : AllocPlan) (pc : Nat) :
    normalX64 heap (some m) live fn plan a pc sl =
    normalX64 heap (some n) live fn plan b pc sl := by
  have plain : X64.emitBodySlotWith? live fn plan a pc sl =
      X64.emitBodySlotWith? live fn plan b pc sl := by
    cases sl with
    | call _ _ _ id _ _ _ =>
      conv => lhs; whnf
      conv => rhs; whnf
      rw [(same id rfl).1]
    | _ => rfl
  have direct : X64.heapBodySlotWith? live fn plan a pc sl =
      X64.heapBodySlotWith? live fn plan b pc sl := by
    cases sl with
    | call _ _ _ id _ _ _ =>
      conv => lhs; whnf
      conv => rhs; whnf
      rw [(same id rfl).1]
    | _ => rfl
  cases heap with
  | false => exact plain
  | true =>
    cases sl with
    | call ty d tok id off cnt r =>
      simp only [normalX64,ite_true,Option.any_some,direct]
      split
      · next h =>
        cases h
        rw [(same id rfl).2]
      · rfl
    | _ => exact direct

private theorem bodyX64_eq (m n : SinterModule) (a b : Array Nat) (sl : SinterSlot)
    (same : Same m n a b sl) (heap : Bool) (live : TreeScan.RegRows)
    (fn : SinterFunc) (plan : AllocPlan) (info : BranchInfo) (setup : Encoding) (pc : Nat) :
    X64.bodyWithFrame heap (some m) live fn plan a info setup pc sl =
    X64.bodyWithFrame heap (some n) live fn plan b info setup pc sl := by
  unfold X64.bodyWithFrame
  dsimp only
  split
  · exact normalX64_eq _ _ _ _ _ same _ _ _ _ _
  · have h := normalX64_eq m n a b sl same heap live fn plan
    simp only [normalX64] at h
    dsimp only
    rw (config := {transparency := .default}) [h]
    rfl

private theorem termX64_eq (m n : SinterModule) (a b : Array Nat) (sl : SinterSlot)
    (same : Same m n a b sl) (fn : SinterFunc) (plan : AllocPlan) (os : Array Nat)
    (pc bi : Nat) (info : BranchInfo) (heap : Bool) (teardown : Encoding)
    (x y : Bool) (shape : Bool × List X64.PReg × Bool × Nat) :
    X64.emitTermSlot? fn plan a os pc x y sl bi info heap teardown shape =
    X64.emitTermSlot? fn plan b os pc x y sl bi info heap teardown shape := by
  cases sl with
  | tailCall id _ _ _ => simp only [X64.emitTermSlot?,(same id rfl).1]
  | _ => rfl

end

section
open Arm64

private def normalArm64 (heap : Bool) (image : Option SinterModule) (live : TreeScan.RegRows)
    (fn : SinterFunc) (plan : AllocPlan) (offs : Array Nat) : Nat → SinterSlot → Option Encoding :=
  if heap then fun pc sl =>
      let fallback := fun _ : Unit => Arm64.heapBodySlotWith? live fn plan offs pc sl
      match sl with
      | .call .i64 dst _ id off 1 _ =>
        if image.any (isRetain · id) then
          match fn.getArgs off 1 with
          | some [arg] => some (Arm64.retainWord plan arg dst)
          | _ => none
        else fallback ()
      | _ => fallback ()
    else Arm64.emitBodySlotWith? live fn plan offs

private theorem normalArm64_eq (m n : SinterModule) (a b : Array Nat) (sl : SinterSlot)
    (same : Same m n a b sl) (heap : Bool) (live : TreeScan.RegRows)
    (fn : SinterFunc) (plan : AllocPlan) (pc : Nat) :
    normalArm64 heap (some m) live fn plan a pc sl =
    normalArm64 heap (some n) live fn plan b pc sl := by
  have plain : Arm64.emitBodySlotWith? live fn plan a pc sl =
      Arm64.emitBodySlotWith? live fn plan b pc sl := by
    cases sl with
    | call _ _ _ id _ _ _ =>
      conv => lhs; whnf
      conv => rhs; whnf
      rw [(same id rfl).1]
    | _ => rfl
  have direct : Arm64.heapBodySlotWith? live fn plan a pc sl =
      Arm64.heapBodySlotWith? live fn plan b pc sl := by
    cases sl with
    | call _ _ _ id _ _ _ =>
      conv => lhs; whnf
      conv => rhs; whnf
      rw [(same id rfl).1]
    | _ => rfl
  cases heap with
  | false => exact plain
  | true =>
    cases sl with
    | call ty d tok id off cnt r =>
      simp only [normalArm64,ite_true,Option.any_some,direct]
      split
      · next h =>
        cases h
        rw [(same id rfl).2]
      · rfl
    | _ => exact direct

private theorem bodyArm64_eq (m n : SinterModule) (a b : Array Nat) (sl : SinterSlot)
    (same : Same m n a b sl) (heap : Bool) (live : TreeScan.RegRows)
    (fn : SinterFunc) (plan : AllocPlan) (info : BranchInfo) (setup : Encoding) (pc : Nat) :
    Arm64.bodyWithFrame heap (some m) live fn plan a info setup pc sl =
    Arm64.bodyWithFrame heap (some n) live fn plan b info setup pc sl := by
  unfold Arm64.bodyWithFrame
  dsimp only
  split
  · exact normalArm64_eq _ _ _ _ _ same _ _ _ _ _
  · have h := normalArm64_eq m n a b sl same heap live fn plan
    simp only [normalArm64] at h
    dsimp only
    rw (config := {transparency := .default}) [h]
    rfl

private theorem termArm64_eq (m n : SinterModule) (a b : Array Nat) (sl : SinterSlot)
    (same : Same m n a b sl) (fn : SinterFunc) (plan : AllocPlan) (os : Array Nat)
    (pc bi : Nat) (info : BranchInfo) (heap : Bool) (teardown : Encoding)
    (table calls : Bool) :
    Arm64.emitTermSlot? fn plan a os pc sl bi info heap teardown none table calls =
    Arm64.emitTermSlot? fn plan b os pc sl bi info heap teardown none table calls := by
  cases sl with
  | tailCall id _ _ _ => simp only [Arm64.emitTermSlot?,(same id rfl).1]
  | _ => rfl

end

private def deps (windows : Option (Array (List SinterSlot))) : List UInt16 :=
  (windows.getD #[]).toList.flatMap fun xs => xs.filterMap callee

private def targets (m : SinterModule) (os : Array Nat) (ids : List UInt16) :=
  ids.map fun i => (os[i.toNat]?, isRetain m i)

private theorem sameOfTargets {m n : SinterModule} {a b : Array Nat}
    {windows : Option (Array (List SinterSlot))}
    (h : targets m a (deps windows) = targets n b (deps windows)) :
    ∀ slices, windows = some slices → ∀ xs ∈ slices, ∀ sl ∈ xs, Same m n a b sl := by
  rintro slices rfl xs hx sl hs i hi
  have mem : i ∈ deps (some slices) := List.mem_flatMap.mpr
    ⟨xs,by simpa using hx,List.mem_filterMap.mpr ⟨sl,hs,hi⟩⟩
  exact Prod.mk.inj (List.map_inj_left.mp h i mem)

private theorem linkedAux (heap : Bool) (fn : SinterFunc) (t : Templates)
    (windows : Option (Array (List SinterSlot)))
    (body : Nat → SinterSlot → Option Encoding)
    (term : Nat → Nat → SinterSlot → Option Encoding)
    (same : ∀ slices, windows = some slices → ∀ xs ∈ slices, ∀ sl ∈ xs,
      (∀ pc, body pc sl = t.body pc sl) ∧ (∀ bi pc, term bi pc sl = t.term bi pc sl)) :
    (if heap then layoutPrivate else @layoutFunc) fn { t with body,term } {cursor := t.entry} windows =
    (if heap then layoutPrivate else @layoutFunc) fn t {cursor := t.entry} windows := by
  let start : NativeLayout := {cursor := t.entry}
  have h := layout fn t {} start windows body term same
  have eq := layout fn t {} start windows t.body t.term
    (by intros; exact ⟨fun _ => rfl,fun _ _ => rfl⟩)
  have step : layoutFunc fn { t with body,term } start windows = layoutFunc fn t start windows := by
    have init : prepend {} start = start := by rfl
    rw [init] at h eq
    exact h.trans eq.symm
  cases heap with
  | false => exact step
  | true =>
    simp only [ite_true,layoutPrivate]
    dsimp only [start] at step
    rw [step]

private theorem linked (heap : Bool) (fn : SinterFunc) (t u : Templates)
    (pc : Nat) (windows : Option (Array (List SinterSlot)))
    (fields : u = { t with body := u.body, term := u.term }) (start : pc = t.entry)
    (same : ∀ slices, windows = some slices → ∀ xs ∈ slices, ∀ sl ∈ xs,
      (∀ off, u.body off sl = t.body off sl) ∧ (∀ bi off, u.term bi off sl = t.term bi off sl)) :
    (if heap then layoutPrivate else @layoutFunc) fn u {cursor := pc} windows =
    (if heap then layoutPrivate else @layoutFunc) fn t {cursor := pc} windows := by
  rw [fields,start]
  exact linkedAux heap fn t windows _ _ same

/-- Everything a row can observe about the rest of its image. The validity
proof quantifies over future jobs, so no user module is retained at runtime. -/
structure Target (W F : Type) where
  funcs : W → Array F
  offsets : Bool → SinterModule → W → Array Nat
  rows : (m : SinterModule) → ModuleReplay m → Bool → W → Row
  transfer : ∀ (m n : SinterModule) (c : ModuleReplay m) (d : ModuleReplay n)
      (heap : Bool) (w v : W) (i j : Nat) (fn : SinterFunc) (fw : F),
    m.funcs[i]? = some fn → n.funcs[j]? = some fn →
    (funcs w)[i]? = some fw → (funcs v)[j]? = some fw →
    targets m (offsets heap m w) (deps (replayData fn).slices) =
      targets n (offsets heap n v) (deps (replayData fn).slices) →
    rows m c heap w i = rows n d heap v j

def targetX64 : Target X64ModWitness X64FuncWitness where
  funcs := (·.funcs)
  offsets := offsetsX64
  rows := rowsX64
  transfer := by
    intro m n c d heap w v i j fn fw hm hn hw hv h
    have same := sameOfTargets h
    obtain ⟨mi,emi⟩ := Array.getElem_of_getElem? hm
    obtain ⟨nj,enj⟩ := Array.getElem_of_getElem? hn
    obtain ⟨wi,ewi⟩ := Array.getElem_of_getElem? hw
    obtain ⟨vj,evj⟩ := Array.getElem_of_getElem? hv
    simp only [rowsX64,guarded,getElem!_pos m.funcs i mi,getElem!_pos n.funcs j nj,
      getElem!_pos w.funcs i wi,getElem!_pos v.funcs j vj,emi,enj,ewi,evj,c.fetch_eq hm,d.fetch_eq hn]
    generalize (if heap then 9 else 10 : Nat) = ng
    split
    · simp only [renderX64,stepX64Cached,withReplay,hm,hn,hw,hv,Option.bind_eq_bind,
        Option.bind_some,c.fetch_eq hm,d.fetch_eq hn]
      cases (guard (fw.shortFlags.size == fn.blocks.size) : Option Unit) with
      | none => rfl
      | some u =>
        simp only [Option.bind_some]
        apply congrArg (fun x : Option NativeLayout => x.bind fun part =>
          some (Piece.mk fw.entryOff fn.arity fw.blkOffs part))
        refine linked heap fn _ _ _ _ rfl rfl ?_
        intro slices hs xs hx sl hsl
        have hit := same slices hs xs hx sl hsl
        refine ⟨bodyX64_eq _ _ _ _ _ hit _ _ _ _ _ _,?_⟩
        intro bi pc
        simp only [termX64_eq m n _ _ sl hit]
    · rfl

def targetArm64 : Target Arm64ModWitness Arm64FuncWitness where
  funcs := (·.funcs)
  offsets := offsetsArm64
  rows := rowsArm64
  transfer := by
    intro m n c d heap w v i j fn fw hm hn hw hv h
    have same := sameOfTargets h
    obtain ⟨mi,emi⟩ := Array.getElem_of_getElem? hm
    obtain ⟨nj,enj⟩ := Array.getElem_of_getElem? hn
    obtain ⟨wi,ewi⟩ := Array.getElem_of_getElem? hw
    obtain ⟨vj,evj⟩ := Array.getElem_of_getElem? hv
    simp only [rowsArm64,guarded,getElem!_pos m.funcs i mi,getElem!_pos n.funcs j nj,
      getElem!_pos w.funcs i wi,getElem!_pos v.funcs j vj,emi,enj,ewi,evj,c.fetch_eq hm,d.fetch_eq hn]
    split
    · simp only [renderArm64,stepArm64Cached,withReplay,hm,hn,hw,hv,Option.bind_eq_bind,
        Option.bind_some,c.fetch_eq hm,d.fetch_eq hn]
      cases (guard (Arm64.entryValid fw.alloc (entryFormals fn)) : Option Unit) with
      | none => rfl
      | some u =>
        simp only [Option.bind_some]
        apply congrArg (fun x : Option NativeLayout => x.bind fun part =>
          some (Piece.mk fw.entryOff fn.arity fw.blkOffs part))
        refine linked heap fn _ _ _ _ rfl rfl ?_
        intro slices hs xs hx sl hsl
        have hit := same slices hs xs hx sl hsl
        refine ⟨bodyArm64_eq _ _ _ _ _ hit _ _ _ _ _ _,?_⟩
        intro bi pc
        exact termArm64_eq _ _ _ _ _ hit _ _ _ _ _ _ _ _ _ _
    · rfl

deriving instance DecidableEq for AllocPlan, X64FuncWitness, Arm64FuncWitness

variable {W F : Type}

/-- Retain just one linked template row, its actual call dependencies and
the checked result. The originating module and its suffix are erased. -/
structure CheckedRow (t : Target W F) where
  heap : Bool
  fn : SinterFunc
  fw : F
  ids : List UInt16
  dests : List (Option Nat × Bool)
  result : Piece
  valid : ∀ (m : SinterModule) (c : ModuleReplay m) (w : W) (i : Nat),
    m.funcs[i]? = some fn → (t.funcs w)[i]? = some fw →
    targets m (t.offsets heap m w) ids = dests → t.rows m c heap w i = some result

def collectWith (workers n : Nat) {row : Row} (f : {v // v = row}) : Rows n row :=
  ⟨Core.ParallelScc.taskMap workers f.val (List.range n),by
    rw [Core.ParallelScc.taskMap_eq,f.property]⟩

namespace Target
variable (t : Target W F)

private def save (m : SinterModule) (c : ModuleReplay m) (heap : Bool)
    (w : W) (os : Array Nat) (ho : os = t.offsets heap m w)
    (rs : Rows m.funcs.size (t.rows m c heap w)) (i : Nat) :
    Option (CheckedRow t) := do
  let some ⟨fn,hf⟩ := m.funcs[i]?.attach | none
  let some ⟨fw,hw⟩ := (t.funcs w)[i]?.attach | none
  let some ⟨some part,hr⟩ := rs.val[i]?.attach | none
  have val : t.rows m c heap w i = some part := by
    obtain ⟨lt,_⟩ := Array.getElem_of_getElem? hf
    rw [rs.property,List.getElem?_map,List.getElem?_range lt,
      Option.map_some,Option.some.injEq] at hr
    exact hr
  let ids := deps (c.fetch i fn).slices
  return ⟨heap,fn,fw,ids,targets m os ids,part, by
    intro n d v j hn hv h
    simp only [ids,c.fetch_eq hf,ho] at h
    exact (t.transfer n m d c heap v w j i fn fw hn hf hv hw h).trans val⟩

private def reuse [DecidableEq F] (m : SinterModule) (c : ModuleReplay m) (heap : Bool)
    (w : W) (os : Array Nat) (ho : os = t.offsets heap m w)
    (old : Array (Option (CheckedRow t))) (i : Nat) :
    Option {r : Piece // t.rows m c heap w i = some r} := do
  let some row ← old[i]? | none
  let some ⟨fn,hf⟩ := m.funcs[i]?.attach | none
  let some ⟨fw,hw⟩ := (t.funcs w)[i]?.attach | none
  if ha : heap = row.heap then
    if hf' : Opt.Dce.exactFuncEq fn row.fn then
      if hw' : fw = row.fw then
        if ht : targets m os row.ids = row.dests then
          return ⟨row.result,by
            rw [ha]
            exact row.valid m c w i (hf.trans (congrArg some (Opt.Dce.exactFuncEq_eq hf')))
              (hw.trans (congrArg some hw')) (by rw [← ha,← ho]; exact ht)⟩
  none

abbrev Cache := Array (Option (CheckedRow t))

/-- Only the template prefix is eligible. Misses, including changed call
targets, take the ordinary worker path. The final comparison always covers
the *entire* text and observation table, including the reused rows. -/
def cached [DecidableEq F] (workers count : Nat) (old : t.Cache) (m : SinterModule)
    (c : ModuleReplay m) (heap : Bool) (w : W)
    (fresh : {f // f = t.rows m c heap w} := ⟨_,rfl⟩) :
    Rows m.funcs.size (t.rows m c heap w) × t.Cache × Nat :=
  let os := t.offsets heap m w
  let n := min count m.funcs.size
  let hits := (List.range n).map fun i => (t.reuse m c heap w os rfl old i).map Subtype.val
  let table := hits.toArray
  let run : Row := fun i => match table[i]? with
    | some (some hit) => some hit
    | _ => fresh.val i
  have eq : run = t.rows m c heap w := by
    funext i
    unfold run
    split
    · next hit h =>
        have lt : i < n := by
          obtain ⟨this,_⟩ := Array.getElem_of_getElem? h
          simpa [table,hits] using this
        simp only [table,hits,List.getElem?_toArray,List.getElem?_map,List.getElem?_range lt,
          Option.map_some,Option.some.injEq,Option.map_eq_some_iff] at h
        obtain ⟨r,_,rfl⟩ := h
        exact r.property.symm
    · exact congrFun fresh.property i
  -- On a warm template the suffix is often just a handful of slots.
  -- Launching dedicated threads then costs more than replay itself.
  let countHits := hits.countP Option.isSome
  let jobs := if workers > 1 && n > 0 && countHits == n then
      let ops := m.funcs.foldl (fun sum fn => sum + fn.numOps.toNat) 0 n
      min workers (max 1 (ops / 1024))
    else workers
  let rs : Rows m.funcs.size (t.rows m c heap w) :=
    ⟨Core.ParallelScc.taskMap jobs run (List.range m.funcs.size),by
      rw [Core.ParallelScc.taskMap_eq,eq]⟩
  let next := (List.range n).map fun i =>
    if table[i]?.join.isSome then old[i]?.join else t.save m c heap w os rfl rs i
  (rs,next.toArray,countHits)

/-- Batch sessions publish only after checking the complete image. Reject
bad witness shapes before starting any worker that indexes its array. -/
def check [DecidableEq F] (workers count : Nat) (cache : Option (IO.Ref t.Cache))
    (profile : Bool) (m : SinterModule) (c : ModuleReplay m) (heap : Bool) (w : W)
    (worker : {f // f = t.rows m c heap w}) (spec : Unit → Bool)
    (run : (Unit → Rows m.funcs.size (t.rows m c heap w)) → Bool)
    (eq : ∀ rs, run rs = spec ()) : IO {v : Bool // v = spec ()} := do
  if let some ref := cache then
    if count > 0 && (t.funcs w).size == m.funcs.size then
      let (rs,next,hits) := t.cached workers count (← ref.get) m c heap w worker
      let ok := run (fun _ => rs)
      if ok then ref.set next
      if profile then IO.eprintln s!"PROFILE backend.replayPrefix {hits}/{next.size}"
      return ⟨ok,eq _⟩
  let fresh := fun _ : Unit => collectWith workers m.funcs.size worker
  return ⟨run fresh,eq _⟩

end Target

structure Session where
  x64 : IO.Ref targetX64.Cache
  arm : IO.Ref targetArm64.Cache

def Session.create : IO Session := do
  return ⟨← IO.mkRef #[],← IO.mkRef #[]⟩

end Sinter.Cert.Replay
