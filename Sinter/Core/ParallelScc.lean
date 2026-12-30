/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.NatLoopUnswitch
import Sinter.Core.RegionLower
import Sinter.Backend.X64
import Sinter.Backend.Arm64
import Sinter.Cert.UpfrontRelocationSound

/-! Callee-first summary construction, independent native compilation and
ordered publication. The only shared inputs to a job are immutable. -/
set_option autoImplicit false
namespace Sinter.Core.ParallelScc
open Sinter.Ir Sinter.Perceus Sinter.Perceus.LowerM Sinter.Backend

private def rhsEdges (es : Array Nat) : AnfRhs → Array Nat
  | .directCall i _ | .mkPap i .. => es.push i
  | .dispatch ts .. | .papData _ ts .. => ts.foldl (fun a t => a.push t.1) es
  | _ => es

mutual
private def visit (es : Array Nat) : AnfExp → Array Nat
  | .letVal _ r b _ => visit (rhsEdges es r) b
  | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => visit es b
  | .jp _ _ a b | .ifScalar _ a b => visit (visit es a) b
  | .cases _ alts d => visitAlts (match d with | none => es | some b => visit es b) alts
  | .tailCall i _ => es.push i
  | .ret _ | .jmp .. => es
private def visitAlts (es : Array Nat) : List AnfAlt → Array Nat
  | [] => es
  | .mk _ _ _ b :: bs => visitAlts (visit es b) bs
end

abbrev Graph := Array (Array Nat)
def calls (ds : Array AnfFunDecl) : Graph := ds.map fun d => visit #[] d.body

structure Condensation where
  rank : Array UInt32
  members : Array (Array UInt32)
  deps : Array (Array UInt32)

/-- A colour stamp avoids linear membership searches when several
sites name the same dependency. Each row has its own stamp. -/
private def dependencies (g : Graph) (rank : Array UInt32)
    (groups : Array (Array UInt32)) : Array (Array UInt32) := Id.run do
  let mut seen := Array.replicate groups.size (0 : UInt32)
  let mut out := #[]
  for group in groups do
    let mut row := #[]
    let stamp := (out.size + 1).toUInt32
    for v in group do
      for w in g[v.toNat]! do
        let c := rank[w]!
        if c.toNat != out.size && seen[c.toNat]! != stamp then
          seen := seen.set! c.toNat stamp
          row := row.push c
    out := out.push row
  return out

/-- Iterative Tarjan. Each iteration examines one edge or finishes
one vertex. The inner pop loop removes each active vertex exactly once.
Zero is the undiscovered DFS number, maxUInt32 the unassigned SCC.
An overlarge input or an unresolved callee fails before any narrowing. -/
def tarjan (g : Graph) : Option Condensation := do
  let n := g.size
  guard (n < 4294967295)
  let mut fuel := n
  for row in g do
    guard (row.size < 4294967296)
    fuel := fuel + row.size
  let unassigned : UInt32 := 4294967295
  let mut rank := Array.replicate n unassigned
  let mut index := Array.replicate n (0 : UInt32)
  let mut low := Array.replicate n (0 : UInt32)
  let mut next := Array.replicate n (0 : UInt32)
  let mut frame : Array UInt32 := Array.emptyWithCapacity n
  let mut active : Array UInt32 := Array.emptyWithCapacity n
  let mut number : UInt32 := 0
  let mut groups : Array (Array UInt32) := #[]
  for root in [:n] do
    if index[root]! != 0 then continue
    frame := frame.push root.toUInt32
    for _ in [:fuel] do
      let v := frame.back!.toNat
      if index[v]! == 0 then
        number := number + 1
        index := index.set! v number
        low := low.set! v number
        active := active.push v.toUInt32
      let k := next[v]!
      if let some w := g[v]![k.toNat]? then
        guard (w < n)
        next := next.set! v (k+1)
        if index[w]! == 0 then
          frame := frame.push w.toUInt32
        else if rank[w]! == unassigned then
          low := low.set! v (min low[v]! index[w]!)
      else
        frame := frame.pop
        if low[v]! == index[v]! then
          let mut group := #[]
          for _ in [:active.size] do
            let w := active.back!
            active := active.pop
            group := group.push w
            rank := rank.set! w.toNat groups.size.toUInt32
            if w.toNat == v then break
          groups := groups.push group
        if frame.isEmpty then break
        let p := frame.back!.toNat
        low := low.set! p (min low[p]! low[v]!)
    guard frame.isEmpty
  guard active.isEmpty
  return ⟨rank, groups, dependencies g rank groups⟩

def topoCheck (g : Graph) (s : Condensation) : Bool :=
  s.rank.size == g.size && (List.range g.size).all fun v =>
    s.rank[v]!.toNat < s.members.size && g[v]!.toList.all fun w =>
      w < g.size && s.rank[w]!.toNat ≤ s.rank[v]!.toNat

/-- A certificate for strong connectivity. An edge witness includes its
position in the source row. Validation never searches an adjacency list.
The two forests are scratch space and are discarded before compilation. -/
private structure Link where
  depth : Nat := 0
  parent : Nat := 0
  pos : Nat := 0
  deriving Inhabited

private def representative (s : Condensation) (v : Nat) :=
  s.members[s.rank[v]!.toNat]!.back!.toNat

private def forest (g : Graph) (s : Condensation) (rev : Bool) : Array Link := Id.run do
  let mut edges : Array (List (Nat × Nat)) := Array.replicate g.size []
  for i in [:g.size] do
    let row := g[i]!
    for k in [:row.size] do
      let j := row[k]!
      if s.rank[i]! == s.rank[j]! then
        let (u,v) := if rev then (j,i) else (i,j)
        edges := edges.modify u ((v,k) :: ·)
  let mut links := Array.replicate g.size ({} : Link)
  let mut todo : Array UInt32 := #[]
  for root in [:g.size] do
    if root != representative s root then continue
    links := links.set! root ⟨1,root,0⟩
    todo := todo.push root.toUInt32
    for _ in [:g.size] do
      let u := todo.back!.toNat
      todo := todo.pop
      let depth := links[u]!.depth + 1
      for (v,k) in edges[u]! do
        if links[v]!.depth == 0 then
          links := links.set! v ⟨depth,u,k⟩
          todo := todo.push v.toUInt32
      if todo.isEmpty then break
  return links

private def forestOK (g : Graph) (s : Condensation) (rev : Bool) (a : Array Link) :=
  (List.range g.size).all fun v =>
    let p := a[v]!.parent
    v == representative s v ||
      (p < g.size && s.rank[p]! == s.rank[v]! && a[p]!.depth < a[v]!.depth &&
        if rev then g[v]![a[v]!.pos]? == some p else g[p]![a[v]!.pos]? == some v)

private def certify (g : Graph) (s : Condensation) : Bool :=
  topoCheck g s && forestOK g s false (forest g s false) &&
    forestOK g s true (forest g s true)

inductive Reach (g : Graph) : Nat → Nat → Prop where
  | refl (v) : Reach g v v
  | edge {v w} : v < g.size → w ∈ g[v]!.toList → Reach g v w
  | trans {u v w} : Reach g u v → Reach g v w → Reach g u w

private theorem linked {g : Graph} {s : Condensation} {rev : Bool} {a : Array Link}
    (ok : forestOK g s rev a = true) (v : Nat) (hv : v < g.size) :
    if rev then Reach g v (representative s v) else Reach g (representative s v) v := by
  suffices ∀ n v, v < g.size → a[v]!.depth < n →
      if rev then Reach g v (representative s v) else Reach g (representative s v) v from
    this _ v hv (Nat.lt_succ_self _)
  simp only [forestOK,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at ok
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro v hv d
    rcases ok v hv with e | ⟨⟨⟨hp,r⟩,lt⟩,edge⟩
    · rw [← e]; split <;> exact .refl _
    · have pred := ih _ hp (by omega)
      have same : representative s a[v]!.parent = representative s v := by
        simp only [representative,r]
      rw [same] at pred
      cases rev <;> simp at pred edge ⊢
      · exact .trans pred (.edge hp (by simpa using Array.mem_of_getElem? edge))
      · exact .trans (.edge hv (by simpa using Array.mem_of_getElem? edge)) pred

def condenseCallGraph (ds : Array AnfFunDecl) : Option Condensation := do
  let g := calls ds
  let s ← tarjan g
  guard (certify g s)
  return s

private theorem certificate {ds : Array AnfFunDecl} {s : Condensation}
    (h : condenseCallGraph ds = some s) : certify (calls ds) s = true := by
  simp only [condenseCallGraph,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨t,_,_,ok,rfl⟩ := h
  simpa [guard] using ok

/-- Neither over-merging nor splitting cycles is possible in any
accepted result. Decreasing forest depths witness paths in both
directions. Along arbitrary paths the component index never rises. -/
theorem sccExact {ds : Array AnfFunDecl} {s : Condensation}
    (h : condenseCallGraph ds = some s) {v w : Nat} (hv : v < ds.size) (hw : w < ds.size) :
    s.rank[v]! = s.rank[w]! ↔ Reach (calls ds) v w ∧ Reach (calls ds) w v := by
  have ok := certificate h
  simp only [certify,Bool.and_eq_true] at ok
  obtain ⟨⟨ord,fwd⟩,rev⟩ := ok
  have sz : (calls ds).size = ds.size := by simp [calls]
  rw [← sz] at hv hw
  constructor
  · intro eq
    have same : representative s v = representative s w := by simp only [representative,eq]
    have a := linked fwd v hv
    have b := linked rev v hv
    rw [same] at a b
    exact ⟨.trans b (linked fwd w hw),.trans (linked rev w hw) a⟩
  · have mono (i j : Nat) (path : Reach (calls ds) i j) : s.rank[j]!.toNat ≤ s.rank[i]!.toNat := by
      induction path with
      | refl => exact Nat.le_refl _
      | edge hi mem =>
        simp only [topoCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,
          decide_eq_true_eq] at ord
        exact ((ord.2 _ hi).2 _ mem).2
      | trans _ _ a b => exact Nat.le_trans b a
    rintro ⟨a,b⟩
    exact UInt32.toNat_inj.mp (Nat.le_antisymm (mono _ _ b) (mono _ _ a))

/-- The certificate is checked on original edges, including those in
nested alternatives and join bodies, before any edge deduplication. -/
theorem sccTopo_sound {ds : Array AnfFunDecl} {s : Condensation}
    (h : condenseCallGraph ds = some s) {v w : Nat}
    (hv : v < ds.size) (hw : w ∈ (calls ds)[v]!.toList)
    (cross : s.rank[w]! ≠ s.rank[v]!) :
    w < ds.size ∧ s.rank[w]!.toNat < s.rank[v]!.toNat ∧
      s.rank[v]!.toNat < s.members.size := by
  have cert := certificate h
  simp only [certify,Bool.and_eq_true] at cert
  have ok := cert.1.1
  simp only [topoCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at ok
  have sz : (calls ds).size = ds.size := by simp [calls]
  rw [sz] at ok
  obtain ⟨bound,edges⟩ := ok.2 v hv
  have ep := edges w hw
  exact ⟨ep.1,Nat.lt_of_le_of_ne ep.2 (fun eq => cross (UInt32.toNat_inj.mp eq)),bound⟩

/-- The frontend has fixed ownership, argument representations and result
layouts. Read each declaration once in SCC order, publishing its ABI at
the original call index. Recursive peers require no body lookups. -/
def summaries (ds : Array AnfFunDecl) (s : Condensation) : CallTable := Id.run do
  let mut a := Array.replicate ds.size (default : CallABI)
  for group in s.members do
    for v in group do
      a := a.set! v.toNat (CallABI.ofDecl ds[v.toNat]!)
  let xs := a.toList
  return ⟨xs,(xs.map CallABI.stub).toArray,(xs.map (·.wide)).toArray,rfl,rfl⟩

/-! A job owns its chunk. The erased dependent result connects the actual
IO join to the same map as the pure model. An exception aborts the join. -/
section Gather
variable {α β : Type}

private def splitWork (width : Nat) : Nat → List α → List (List α)
  | 0, xs => [xs]
  | n+1, xs =>
    if xs.isEmpty then [] else xs.take width :: splitWork width n (xs.drop width)

private theorem flatten_split (width n : Nat) (xs : List α) :
    (splitWork width n xs).flatten = xs := by
  induction n generalizing xs with
  | zero => simp [splitWork]
  | succ n ih =>
    cases xs with
    | nil => simp [splitWork]
    | cons x xs => simp only [splitWork,List.isEmpty_cons,Bool.false_eq_true,ite_false,
        List.flatten_cons,ih,List.take_append_drop]

/-- At most 64 compute threads. Dedicated Lean tasks avoid delaying
short compilations while the general-purpose pool grows. -/
def chunks (workers : Nat) (xs : List α) :=
  let n := min (min 64 (max 1 workers)) (max 1 xs.length)
  splitWork ((xs.length + n - 1) / n) (n-1) xs

def chunkedGather (workers : Nat) (f : α → β) (xs : List α) :=
  ((chunks workers xs).map (List.map f)).flatten

theorem chunkedGather_eq_map (workers : Nat) (f : α → β) (xs : List α) :
    chunkedGather workers f xs = xs.map f := by
  rw [chunkedGather, ← List.map_flatten,chunks]
  simp only [flatten_split]

@[noinline] private def worker (f : α → β) (xs : List α) :
    IO {ys : List β // ys = xs.map f} := do
  if ← IO.checkCanceled then throw (IO.userError "compilation cancelled")
  return ⟨xs.map f,rfl⟩

private def launch (f : α → β) (cs : List (List α)) :
    IO (IO {ys : List β // ys = (cs.map (List.map f)).flatten}) :=
  match cs with
  | [] => pure (pure ⟨[],rfl⟩)
  | x :: xs => do
    let job ← IO.asTask (worker f x) (prio := .dedicated)
    let rest ← launch f xs
    return do
      let a ← IO.ofExcept job.get
      let b ← rest
      return ⟨a.val ++ b.val, by rw [a.property,b.property]; rfl⟩

def gather (workers : Nat) (f : α → β) (xs : List α) :
    IO {ys : List β // ys = xs.map f} := do
  let join ← launch f (chunks workers xs)
  let r ← join
  return ⟨r.val,r.property.trans (chunkedGather_eq_map workers f xs)⟩

/-- Launch every chunk before forcing any result. Task.spawn has a pure
kernel body, so the standalone process runtime can use the same map even
without a thread scheduler. The host runs dedicated Lean tasks. -/
def taskMap (workers : Nat) (f : α → β) (xs : List α) : List β :=
  if workers ≤ 1 then xs.map f else
  let tasks := (chunks workers xs).map fun group =>
    Task.spawn (fun _ => group.map f) (prio := .dedicated)
  (tasks.map Task.get).flatten

theorem taskMap_eq (workers : Nat) (f : α → β) (xs : List α) :
    taskMap workers f xs = xs.map f := by
  unfold taskMap
  split
  · rfl
  · simp only [List.map_map]
    exact chunkedGather_eq_map workers f xs

/-- Condense the actual linked SSA graph. Calls to an already frozen
prefix are resolved at stitch time. Keep the original ordinals for
publication, including recursive peers and forward calls. -/
def nativeOrder (start : Nat) (ds : Array DecodedFunc) : Option (List Nat) := do
  let edges := ds.map fun d => d.blocks.foldl (fun row block =>
    block.foldl (fun acc sl => match sl with
      | .call _ _ _ i .. | .tailCall i .. =>
        if i.toNat < start then acc else acc.push (i.toNat - start)
      | _ => acc) row) (#[] : Array Nat)
  let graph ← tarjan edges
  guard (topoCheck edges graph)
  return graph.members.toList.flatMap fun group => group.toList.map UInt32.toNat

/-- The permutation is used only to schedule work. Reject a missing,
duplicate or invalid ordinal before publishing even a single procedure. -/
def orderedMap (workers : Nat) (jobs : List Nat) (n : Nat) (f : Nat → Option β) :
    Option (Array β) := do
  let pieces := taskMap workers (fun i => (i,f i)) jobs
  let mut table := Array.replicate n (none : Option β)
  for (i,p) in pieces do
    let some none := table[i]? | none
    let t ← p
    table := table.set! i (some t)
  table.mapM id

theorem orderedMap_eq (workers : Nat) (jobs : List Nat) (n : Nat) (f : Nat → Option β) :
    orderedMap workers jobs n f = orderedMap 1 jobs n f := by
  simp only [orderedMap,taskMap_eq]
end Gather

inductive ISA where
  | x64 | arm64
  deriving Inhabited

/-- Local block fixups have been resolved by NativeImage.template.
The remaining fixups are at the first byte of a symbolic call or jump
field. Entry can skip the external-to-internal ABI bridge. -/
structure ProcArtifact where
  code : CodeBuf
  entry : Nat := 0

def emitProc (isa : ISA) (m : SinterModule) (f : SinterFunc) : Option ProcArtifact := do
  let d ← decodeNative f
  match isa with
  | .x64 =>
    let t ← X64.declTemplate false m f d
    return ⟨t.buf,t.target⟩
  | .arm64 =>
    let t ← Arm64.declTemplate false m f d
    return ⟨t.buf,t.target⟩

private def relocate (base : Nat) (f : Fixup) : Fixup :=
  {f with offset := base + f.offset}

private def shiftObs (base : Nat) (r : ObserveEntry) : ObserveEntry :=
  {r with nativeOff := (base + r.nativeOff.toNat).toUInt32}

structure Image where
  buf : CodeBuf := CodeBuf.empty 0
  entries : Array Nat := #[]

/-- Strict single pass over declarations. A byte cursor is the exclusive
prefix sum of all previous slice sizes. Only final resolution visits
the symbolic call sites again. -/
def splice (s : Image) (p : ProcArtifact) : Image :=
  let ⟨⟨bs,fs,obs⟩,entries⟩ := s
  let off := bs.size
  ⟨⟨bs ++ p.code.bytes, fs ++ p.code.fixups.map (relocate off),
     obs ++ p.code.obs.map (shiftObs off)⟩, entries.push (off + p.entry)⟩

private theorem layout_size (xs : List ProcArtifact) (s : Image) :
    (xs.foldl splice s).buf.size = s.buf.size + (xs.map (·.code.size)).sum ∧
    (xs.foldl splice s).entries.size = s.entries.size + xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons]
    obtain ⟨a,b⟩ := ih (splice s p)
    rw [a,b]
    simp [splice,CodeBuf.size,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem earlier_entry (xs : List ProcArtifact) (s : Image) (i : Nat) (h : i < s.entries.size) :
    (xs.foldl splice s).entries[i]? = s.entries[i]? := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,ih _ (by simp [splice]; omega)]
    simp [splice,Array.getElem?_push,h,Nat.ne_of_lt h]

/-- A symbolic target names the exclusive prefix sum plus the local
entry offset, even in the presence of forward calls or tail recursion. -/
theorem prefix_entry (front back : List ProcArtifact) (p : ProcArtifact) :
    ((front ++ p :: back).foldl splice {}).entries[front.length]? =
      some ((front.map (·.code.size)).sum + p.entry) := by
  rw [List.foldl_append,List.foldl_cons]
  obtain ⟨a,b⟩ := layout_size front {}
  rw [show ({} : Image).buf.size = 0 by rfl,Nat.zero_add] at a
  rw [show ({} : Image).entries.size = 0 by rfl,Nat.zero_add] at b
  rw [earlier_entry _ _ _ (by simp [splice,b])]
  unfold CodeBuf.size at a ⊢
  simp only [splice,Array.getElem?_push,b,a,↓reduceIte]

/-- Sequential specification. Append individual bytes to a single
CodeBuf, recording each fixup and observation in absolute coordinates. -/
private def emitInto (s : Image) (p : ProcArtifact) : Image :=
  let off := s.buf.size
  let bs := p.code.bytes.data.toList.foldl ByteArray.push s.buf.bytes
  let fs := p.code.fixups.toList.foldl (fun a f => a.push (relocate off f)) s.buf.fixups
  let obs := p.code.obs.toList.foldl (fun a r => a.push (shiftObs off r)) s.buf.obs
  ⟨⟨bs,fs,obs⟩,s.entries.push (off + p.entry)⟩

private theorem push_bytes (xs : List UInt8) (b : ByteArray) :
    (xs.foldl ByteArray.push b).data = b.data ++ xs.toArray := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    apply Array.toList_inj.mp
    simp [ih]

private theorem splice_eq (s : Image) (p : ProcArtifact) : splice s p = emitInto s p := by
  have bytes : p.code.bytes.data.toList.foldl ByteArray.push s.buf.bytes =
      s.buf.bytes ++ p.code.bytes := by
    apply ByteArray.ext
    rw [push_bytes,ByteArray.data_append,Array.toArray_toList]
  simp [splice,emitInto,bytes,CodeBuf.size]

private def admissible (p : ProcArtifact) : Bool :=
  p.entry < p.code.size && p.code.fixups.all (fun f =>
    f.offset + 4 ≤ p.code.size && match f.target, f.kind with
      | .func _, .rel32 | .func _, .imm26 _ => true
      | _, _ => false) && p.code.obs.all (·.nativeOff.toNat ≤ p.code.size)

private def finish (ps : List ProcArtifact) (s : Image) : Option CodeBuf := do
  guard (s.buf.size < 4294967296 && ps.all admissible)
  s.buf.resolve s.entries #[]

def stitchProcArtifacts (ps : List ProcArtifact) :=
  finish ps (ps.foldl splice {})

def monolithic (ps : List ProcArtifact) :=
  finish ps (ps.foldl emitInto {})

theorem stitchProcArtifacts_eq_monolithic (ps : List ProcArtifact) :
    stitchProcArtifacts ps = monolithic ps := by
  rw [stitchProcArtifacts,monolithic,show splice = emitInto from funext fun s =>
    funext fun p => splice_eq s p]

theorem stitch_patches {ps : List ProcArtifact} {out : CodeBuf}
    (h : stitchProcArtifacts ps = some out) :
    let s := ps.foldl splice {}
    CodeBuf.Patches s.entries #[] {s.buf with fixups := #[]} s.buf.fixups.toList out := by
  simp only [stitchProcArtifacts,finish,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  exact CodeBuf.resolve_patches h.choose_spec.2

/-- Resolve a particular call or tail jump. The suffix premise explicitly
excludes a later overlapping write. Earlier writes may overlap freely.
The result names the four bytes in the final buffer, in memory order. -/
theorem rel32_at {targets : Array Nat} {b out : CodeBuf} {before after : List Fixup}
    {pc target : Nat}
    (run : CodeBuf.Patches targets #[] b
      (before ++ ⟨pc,.func target,.rel32⟩ :: after) out)
    (apart : ∀ f ∈ after, pc+4 ≤ f.offset ∨ f.offset+4 ≤ pc) :
    ∃ dst, targets[target]? = some dst ∧
      let delta := (dst : Int) - (pc + 4 : Nat)
      let v := (Int32.ofInt delta).toUInt32
      (-2147483648 ≤ delta ∧ delta < 2147483648) ∧
      out.bytes[pc]! = v.toUInt8 ∧ out.bytes[pc+1]! = (v >>> 8).toUInt8 ∧
      out.bytes[pc+2]! = (v >>> 16).toUInt8 ∧ out.bytes[pc+3]! = (v >>> 24).toUInt8 := by
  induction before generalizing b with
  | cons f fs ih =>
    cases run with
    | cons _ _ _ rest => exact ih rest
  | nil =>
    cases run with
    | cons v fits field rest =>
      simp only [CodeBuf.Field] at field
      obtain ⟨dst,hit,bounds,rfl⟩ := field
      refine ⟨dst,hit,?_⟩
      have same (i : Nat) (lo : pc ≤ i) (hi : i < pc+4) :=
        rest.outside i (fun f hf => by have disj := apart f hf; omega)
      simp only [show (dst : Int) - (pc + 4 : Nat) = (dst : Int) - pc - 4 by omega]
      refine ⟨bounds,?_⟩
      rw [same pc (by omega) (by omega),same (pc+1) (by omega) (by omega),
        same (pc+2) (by omega) (by omega),same (pc+3) (by omega) (by omega)]
      exact CodeBuf.patchU32LE_at _ _ _ fits

abbrev Job (α : Type) := α → Option ProcArtifact

def compileFuncsSeq {α : Type} (f : Job α) (xs : List α) : Option CodeBuf :=
  ((xs.map f).mapM id).bind monolithic

def parallelEmit {α : Type} (n : Nat) (f : Job α) (xs : List α) : Option CodeBuf :=
  ((chunkedGather n f xs).mapM id).bind stitchProcArtifacts

theorem parallelEmit_eq_seqEmit {α : Type} (n : Nat) (f : Job α) (xs : List α) :
    parallelEmit n f xs = compileFuncsSeq f xs := by
  rw [parallelEmit,compileFuncsSeq,chunkedGather_eq_map,funext stitchProcArtifacts_eq_monolithic]

def compileFuncsParallel {α : Type} (numWorkers : Nat) (f : Job α) (xs : List α) :
    IO {out : Option CodeBuf // out = compileFuncsSeq f xs} := do
  let r ← gather numWorkers f xs
  return ⟨(r.val.mapM id).bind stitchProcArtifacts,by
    rw [r.property,compileFuncsSeq,funext stitchProcArtifacts_eq_monolithic]⟩

/-- Freeze the target runtime once. A direct declaration can use any
runtime ordinal, so the stencils participate in final relocation too. -/
structure RuntimeImage where
  isa : ISA
  ir : SinterModule
  templates : List ProcArtifact

def freezeRuntime (isa : ISA) (fs := Runtime.runtimeFuncs) : Option RuntimeImage := do
  let ir : SinterModule := {funcs := fs, entryFunc := 0}
  return ⟨isa,ir,← fs.toList.mapM (emitProc isa ir)⟩

structure Program where
  runtime : RuntimeImage
  abi : CallTable
  decls : Array AnfFunDecl
  dag : Condensation

/-- Input is direct ANF after closure conversion. Dynamic apply needs
the frontend's module-wide helper enumeration. Reject it here. -/
def prepare (rt : RuntimeImage) (ds : Array AnfFunDecl) : Option Program := do
  guard (ds.size + rt.ir.funcs.size ≤ 65535 && !ds.any (fun d => expHasApplyN d.body))
  let dag ← condenseCallGraph ds
  return ⟨rt,summaries ds dag,ds,dag⟩

/-- Constant interning is disabled so there is no mutable closed table
threaded between declarations. Scalar fusion and TMC use the ordinary
per-declaration lowering entry point. -/
def Program.lower (p : Program) (i : Nat) : Option SinterFunc := do
  let d ← p.decls[i]?
  let rc := compileDeclWith (indexDecls p.abi.stubs) d 512 true
  let c : LowerContext := ⟨false,[],p.runtime.ir.funcs.size,512,none,i,none,none,none⟩
  let fn := (Sinter.Core.NatLoopUnswitch.lower p.abi c rc).1
  guard (!fn.blocks.isEmpty)
  return RegionLower.lower (prepareNative fn)

def Program.jobs (p : Program) : List (ProcArtifact ⊕ Nat) :=
  p.runtime.templates.map Sum.inl ++ (List.range p.decls.size).map Sum.inr

def Program.compile (p : Program) : Job (ProcArtifact ⊕ Nat)
  | .inl a => some a
  | .inr i => p.lower i >>= emitProc p.runtime.isa p.runtime.ir

def Program.parallel (p : Program) (workers : Nat) :=
  compileFuncsParallel workers p.compile p.jobs

def Program.module (p : Program) : Option SinterModule := do
  let fs ← (List.range p.decls.size).mapM p.lower
  return {funcs := p.runtime.ir.funcs ++ fs.toArray, entryFunc := p.runtime.ir.funcs.size.toUInt16}

end Sinter.Core.ParallelScc
