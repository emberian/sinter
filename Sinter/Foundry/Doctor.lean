/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.NativeReport
import Sinter.Core.AlgebraicAnalysis
import Sinter.Frontend.LeanExpr

/-! Static diagnoses on the residual program. ANF and native block numbers
are separate coordinate systems. Only recorded observation IDs connect
their loop headers. Scores are comparative estimates, never timings. -/
set_option autoImplicit false
namespace Sinter.Foundry.Doctor
open Sinter.Ir Sinter.Backend Sinter.Perceus Sinter.Perceus.CallArity Sinter.Core
open GlassBox GlassBox.Json

structure Point where
  block : Nat
  op : String
  dst : Option Nat := none
  path : Path := {}
  deriving Inhabited

inductive Cause where
  | cow (site : Point) (old : Nat) (later : Point) (via : Nat)
  | boxed (site : Point) (tag : UInt16) (stride saved : Nat)
  | closure (site : Point) (reason detail : String)
  | deficit (site : Point) (counts : List Nat) (bytes : Nat)
  | spill (block peak : Nat) (x86 arm : Spills)
  | slow (calls : List (Call × String))
  deriving Inhabited

def Cause.kind : Cause → String
  | .cow .. => "cow_hazard"
  | .boxed .. => "boxed_struct_array"
  | .closure .. => "loop_closure_alloc"
  | .deficit .. => "loop_slab_deficit"
  | .spill .. => "register_spill_cliff"
  | .slow .. => "bignat_slow_in_loop"

structure Finding where
  name : String
  index : Nat
  cause : Cause
  score : Nat
  headers : List Nat
  anf : Bool
  deriving Inhabited

/-- Charge work in operations and storage in words. Compose one star per
enclosing loop, with the same eight-visit prior as TreeScan.blockWeights. -/
def score (headers : List Nat) (work bytes : Nat) : Nat :=
  let a := AlgebraicAnalysis.costs (fun _ => ⟨.const work, .const (bytes/8)⟩)
  let p := headers.foldr (fun h k => a.star h.toUInt16 k) (a.letter .cfg)
  let cost := p.eval (fun _ => 8)
  cost.steps + cost.allocs

private def enclosing (loops : List NaturalLoop) (b : Nat) : List Nat :=
  ((loops.filter (·.blocks.contains b)).mergeSort
    (fun l r => l.blocks.length >= r.blocks.length)).map (·.header)

/- Each block has a straight-line spine and either a branch, an argument
transfer or an exit. Allocate the join before visiting either subtree.
This resolves even nested jumps to a captured outer continuation. -/
private inductive Step where
  | bind (x : Nat) (rhs : AnfRhs) (rep : SlotRep)
  | reset (tok src n : Nat) (fields : Vars)
  | read (op : String) (xs : Vars)
  | discard (tok : Nat)
  deriving Inhabited

private structure Block where
  path : Path := {}
  params : Vars := []
  steps : Array Step := #[]
  succ : List Nat := []
  args : List AnfAtom := []
  deriving Inhabited

private abbrev Build := StateM (Array Block)

private def reserve (p : Path) (params : Vars := []) : Build Nat := do
  let i := (← get).size
  modify (·.push {path := p,params})
  return i

private def sealBlock (i : Nat) (b : Block) : Build Unit := modify (·.set! i b)

private def Block.add (b : Block) (s : Step) := {b with steps := b.steps.push s}

mutual
private def build (ds : Array AnfFunDecl) (self : Nat) (js : List (Nat × Nat)) (i : Nat) (b : Block) : AnfExp → Build Unit
  | .letVal x r e rep =>
    let storage := if LowerM.frameEligible ds x r e then SlotRep.localScratchPtr else rep
    build ds self js i (b.add (.bind x r storage)) e
  | .dup _ e | .drop _ e => build ds self js i b e
  | .dropReuse x e => build ds self js i (b.add (.discard x)) e
  | .reset t x n ys e => build ds self js i (b.add (.reset t x n ys)) e
  | .jp j ps a e => do
    let h ← reserve (b.path.join j) ps
    let js := (j,h) :: js
    build ds self js h (← get)[h]! a
    build ds self js i b e
  | .jmp j xs => sealBlock i {b with succ := (js.lookup j).toList, args := xs}
  | .tailCall f xs =>
    if f == self then sealBlock i {b with succ := [0], args := xs}
    else sealBlock i (b.add (.read s!"tailCall f{f}" (fv xs)))
  | .ret a => sealBlock i (b.add (.read "return" (av a)))
  | .ifScalar c l r => do
    let x ← reserve (b.path.arm (some 1))
    let y ← reserve (b.path.arm (some 0))
    sealBlock i {(b.add (.read "ifScalar" (av c))) with succ := [x,y]}
    build ds self js x (← get)[x]! l
    build ds self js y (← get)[y]! r
  | .cases x as d => do
    let mut next ← buildArms ds self js b.path as
    if let some e := d then
      let j ← reserve (b.path.arm none)
      build ds self js j (← get)[j]! e
      next := j :: next
    sealBlock i {(b.add (.read "cases" [x])) with succ := next}
private def buildArms (ds : Array AnfFunDecl) (self : Nat) (js : List (Nat × Nat)) (p : Path) : List AnfAlt → Build (List Nat)
  | [] => pure []
  | .mk t _ ps a :: as => do
    let j ← reserve (p.arm (some t)) ps
    build ds self js j (← get)[j]! a
    return j :: (← buildArms ds self js p as)
end

private def opName : AnfRhs → String
  | .arrayPushCow .. => "arrayPushCow"
  | .arraySetCow .. => "arraySetCow"
  | .arraySwapCow .. => "arraySwapCow"
  | .arrayLen .. => "arrayLen"
  | .arrayGet .. => "arrayGet"
  | .arrayReplicate .. => "arrayReplicate"
  | .arrayReserve .. => "arrayReserve"
  | .mkArray .. => "mkArray"
  | .atom .. => "alias"
  | .prim .. => "prim"
  | .directCall i .. => s!"directCall f{i}"
  | .ctorBox .. => "ctorBox"
  | .reuseCtor .. => "reuseCtor"
  | .returnFields .. => "returnFields"
  | .readResult .. => "readResult"
  | .projField _ n => s!"projField {n}"
  | .mkPap .. => "mkPap"
  | .papData .. => "papData"
  | .applyN .. => "applyN"
  | .dispatch .. => "dispatch"
  | .runtimeCall (.literal _) _ => "literal"
  | .runtimeCall op _ => reprStr op

private def point (i : Nat) (b : Block) (op : String) (dst : Option Nat := none) : Point :=
  ⟨i,op,dst,b.path⟩

private def mutation : AnfRhs → Option Nat
  | .arraySetCow x .. | .arrayPushCow x .. | .arraySwapCow x .. => some x
  | .runtimeCall (.bytes op) (.var x :: _) => if op.consumes then some x else none
  | .runtimeCall (.flat _ op) (.var x :: _) => if op.consumes then some x else none
  | .runtimeCall .arrayPop [.var x] => some x
  | _ => none

/-- Search only successors of the mutation. Rebinding a name kills the
old value. A transfer itself is not a read, follow its formal to the
operation that needs the old value. RC housekeeping is not a witness. -/
private def laterRead (bs : Array Block) (start offset old : Nat) : Option (Point × Nat) := Id.run do
  let mut todo := #[(start,offset,old)]
  let mut seen := []
  -- A jump can introduce at most one new tracked name per formal.
  let bound := bs.size * (1 + bs.foldl (fun n b => n + b.params.length) 0) + 1
  for j in [:bound] do
    if j >= todo.size then break
    let (i,k,x) := todo[j]!
    let b := bs[i]!
    let mut killed := false
    for t in [k:b.steps.size] do
      match b.steps[t]! with
      | .bind y r _ =>
        if (reads r).contains x then return some (point i b (opName r) (some y),x)
        killed := x == y
      | .reset tok v _ ys =>
        if v == x then return some (point i b "reset" (some tok),x)
        killed := tok == x || ys.contains x
      | .read op xs => if xs.contains x then return some (point i b op,x)
      | .discard _ => pure ()
      if killed then break
    if killed then continue
    for q in b.succ do
      let ps := bs[q]!.params
      let mut names := (b.args.zip ps).filterMap fun (a,y) => if a == .var x then some y else none
      if q != 0 && !ps.contains x then names := x :: names
      for y in names do
        unless seen.contains (q,y) do
          seen := (q,y) :: seen
          todo := todo.push (q,0,y)
  return none

/- Forward must facts. Missing entries mean unknown. Empty arrays can
merge with a proven layout. A conflicting tag, stride or unknown writer
loses the fact, including when that writer is on a back edge. -/
private inductive Fact where
  | word
  | box (tag : UInt16) (width : Nat)
  | empty
  | rows (tag : UInt16) (width : Nat)
  | formal (x : Nat)
  | pap (target arity captures : Nat)
  | credit (n : Nat)
  deriving BEq, Inhabited

private abbrev Facts := List (Nat × Fact)

private def put (s : Facts) (x : Nat) (v : Option Fact) : Facts :=
  let rest := s.filter (·.1 != x)
  match v with
  | some a => (x,a) :: rest
  | none => rest

private def merge (a b : Fact) : Option Fact :=
  match a,b with
  | .empty,.rows .. => some b
  | .rows ..,.empty => some a
  | _,_ => if a == b then some a else none

private def meet (a b : Facts) : Facts :=
  a.filterMap fun (x,v) => do return (x,← merge v (← b.lookup x))

private def value (s : Facts) : AnfAtom → Option Fact
  | .scalar _ => some .word
  | .var x => s.lookup x

private def addRow (s : Facts) (prev : Fact) (a : AnfAtom) : Option Fact := do
  let .box t k ← value s a | none
  merge prev (.rows t k)

private def infer (s : Facts) (rep : SlotRep) (r : AnfRhs) : Option Fact := do
  if rep == .tagged63 || rep == .f64 then return .word
  if let .rawWord _ := rep then return .word
  match r with
  | .atom a => value s a
  | .prim .. | .arrayLen .. => return .word
  | .ctorBox t fs | .reuseCtor _ t fs =>
    -- TypedCore.structureCtor? requires index zero. Erasure leaves
    -- only that index and the payload, so also require uniform writers.
    guard (t == 0 && rep != .localScratchPtr && fs.length >= 2 && fs.length <= 8)
    guard ((fs.take (fs.length - rep.rawCount)).all fun a => value s a == some .word)
    return .box t fs.length
  | .mkArray xs => xs.foldlM (addRow s) Fact.empty
  | .arrayReserve _ => return .empty
  | .arrayReplicate _ a => addRow s .empty a
  | .arrayPushCow x a | .arraySetCow x _ a => addRow s (← s.lookup x) a
  | .arraySwapCow x .. | .runtimeCall .arrayPop [.var x] => s.lookup x
  | .arrayGet x _ none =>
    let .rows t k ← s.lookup x | none
    return .box t k
  | .mkPap f n xs => return .pap f n xs.length
  | _ => none

private def transfer (s : Facts) : Step → Facts
  | .bind x r rep =>
    let next := put s x (infer s rep r)
    match r with
    | .reuseCtor t .. => put next t none
    | _ => next
  | .discard t => put s t none
  | .reset t _ n ys =>
    put (ys.foldl (fun acc y => put acc y none) s) t
      (if n == ys.length then some (.credit n) else none)
  | .read .. => s

private def inputs (bs : Array Block) (tree : TreeScan.Tree) (d : AnfFunDecl) :
    Array (Option Facts) := Id.run do
  let init := d.params.map fun (x,_) =>
    let r := d.signature.rep x
    (x,if r == .tagged63 || r.wide then Fact.word else .formal x)
  let mut facts := (Array.replicate bs.size (none : Option Facts)).set! 0 (some init)
  -- Each discovered binding can weaken at most twice (empty → rows → unknown).
  let limit := bs.foldl (fun k b => k + b.params.length + b.steps.size + 1) 1
  for _ in [:2*bs.size*limit+1] do
    let mut changed := false
    for n in tree.rpo do
      let i := n.toNat
      let some src := facts[i]! | continue
      let b := bs[i]!
      let out := b.steps.foldl transfer src
      for q in b.succ do
        if q == 0 then continue
        let incoming := bs[q]!.params.zipIdx.foldl (fun f (x,j) =>
          put f x (b.args[j]?.bind (value out))) out
        let old := facts[q]!
        let next := (old.map (meet · incoming)).getD incoming
        if old != some next then
          facts := facts.set! q (some next)
          changed := true
    if !changed then break
  return facts

private def shapeFinding (site : Point) (s : Facts) (rep : SlotRep) (r : AnfRhs) : Option Cause := do
  -- Replicate and duplicate literal elements share a single shell.
  match r with
  | .mkArray xs => guard (xs.eraseDups.length == xs.length)
  | .arraySetCow .. | .arrayPushCow .. => pure ()
  | _ => none
  let .rows tag k ← infer s rep r | none
  let c ← slabClass k
  return .boxed site tag k (8 + slabBytes c - 8*k)

private def closureReason (self : Nat) (s : Facts) (r : AnfRhs) : Option (String × String) :=
  match r with
  | .applyN a xs =>
    match value s a with
    | some (.formal x) => some ("higher_order_param",s!"function parameter v{x} has no fixed target")
    | some (.pap g ar cap) =>
      if cap + xs.length != ar then
        some ("dynamic_table",s!"f{g} receives {cap}+{xs.length} arguments for arity {ar}")
      else some ("recursion_or_budget",s!"saturated f{g} remains indirect after specialization")
    | _ => some ("dynamic_table","apply target is unknown or escapes the closed label set")
  | .dispatch ts .. | .papData _ ts .. =>
    some ("dynamic_table",s!"Defunc table has {ts.length} labels")
  | .mkPap g n xs =>
    if self == g then some ("recursion_or_budget",s!"recursive f{g} captures {xs.length}/{n}")
    else some ("recursion_or_budget",s!"partial f{g} captures {xs.length}/{n} after specialization")
  | _ => none

private structure Debt where
  balance : Balance := {}
  bytes : Nat := 0
  first : Option Point := none
  deriving Inhabited

/-- A reset only pays for a reuse of that token. Releases on other arms,
dropped tokens and incompatible slab classes cannot mask allocations. -/
private def spend (debt : Debt) (site : Point) (s : Facts) (r : AnfRhs) : Debt := Id.run do
  let cost := match r with
    | .papData _ _ _ xs => FipModal.allocate (xs.length+1) none .done
    | _ => FipModal.step [] none (site.dst.getD 0) r .done
  let .spend c .. := cost | return debt
  if let .reuseCtor t _ fs := r then
    if let some (.credit n) := s.lookup t then
      if reuseFits n fs.length then return debt
  return ⟨debt.balance.event cost, debt.bytes + slabBytes c, debt.first <|> some site⟩

private def Debt.plus (a b : Debt) : Debt :=
  let deficits := a.balance.deficit.zipWith (· + ·) b.balance.deficit
  ⟨{deficit := deficits},a.bytes + b.bytes,a.first <|> b.first⟩

/-- Keep the most expensive path through one iteration. Never add
mutually exclusive arms or charge an inner loop's sites twice. -/
private def worst (tree : TreeScan.Tree) (pred : Array (List Nat)) (ds : Array Debt)
    (loop : NaturalLoop) : Debt := Id.run do
  let mut costs := Array.replicate ds.size ({} : Debt)
  let mut result : Debt := {}
  for id in tree.rpo do
    let i := id.toNat
    unless loop.blocks.contains i do continue
    let mut prior : Debt := {}
    if i != loop.header then
      for p in pred[i]! do
        if costs[p]!.bytes > prior.bytes then prior := costs[p]!
    let cost := prior.plus ds[i]!
    if cost.bytes > result.bytes then result := cost
    costs := costs.set! i cost
  return result

/-- Analyze the actual managed declaration. Join edges and self tail
calls enter the same dominator calculation as native back edges. -/
def sourceFindings (self : Nat) (d : AnfFunDecl) (ds : Array AnfFunDecl := #[])
    (os : LoopOrigins := []) : List Finding := Id.run do
  let entry : Block := {params := d.params.map Prod.fst}
  let blocks := ((build ds self [] 0 entry d.body).run #[entry]).2
  -- The TMC lowering accepts only complete terminal constructor spines.
  -- Its recorded origin means every direct self call continues the loop.
  let tmc := os.any fun | (_, .tmc) => true | _ => false
  let bs := if !tmc then blocks else blocks.map fun b =>
    let args := b.steps.findSome? fun
      | .bind _ (.directCall g xs) _ => if g == self then some xs else none
      | _ => none
    match args with
    | some xs => {b with succ := [0], args := xs}
    | none => b
  let mut pred := Array.replicate bs.size ([] : List Nat)
  for b in bs, i in [:bs.size] do
    for q in b.succ do pred := pred.modify q (i :: ·)
  let tree := TreeScan.buildTree pred (bs.map (·.succ))
  let loops := naturalLoops tree pred
  let facts := inputs bs tree d
  let mut findings := #[]
  let mut debts := Array.replicate bs.size ({} : Debt)
  let mut owners := Array.replicate bs.size (none : Option Nat)
  for b in bs, i in [:bs.size] do
    let some input := facts[i]! | continue
    let mut s := input
    let headers := enclosing loops i
    owners := owners.set! i headers.getLast?
    let row := fun c w n => Finding.mk d.name self c (score headers w n) headers true
    let mut debt : Debt := {}
    for step in b.steps, k in [:b.steps.size] do
      let change := match step with
        | .bind x r _ => (mutation r).map (fun v => (v,x,opName r))
        | .reset t x .. => some (x,t,"reset")
        | _ => none
      if let some (old,x,op) := change then
        if old != x then
          if let some (later,via) := laterRead bs i (k+1) old then
            findings := findings.push (row (.cow (point i b op (some x)) old later via) 64 0)
      if let .bind x r rep := step then
        let site := point i b (opName r) (some x)
        if let some cause@(.boxed _ _ _ saved) := shapeFinding site s rep r then
          let count := match r with | .mkArray xs => xs.length | _ => 1
          findings := findings.push (row cause (12 * count) (saved * count))
        if !headers.isEmpty then
          if let some (why,detail) := closureReason self s r then
            findings := findings.push (row (.closure site why detail) 24 0)
          if rep != .localScratchPtr then debt := spend debt site s r
      s := transfer s step
    debts := debts.set! i debt
  for l in loops do
    let ds := debts.mapIdx fun i a => if owners[i]! == some l.header then a else {}
    let debt := worst tree pred ds l
    if let some first := debt.first then
      let hs := enclosing loops l.header
      let counts := debt.balance.deficit.toList
      let why := Cause.deficit first counts debt.bytes
      findings := findings.push ⟨d.name,self,why,score hs (8 * counts.sum) debt.bytes,hs,true⟩
  return findings.toList

private def joinOrigin (f : TreeScan.FlowFlat) (os : LoopOrigins) (h : Nat) : Option Nat :=
  f.bodies[h]!.findSome? fun
    | .observePt id _ => match os.lookup id with
      | some (.joinPoint j) => some j
      | _ => none
    | _ => none

private def slowCalls (m : SinterModule) (rt : Nat) (p : Pressure) : List (Call × String) :=
  p.calls.filterMap fun c => do
    guard (c.target < rt)
    let name := (← m.funcs[c.target]?).name
    guard (["nat_add_slow","nat_mul_slow","nat_div_slow","nat_mod_slow"].contains name)
    return (c,name)

/-- Keep one peak per function so a large loop cannot rank again for
the enclosing frame. Require actual references to a spill home. -/
private def cliff (name : String) (self : Nat) (hs : List Nat) (p : Pressure)
    (x a : AllocPlan) : Option Finding := do
  guard (p.peak >= 10)
  let xs := p.spills x hs.isEmpty
  let as := p.spills a hs.isEmpty
  let refs := max (xs.reloads + xs.stores) (as.reloads + as.stores)
  guard (refs > 0)
  let work := p.peak - 9 + 2 * (1 + refs.log2) + max xs.slots as.slots
  return ⟨name,self,.spill p.peakBlock p.peak xs as,score hs work 0,hs,false⟩

def nativeFindings (m : SinterModule) (rt self : Nat) (fn : SinterFunc)
    (x a : AllocPlan) (origins : LoopOrigins := []) : List Finding := Id.run do
  let f := TreeScan.analyze fn
  let loops := naturalLoops f.toTree f.pred
  let whole := pressure fn f (List.range fn.blocks.size) true
  let mut best := cliff fn.name self [] whole x a
  let mut hits := []
  for l in loops do
    let hs := enclosing loops l.header
    let p := pressure fn f l.blocks false
    if let some hit := cliff fn.name self hs p x a then
      if best.all (·.score < hit.score) then best := some hit
    -- NatLoopUnswitch emits a guarded hot and exact cold copy with the
    -- same join origin. Do not diagnose the required fallback as a miss.
    if let some j := joinOrigin f origins l.header then
      if loops.any (fun other => other.header != l.header &&
          joinOrigin f origins other.header == some j) then continue
    let calls := (slowCalls m rt p).filter fun (c,_) =>
      (enclosing loops c.block).getLast? == some l.header
    if !calls.isEmpty then
      hits := Finding.mk fn.name self (.slow calls) (score hs (16 * calls.length) 0) hs false :: hits
  return best.toList ++ hits.reverse

/-- Runtime helpers are evidence for their callers. They are outside the
ranking, as are synthetic dispatch stubs after the managed declarations. -/
def diagnose (artifact : Sinter.Frontend.ExecutableArtifact) (m : SinterModule) (rt : Nat)
    (x : X64.X64ModWitness) (a : Arm64.Arm64ModWitness) : List Finding := Id.run do
  let mut out := #[]
  let ds := artifact.managed.toArray
  for d in ds, i in [:ds.size] do
    let idx := rt + i
    let fn := m.funcs[idx]!
    let os := artifact.origins[i]?.getD []
    let native := nativeFindings m rt i fn x.funcs[idx]!.alloc a.funcs[idx]!.alloc os
    out := out ++ (sourceFindings i d ds os).toArray ++ native.toArray
  return out.toList

private def insertBest (f : Finding) : Nat → List Finding → List Finding
  | 0, _ => []
  | _+1, [] => [f]
  | k+1, g :: gs =>
    if f.score > g.score then f :: (g :: gs).take k else g :: insertBest f k gs

/-- Preserve declaration order on ties. Keep a bounded shortlist for
normal reports and use stable merge sort for large exports. -/
def rank (rows : List Finding) (top : Nat := 20) : List Finding :=
  if top <= 64 then rows.foldl (fun best f => insertBest f top best) []
  else (rows.mergeSort (fun a b => a.score >= b.score)).take top

private def Point.json (p : Point) : String :=
  obj ([("block",toString p.block),("op",quote p.op),("dst",opt p.dst)] ++ p.path.fields)

private def Point.label (p : Point) : String :=
  let dst := (p.dst.map fun x => s!"v{x} = ").getD ""
  let joins := String.join (p.path.joins.reverse.map fun j => s!" jp{j}")
  s!"b{p.block}{joins} {dst}{p.op}"

private def stackFields (s : Spills) :=
  obj [("spillCount",toString s.count),("spillSlots",toString s.slots),
       ("stores",toString s.stores),("reloads",toString s.reloads)]

private def stackText (s : Spills) :=
  s!"{s.count} spilled in {s.slots} slots ({s.stores} defs, {s.reloads} uses)"

private def Cause.fields : Cause → List (String × String)
  | .cow p x q y => [("mutation",p.json),("operand",toString x),("laterRead",q.json),("readVar",toString y)]
  | .boxed p t k saved => [("site",p.json),("constructorTag",toString t),
      ("strideWords",toString k),("bytesSavedPerElement",toString saved)]
  | .closure p why detail => [("site",p.json),("reason",quote why),("detail",quote detail)]
  | .deficit p counts bytes =>
    [("site",p.json),("deficits",nums counts),("bytesPerIteration",toString bytes)]
  | .spill b n xs as => [("block",toString b),("registerPressurePeak",toString n),
      ("x86_64",stackFields xs),("arm64",stackFields as)]
  | .slow cs => [("calls",arr (cs.map fun (c,n) =>
      obj [("target",quote n),("block",toString c.block),("pc",toString c.pc)]))]

private def Cause.message : Cause → String
  | .cow p x q y =>
    s!"{p.label} consumes v{x}, then {q.label} reads v{y}. Sharing (RC >= 2) blocks in-place reuse."
  | .boxed p t k saved =>
    s!"{p.label} stores tag {t} in {k}-word boxes. Estimate {saved} B saved per distinct row."
  | .closure p why detail => s!"{p.label} remains in the loop ({why}). {detail}."
  | .deficit p counts bytes =>
    s!"{p.label} is the first unmatched allocation. {bytes} B/iteration on this path, classes 0..8 {counts}."
  | .spill b n xs as =>
    s!"b{b} peaks at {n} live values. x86-64 {stackText xs}, ARM64 {stackText as}."
  | .slow cs => "Residual " ++ String.intercalate ", " (cs.map fun (c,n) =>
      s!"{n} at b{c.block}/pc{c.pc}") ++ "."

private def Cause.action : Cause → String
  | .cow .. => "Move the read before the update or thread the updated value through the continuation."
  | .boxed .. => "Check the scalar RepIso and keep the array in FlatStructArray layout through all consumers."
  | .closure _ why _ =>
    if why == "higher_order_param" then "Specialize the caller with the concrete function argument."
    else if why == "dynamic_table" then "Close the Defunc target set and saturate each call."
    else "Pass captures to a direct worker and check the recursion and specialization budgets."
  | .deficit .. => "Carry a unique matching reset token to reuseCtor or return the payload unboxed."
  | .spill .. => "Shorten ranges across the peak block or split the loop-carried state."
  | .slow .. => "Prove a no-overflow bound for UInt64 loop unswitching and retain an exact fallback."

private def Finding.json (f : Finding) (i : Nat) :=
  obj ([("rank",toString i),("kind",quote f.cause.kind),("score",toString f.score),
        ("declaration",quote f.name),("anfIndex",toString f.index),
        ("ir",quote (if f.anf then "anf" else "ssa")),("loopHeaders",nums f.headers),
        ("message",quote f.cause.message),("suggestion",quote f.cause.action)] ++ f.cause.fields)

private def Finding.text (f : Finding) (i : Nat) :=
  let ir := if f.anf then "ANF" else "SSA"
  let loops := if f.headers.isEmpty then "" else s!" loops {f.headers}"
  s!"#{i}  {f.score}  {f.cause.kind}  {f.name}  (f{f.index}, {ir}{loops})\n    {f.cause.message}\n    {f.cause.action}"

def render (rows : List Finding) (functions : Nat) (partialDefs : Bool) (top : Nat) (json : Bool) :=
  let selected := rank rows top
  if json then
    obj [("schema",quote "sinter.doctor.v1"),("functions",toString functions),
         ("containsPartialDefs",toString partialDefs),("totalFindings",toString rows.length),
         ("top",toString top),("assumedLoopVisits","8"),
         ("findings",arr (selected.zipIdx.map fun (f,i) => f.json (i+1)))]
  else
    let partialNote := if partialDefs then " (includes partial definitions)" else ""
    let title := s!"Sinter doctor | {functions} functions{partialNote} | {selected.length} of {rows.length} findings"
    let legend := "Static scores assume 8 visits per loop. Spill traffic counts SSA references."
    String.intercalate "\n" ([title,legend] ++ selected.zipIdx.map fun (f,i) => f.text (i+1))

def report (artifact : Sinter.Frontend.ExecutableArtifact) (m : SinterModule) (rt : Nat)
    (x : X64.X64ModWitness) (a : Arm64.Arm64ModWitness) (top : Nat) (json : Bool) :=
  render (diagnose artifact m rt x a) artifact.managed.length artifact.containsPartialDefs top json

end Sinter.Foundry.Doctor
