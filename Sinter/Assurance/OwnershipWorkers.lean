/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.CprUnbox
import Sinter.Assurance.OwnershipBoundary

/-! A returned product is a logical ownership root until its last lane
is transferred. Neither publication nor consumption allocates or frees a
physical constructor. The public wrapper alone reboxes the payload. -/
set_option autoImplicit false
namespace Sinter.Assurance.OwnershipWorkers
open Perceus Perceus.RcSound WorkerResults

local instance {α β : Type} [Zero β] : Zero (α → β) := ⟨fun _ => 0⟩
local instance {α β : Type} [Add β] : Add (α → β) := ⟨fun f g i => f i + g i⟩

variable {h : RcHeap} {a : Nat} {tag : UInt16} {vs : List RcVal} {ps : List PureVal}
  {R : Counts} {T : Holes} {e : RcEnv} {pe : PureEnv}

/-- The reference evaluator records a logical cell without charging a
    physical allocation. The cell covers exactly the transferred edges. -/
def snapshot (h : RcHeap) (tag : UInt16) (vs : List RcVal) : RcHeap :=
  {h with cells := h.cells.push (.live 1 (.ctor tag vs))}

theorem publish {args : List AnfAtom} {rest : RcEnv}
    (take : e.consumeAtoms args = .ok (vs,rest)) (d : Decls) (n : Nat) (t : UInt16) :
    evalRcRhs (n+1) d h e (.returnFields t args) =
      .ok (.ptr h.cells.size,snapshot h t vs,rest) := by
  rw [evalRcRhs,take]
  rfl

theorem snapshot_owned (b : Balanced h (refs vs + R) T) (rel : ValRelList h vs ps)
    (t : UInt16) :
    let g := snapshot h t vs
    Balanced g (ref (.ptr h.cells.size) + R) T ∧
      g.getCell h.cells.size = .live 1 (.ctor t vs) ∧ ValRelList g vs ps ∧ Keeps h g := by
  obtain ⟨bg,kg⟩ := allocate (pl := .ctor t vs) (R := R) b
  let g := snapshot h t vs
  have copy : g.cells = (h.allocFresh (.ctor t vs)).2.cells := rfl
  have keep : Keeps h g := fun _ _ hv => sameCells copy _ _ (kg _ _ hv)
  refine ⟨bg.copy copy,?_,rel.map_rel (fun hv => keep _ _ hv),keep⟩
  exact getCell_allocFresh_self h (.ctor t vs)

/-- A completed sequence of reads consumes only the snapshot. Payload
    multiplicities become external roots. Existing pins and reuse holes
    survive even when the caller and the result share descendants. -/
theorem transfer (b : Balanced h (ref (.ptr a) + R) T)
    (live : h.getCell a = .live 1 (.ctor tag vs)) (rel : ValRelList h vs ps) :
    let g := h.setCell a .free
    Balanced g (refs vs + R) T ∧ ValRelList g vs ps ∧ Frame h g R := by
  have lt := live_implies_lt_size h live
  obtain ⟨tok,fs,j,step,bj,hj,fj,_⟩ := reset b (.ctor (by decide) live rel)
  simp [RcHeap.resetCtor,live,rel.length_eq] at step
  obtain ⟨rfl,rfl,rfl⟩ := step
  obtain ⟨g,free,bg,keep⟩ := freeHole bj
  simp [RcHeap.dropReuseTok,getCell_setCell_self h lt] at free
  have eq : (h.setCell a .free).cells = g.cells := by
    subst g
    simp [RcHeap.setCell,lt,Array.set!,Array.setIfInBounds_setIfInBounds]
  exact ⟨bg.copy eq,hj.map_rel (fun hv => sameCells eq _ _ (keep _ _ hv)),
    fun _ _ hv pin => sameCells eq _ _ (keep _ _ (fj _ _ hv pin))⟩

/-- The consumed prefix records both the physical lane number and the
    logical binder. The suffix cannot read the spent snapshot. -/
inductive Reads (x : Nat) : Nat → List SlotRep → AnfExp → List Nat → AnfExp → Prop where
  | done {b : AnfExp} (i : Nat) (dead : expMentionsVar x b = false) : Reads x i [] b [] b
  | step {i y : Nat} {rs : List SlotRep} {b tail : AnfExp} {ys : List Nat}
      (lane rep : SlotRep) (fresh : x ≠ y) (next : Reads x (i+1) rs b ys tail) :
      Reads x i (lane::rs) (.letVal y (.readResult x (some i) lane.wide) b rep) (y::ys) tail

variable {x i : Nat} {rs : List SlotRep} {code tail : AnfExp} {ys : List Nat}
  {seen : BitSet}

theorem lanes_reads (test : lanes x i rs code = true)
    (bound : seen.contains x = true) (clean : NoShadowExp seen code = true) :
    ∃ ys tail, Reads x i rs code ys tail := by
  induction rs generalizing i code seen with
  | nil =>
    simp only [lanes,Bool.not_eq_true'] at test
    exact ⟨_,_,.done i test⟩
  | cons lane rs ih =>
    cases code <;> try contradiction
    rename_i y rhs b rep
    cases rhs <;> try contradiction
    rename_i z idx raw
    cases idx <;> try contradiction
    simp only [lanes,Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,test⟩ := test
    simp only [NoShadowExp,AlphaHygiene.scan,AlphaHygiene.mark] at clean
    split at clean <;> try contradiction
    rename_i miss
    obtain ⟨ys,tail,h⟩ := ih test (seen := seen.insert y)
      (by simp [BitSet.contains_insert,bound]) clean
    exact ⟨_,_,.step lane rep (by rintro rfl; contradiction) h⟩

theorem Reads.length (reads : Reads x i rs code ys tail) : ys.length = rs.length := by
  induction reads <;> simp_all

theorem Reads.dead (reads : Reads x i rs code ys tail) : expMentionsVar x tail = false := by
  induction reads <;> assumption

theorem Reads.pure (reads : Reads x i rs code ys tail)
    (src : pe.lookup? x = some (.ctor tag ps)) (len : ps.length = i + rs.length)
    (n : Nat) (d : Decls) (js : List PureJp) :
    evalPureExp (n + 1 + rs.length) d pe js code =
      evalPureExp (n+1) d (pe.bindMany ys (ps.drop i)) js tail := by
  induction reads generalizing pe with
  | done => rfl
  | @step i y rest b last names lane rep ne next ih =>
    rw [List.length_cons] at len ⊢
    have pos : i < ps.length := by omega
    have hit : (pe.bind y ps[i]).lookup? x = some (.ctor tag ps) := by
      simpa [PureEnv.lookup?,PureEnv.bind,Ne.symm ne] using src
    rw [← Nat.add_assoc,evalPureExp,show n+1+rest.length = n+rest.length+1 by omega,
      evalPureRhs.eq_def,List.drop_eq_getElem_cons pos]
    simp only [src,List.getElem?_eq_getElem pos]
    rw [show n+rest.length+1 = n+1+rest.length by omega]
    exact ih hit (by omega)

theorem Reads.rc (reads : Reads x i rs code ys tail)
    (rc : e.peekVar? x = some (.ptr a)) (live : h.getCell a = .live 1 (.ctor tag vs))
    (len : vs.length = i + rs.length) (n : Nat) (d : Decls) (js : List RcJp) :
    evalRcExp (n + 1 + rs.length) d h e js code =
      evalRcExp (n+1) d (if rs.isEmpty then h else h.setCell a .free)
        (e.bindOwnedMany ys (vs.drop i)) js tail := by
  induction reads generalizing h e with
  | done => rfl
  | @step i y rest b last names lane rep ne next ih =>
    rw [List.length_cons] at len ⊢
    have pos : i < vs.length := by omega
    have hit : (e.bindOwned y vs[i]).peekVar? x = some (.ptr a) := by
      simpa [RcEnv.peekVar?,RcEnv.bindOwned,Ne.symm ne] using rc
    have run : evalRcExp (n+1+rest.length+1) d h e js
        (.letVal y (.readResult x (some i) lane.wide) b rep) =
        evalRcExp (n+1+rest.length) d (if i = vs.length - 1 then h.setCell a .free else h)
          (e.bindOwned y vs[i]) js b := by
      rw [evalRcExp,show n+1+rest.length = n+rest.length+1 by omega,evalRcRhs.eq_def]
      simp only [rc]
      simp only [live,List.getElem?_eq_getElem pos,Option.some.injEq,beq_iff_eq]
      rfl
      all_goals simp
    rw [← Nat.add_assoc,run,List.drop_eq_getElem_cons pos]
    cases rest with
    | nil =>
      rw [ite_eq_left (show i = vs.length - 1 by simp at len; omega)]
      cases next
      rfl
    | cons r rs =>
      rw [ite_eq_right (show i ≠ vs.length - 1 by simp at len; omega)]
      exact ih hit live (by rw [List.length_cons] at len ⊢; omega)

/-- All successful lane checks yield a single continuation for both
    interpreters. Its payload bindings own the former snapshot edges.
    The inactive source name can stay in the environment because the
    continuation cannot refer to it. -/
theorem lanes_transfer (test : lanes x 0 rs code = true) (nonempty : rs ≠ [])
    (bound : seen.contains x = true) (clean : NoShadowExp seen code = true)
    (rc : e.peekVar? x = some (.ptr a)) (src : pe.lookup? x = some (.ctor tag ps))
    (live : h.getCell a = .live 1 (.ctor tag vs)) (rel : ValRelList h vs ps)
    (len : ps.length = rs.length) (b : Balanced h (ref (.ptr a) + R) T) :
    ∃ ys tail, ys.length = rs.length ∧ expMentionsVar x tail = false ∧
      (∀ n d js, evalPureExp (n+1+rs.length) d pe js code =
        evalPureExp (n+1) d (pe.bindMany ys ps) js tail) ∧
      (∀ n d js, evalRcExp (n+1+rs.length) d h e js code =
        evalRcExp (n+1) d (h.setCell a .free) (e.bindOwnedMany ys vs) js tail) ∧
      Balanced (h.setCell a .free) (refs vs + R) T ∧
      ValRelList (h.setCell a .free) vs ps ∧ Frame h (h.setCell a .free) R := by
  obtain ⟨ys,tail,reads⟩ := lanes_reads test bound clean
  refine ⟨ys,tail,reads.length,reads.dead,?_,?_,transfer b live rel⟩
  · exact reads.pure src (by simpa)
  · simpa [nonempty] using reads.rc rc live (by simp [rel.length_eq,len])

/-- The sum discriminant never consumes a payload, including a single
    payload at index zero. -/
theorem read_tag (rc : e.peekVar? x = some (.ptr a)) (src : pe.lookup? x = some (.ctor tag ps))
    (live : h.getCell a = .live 1 (.ctor tag vs)) (n : Nat) (d : Decls) :
    evalPureRhs (n+1) d pe (.readResult x none false) = some (.scalar tag.toUInt64) ∧
    evalRcRhs (n+1) d h e (.readResult x none false) = .ok (.scalar tag.toUInt64,h,e) := by
  constructor
  · rw [evalPureRhs.eq_def]
    simp [src]
  · rw [evalRcRhs.eq_def]
    simp only [rc,live]
    rfl

open AlphaHygiene in
private theorem select {as : List AnfAlt} {finish : BitSet} (tag : UInt64)
    (ok : scanArms as seen = some finish) (pin : seen.contains x = true) (h : RcHeap) :
    match findMatchingPureAlt (.scalar tag) as with
    | none => findMatchingRcAlt h (.scalar tag) as = .ok none
    | some (xs,fs,b) => xs = [] ∧ fs = [] ∧ findMatchingRcAlt h (.scalar tag) as = .ok (some ([],b)) ∧
        ∃ start, start.contains x = true ∧ NoShadowExp start b = true := by
  induction as generalizing seen with
  | nil => rfl
  | cons arm as ih =>
    cases arm with
    | mk t sc ys b =>
      rw [scanArms,Option.bind_eq_some_iff] at ok
      obtain ⟨middle,hb,rest⟩ := ok
      obtain ⟨start,add,body⟩ := Option.bind_eq_some_iff.mp hb
      have keep := (Production.marks add).2.2 x (.inr pin)
      have tail := ih rest (Production.scan_more b body x keep)
      cases sc
      · exact tail
      by_cases hit : (tag == t.toUInt64 && ys.isEmpty) = true <;>
        simp only [findMatchingPureAlt,findMatchingRcAlt,hit,↓reduceIte]
      · exact ⟨trivial,trivial,trivial,start,keep,Option.isSome_iff_exists.mpr ⟨_,body⟩⟩
      · exact tail

/-- A validated tagged consumer either claims the common layout
immediately or tests the actual tag and follows the same arm in both
interpreters. The cost of dispatch is zero or one step. -/
theorem tagged_route {shape : ResultShape} {arm : ResultArm} {y : Nat}
    (protocol : tagged x y shape code = true) (member : arm ∈ shape.arms)
    (rc : e.peekVar? y = some (.scalar arm.tag.toUInt64))
    (src : pe.lookup? y = some (.scalar arm.tag.toUInt64))
    (bound : seen.contains x = true) (clean : NoShadowExp seen code = true) (h : RcHeap) :
    ∃ skip : Nat, skip ≤ 1 ∧ ∃ b ys last, Reads x 0 arm.fields b ys last ∧
      (∀ n d js, evalPureExp (n+skip) d pe js code = evalPureExp n d pe js b) ∧
      (∀ n d js, evalRcExp (n+skip) d h e js code = evalRcExp n d h e js b) := by
  have ok := List.all_eq_true.mp protocol arm member
  rcases Bool.or_eq_true_iff.mp ok with common | branch
  · obtain ⟨ys,last,reads⟩ := lanes_reads common bound clean
    exact ⟨0,by decide,code,ys,last,reads,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  cases code <;> try contradiction
  rename_i z as fb
  simp only [Bool.and_eq_true,beq_iff_eq] at branch
  obtain ⟨rfl,branch⟩ := branch
  obtain ⟨finish,hyg⟩ := Option.isSome_iff_exists.mp clean
  rw [AlphaHygiene.scan,Option.bind_eq_some_iff] at hyg
  obtain ⟨mid,ha,hf⟩ := hyg
  have matched := select arm.tag.toUInt64 ha bound h
  cases found : findMatchingPureAlt (.scalar arm.tag.toUInt64) as with
  | none =>
    rw [found] at matched branch
    cases fb <;> try contradiction
    rename_i b
    obtain ⟨ys,last,reads⟩ := lanes_reads (code := b) branch (Production.arms_more as ha _ bound)
      (Option.isSome_iff_exists.mpr ⟨_,hf⟩)
    refine ⟨1,by decide,b,ys,last,reads,?_,?_⟩
    · intro n d js; simp [evalPureExp,src,found]
    · intro n d js; simp [evalRcExp,rc,matched,Bind.bind,Except.bind]
  | some triple =>
    obtain ⟨xs,fs,b⟩ := triple
    rw [found] at matched branch
    obtain ⟨rfl,rfl,hit,start,pin,ok⟩ := matched
    obtain ⟨ys,last,reads⟩ := lanes_reads branch pin ok
    refine ⟨1,by decide,b,ys,last,reads,?_,?_⟩
    · intro n d js; simp [evalPureExp,src,found,PureEnv.bindMany]
    · intro n d js; simp [evalRcExp,rc,hit,Bind.bind,Except.bind]

/-- Once a sum tag is available, the selected arm transfers its actual
    payload in order. The conclusion also covers dispatch by default. -/
theorem tagged_transfer {shape : ResultShape} {arm : ResultArm} {y : Nat}
    (protocol : tagged x y shape code = true) (member : arm ∈ shape.arms)
    (rcTag : e.peekVar? y = some (.scalar arm.tag.toUInt64))
    (srcTag : pe.lookup? y = some (.scalar arm.tag.toUInt64))
    (bound : seen.contains x = true) (clean : NoShadowExp seen code = true)
    (rc : e.peekVar? x = some (.ptr a)) (src : pe.lookup? x = some (.ctor arm.tag ps))
    (live : h.getCell a = .live 1 (.ctor arm.tag vs)) (rel : ValRelList h vs ps)
    (len : ps.length = arm.size) (ne : arm.fields ≠ [])
    (b : Balanced h (ref (.ptr a) + R) T) :
    ∃ skip : Nat, skip ≤ 1 ∧ ∃ ys tail, ys.length = arm.size ∧ expMentionsVar x tail = false ∧
      (∀ n d js, evalPureExp (n+1+arm.size+skip) d pe js code =
        evalPureExp (n+1) d (pe.bindMany ys ps) js tail) ∧
      (∀ n d js, evalRcExp (n+1+arm.size+skip) d h e js code =
        evalRcExp (n+1) d (h.setCell a .free) (e.bindOwnedMany ys vs) js tail) ∧
      Balanced (h.setCell a .free) (refs vs + R) T ∧
      ValRelList (h.setCell a .free) vs ps ∧ Frame h (h.setCell a .free) R := by
  obtain ⟨skip,cost,body,ys,last,reads,pure,run⟩ :=
    tagged_route protocol member rcTag srcTag bound clean h
  refine ⟨skip,cost,ys,last,reads.length,reads.dead,?_,?_,transfer b live rel⟩
  · intro n d js
    rw [pure]
    exact reads.pure src (by simpa [ResultArm.size] using len) n d js
  · intro n d js
    rw [run]
    simpa [ne,ResultArm.size] using reads.rc rc live (by simpa [ResultArm.size] using rel.length_eq.trans len) n d js

/-- Nullary arms return an immediate. The first tag read and any scalar
    dispatch preserve the entire heap. No payload transfer is needed. -/
theorem nullary_transfer {shape : ResultShape} {arm : ResultArm} {y : Nat} {rep : SlotRep}
    (sum : shape.tagged = true) (member : arm ∈ shape.arms) (empty : arm.fields = [])
    (protocol : consumes x shape (.letVal y (.readResult x none false) code rep) = true)
    (rc : e.peekVar? x = some (.scalar arm.tag.toUInt64))
    (src : pe.lookup? x = some (.scalar arm.tag.toUInt64))
    (bound : seen.contains x = true)
    (clean : NoShadowExp seen (.letVal y (.readResult x none false) code rep) = true) (h : RcHeap) :
    ∃ skip : Nat, skip ≤ 1 ∧ ∃ last, expMentionsVar x last = false ∧
      (∀ n d js, evalPureExp (n+1+skip+1) d pe js (.letVal y (.readResult x none false) code rep) =
        evalPureExp (n+1) d (pe.bind y (.scalar arm.tag.toUInt64)) js last) ∧
      (∀ n d js, evalRcExp (n+1+skip+1) d h e js (.letVal y (.readResult x none false) code rep) =
        evalRcExp (n+1) d h (e.bindOwned y (.scalar arm.tag.toUInt64)) js last) := by
  simp only [consumes,rhsTouchesVar,beq_self_eq_true,sum,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte] at protocol
  simp only [NoShadowExp,AlphaHygiene.scan,AlphaHygiene.mark] at clean
  split at clean <;> try contradiction
  have hit : (e.bindOwned y (.scalar arm.tag.toUInt64)).peekVar? y =
      some (.scalar arm.tag.toUInt64) := by simp [RcEnv.bindOwned,RcEnv.peekVar?]
  have read : (pe.bind y (.scalar arm.tag.toUInt64)).lookup? y =
      some (.scalar arm.tag.toUInt64) := by simp [PureEnv.bind,PureEnv.lookup?]
  obtain ⟨skip,cost,b,ys,last,reads,pure,run⟩ :=
    tagged_route protocol member hit read (seen := seen.insert y)
      (by simp [BitSet.contains_insert,bound]) clean h
  rw [empty] at reads
  cases reads with
  | done _ dead =>
    refine ⟨skip,cost,b,dead,?_,?_⟩
    · intro n d js
      rw [evalPureExp,show n+1+skip = n+skip+1 by omega,evalPureRhs.eq_def]
      simp only [src]
      rw [show n+skip+1 = n+1+skip by omega]
      exact pure (n+1) d js
    · intro n d js
      rw [evalRcExp,show n+1+skip = n+skip+1 by omega,evalRcRhs.eq_def]
      simp only [rc]
      rw [show n+skip+1 = n+1+skip by omega]
      exact run (n+1) d js
      all_goals simp

def source : AnfModule :=
  ⟨[{name := "pair", params := [(0,.owned),(1,.owned)], nextFreshId := 3,
     body := .letVal 2 (.ctorBox 3 [.var 0,.var 1]) (.ret (.var 2))},
    {name := "first", params := [(0,.owned),(1,.owned)], nextFreshId := 4,
     body := .letVal 2 (.directCall 0 [.var 0,.var 1])
       (.letVal 3 (.projField 2 0) (.ret (.var 3)))}],1⟩

def split : AnfModule := (CprUnbox.lower? (CprUnbox.run source)).getD ⟨[],0⟩

def adapter := {split with entryFunc := 0}

private theorem encode_pair (p q : PureVal) :
    ∃ v w h, encodeArgs {} [p,q] = ([v,w],h) ∧ ValRelList h [v,w] [p,q] ∧
      Balanced h (refs [v,w] + 0) 0 := by
  have sound := encodeArgs_sound [p,q] balancedNil
  unfold RcSound.EncodedList at sound
  cases eq : encodeArgs {} [p,q] with
  | mk vs h =>
    rw [eq] at sound
    obtain ⟨rel,b,_⟩ := sound
    have len := rel.length_eq
    rcases vs with _|⟨v,_|⟨w,_|_⟩⟩ <;> try contradiction
    exact ⟨v,w,h,rfl,rel,b⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

/-- Both the generated public adapter and the selected projection caller
    satisfy the protocol. The third procedure is their worker. -/
theorem producer_protocol :
    CprUnbox.lower? (CprUnbox.run source) = some split ∧
    split.funcs.length = 3 ∧ PureScope split ∧ ResultSources split := by
  have len : split.funcs.length = 3 := by witness_refl
  have wf : split.funcs.all (fun d => NoShadowDecl d &&
      Syntax.body split (d.params.map Prod.fst) [] d.body) = true := by witness_refl
  have valid : split.funcs.all (fun d => Syntax.results false
      (fun i => split.funcs[i]?.any (·.signature.returns.isSome)) [] d.body &&
      WorkerResults.check split d) = true := by witness_refl
  refine ⟨by witness_refl,len,⟨?_,?_⟩,List.all_eq_true.mp valid⟩
  · rw [len,show split.entryFunc = 1 by witness_refl]; decide
  · intro d hd
    exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp wf d hd)

private def pairReads (slot : Nat) (b : AnfExp) :=
  AnfExp.letVal 4 (.readResult slot (some 0) false)
    (.letVal 5 (.readResult slot (some 1) false) b)

private theorem pair_transfer {v w : RcVal} {slot : Nat} {b : AnfExp}
    (live : h.getCell a = .live 1 (.ctor tag [v,w]))
    (four : slot ≠ 4) (five : slot ≠ 5) (dead : expMentionsVar slot b = false)
    (n : Nat) (d : Decls) :
    evalRcExp (n+3) d h {owned := [(slot,.ptr a)]} [] (pairReads slot b) =
      evalRcExp (n+1) d (h.setCell a .free)
        {owned := [(5,w),(4,v),(slot,.ptr a)]} [] b := by
  have seq : Reads slot 0 [.scannedPtr 0,.scannedPtr 0] (pairReads slot b) [4,5] b :=
    .step _ _ four (.step _ _ five (.done _ dead))
  exact seq.rc (e := {owned := [(slot,.ptr a)]})
    (by simp [RcEnv.peekVar?]) live rfl n d []

private def released (h : RcHeap) (v w : RcVal) (t : UInt16 := 3) :=
  (snapshot h t [v,w]).setCell h.cells.size .free

private theorem project_run {p q : PureVal} {v w : RcVal}
    (enc : encodeArgs {} [p,q] = ([v,w],h)) (n : Nat) :
    evalRcModule (n+6) (perceusCompileModule split) [p,q] =
      (do let g ← (released h v w).dropVal (n+2) w
          return (v,g)) := by
  let b := AnfExp.drop 5 (.letVal 3 (.atom (.var 4)) (.ret (.var 3)))
  let d := (perceusCompileModule split).funcs
  unfold evalRcModule
  rw [enc]
  refine Eq.trans (b := evalRcExp (n+5) d (snapshot h 3 [v,w])
    {owned := [(2,.ptr h.cells.size)]} [] (pairReads 2 b)) (by witness_refl) ?_
  have live : (snapshot h 3 [v,w]).getCell h.cells.size = .live 1 (.ctor 3 [v,w]) :=
    getCell_allocFresh_self h (.ctor 3 [v,w])
  rw [pair_transfer (slot := 2) (b := b) live (by decide) (by decide) (by rfl) (n+2) d]
  rfl

private theorem adapter_run {p q : PureVal} {v w : RcVal}
    (enc : encodeArgs {} [p,q] = ([v,w],h)) :
    let g := released h v w
    evalRcModule 8 (perceusCompileModule adapter) [p,q] =
      .ok (.ptr g.cells.size,(g.allocFresh (.ctor 3 [v,w])).2) := by
  intro g
  let b := AnfExp.letVal 6 (.ctorBox 3 [.var 4,.var 5]) (.ret (.var 6))
  let d := (perceusCompileModule adapter).funcs
  unfold evalRcModule
  rw [enc]
  refine Eq.trans (b := evalRcExp 7 d (snapshot h 3 [v,w])
    {owned := [(3,.ptr h.cells.size)]} [] (pairReads 3 b)) (by witness_refl) ?_
  have live : (snapshot h 3 [v,w]).getCell h.cells.size = .live 1 (.ctor 3 [v,w]) :=
    getCell_allocFresh_self h (.ctor 3 [v,w])
  rw [pair_transfer (slot := 3) (b := b) live (by decide) (by decide) (by rfl) 4 d]
  rfl

private theorem released_owned {p q : PureVal} {v w : RcVal}
    (b : Balanced h (refs [v,w] + 0) 0) (rel : ValRelList h [v,w] [p,q]) (t : UInt16 := 3) :
    Balanced (released h v w t) (refs [v,w] + 0) 0 ∧ ValRelList (released h v w t) [v,w] [p,q] := by
  obtain ⟨bg,cell,rg,_⟩ := snapshot_owned b rel t
  obtain ⟨bj,rj,_⟩ := transfer bg cell rg
  exact ⟨bj,rj⟩

private theorem keep_first {p q : PureVal} {v w : RcVal}
    (b : Balanced h (refs [v,w] + 0) 0) (rel : ValRelList h [v,w] [p,q]) (t : UInt16) :
    ∃ g, Eventually (fun n => (released h v w t).dropVal n w = .ok g) ∧
      Balanced g (ref v) 0 ∧ ValRel g v p := by
  obtain ⟨bg,rg⟩ := released_owned b rel t
  have roots : refs [v,w] + 0 = ref w + ref v := by
    funext i
    change valPtrRefs i v + (valPtrRefs i w + 0) + 0 = valPtrRefs i w + valPtrRefs i v
    omega
  rw [roots] at bg
  cases rg with
  | cons hv rest =>
    cases rest with
    | cons hw _ =>
      obtain ⟨g,⟨n,drop⟩,done,frame⟩ := dropSound q bg hw
      exact ⟨g,⟨n,drop⟩,done,frame _ _ hv (pinRef _)⟩

/-- The projection caller keeps the first field and recursively releases
the second. Both may be arbitrary constructor, array or closure trees. -/
theorem project_owned (p q : PureVal) :
    evalPureModule 8 source [p,q] = some p ∧ evalPureModule 8 split [p,q] = some p ∧
    ∃ v g, Owned (perceusCompileModule split) [p,q] p v g := by
  refine ⟨rfl,by witness_refl,?_⟩
  obtain ⟨v,w,h,enc,rel,b⟩ := encode_pair p q
  obtain ⟨g,⟨n,drop⟩,done,hv⟩ := keep_first b rel 3
  refine ⟨v,g,Owned.of_run (k := n+6) ?_ hv done.exact⟩
  rw [project_run enc n,drop (n+2) (by omega)]
  rfl

/-- The public adapter instead returns both fields inside one fresh
    constructor. The transfer itself requires no allocator event. -/
theorem adapter_owned (p q : PureVal) :
    evalPureModule 8 {source with entryFunc := 0} [p,q] = some (.ctor 3 [p,q]) ∧
    evalPureModule 8 adapter [p,q] = some (.ctor 3 [p,q]) ∧
    ∃ v w h, encodeArgs {} [p,q] = ([v,w],h) ∧
      ∃ r g, Owned (perceusCompileModule adapter) [p,q] (.ctor 3 [p,q]) r g ∧
        g.getCell h.cells.size = .free ∧ g.freshAllocs = h.freshAllocs+1 := by
  refine ⟨rfl,by witness_refl,?_⟩
  obtain ⟨v,w,h,enc,rel,b⟩ := encode_pair p q
  obtain ⟨bg,rg⟩ := released_owned b rel
  let g := released h v w
  obtain ⟨done,keep⟩ := allocate (pl := .ctor 3 [v,w]) (R := 0) bg
  have len : g.cells.size = h.cells.size + 1 := by simp [g,released,setCell_size,snapshot]
  let out := (g.allocFresh (.ctor 3 [v,w])).2
  have result : Balanced out (ref (.ptr g.cells.size)) 0 := by
    have zero : ref (.ptr g.cells.size) + 0 = ref (.ptr g.cells.size) := by
      funext i; exact Nat.add_zero _
    rw [← zero]
    exact done
  refine ⟨v,w,h,enc,.ptr g.cells.size,out,Owned.of_run (adapter_run enc)
    (.ctor (by decide) (getCell_allocFresh_self _ _) (rg.map_rel fun hv => keep _ _ hv))
    result.exact,?_,?_⟩
  · unfold out
    rw [getCell_allocFresh_ne g _ (q := h.cells.size) (by rw [len]; exact Nat.ne_of_lt (Nat.lt_succ_self _))]
    exact getCell_setCell_self (snapshot h 3 [v,w]) (a := h.cells.size) (by simp [snapshot]) .free
  · simp [out,g,released,snapshot,RcHeap.allocFresh,RcHeap.setCell]

/-- Distribute a pair over the success and exception arms. The caller
    projects the sum and discards the returned state. -/
def distributed (tag : UInt16) : Option AnfModule :=
  let arm : ResultArm := ⟨0,[.scannedPtr 0,.scannedPtr 0]⟩
  let shape : ResultShape := ⟨[arm,{arm with tag := 1}],true,2,none⟩
  let worker : AnfFunDecl := {
    name := "result", params := [(0,.owned),(1,.owned)], nextFreshId := 3,
    signature := {returns := some shape,result := shape.primary}
    body := .letVal 2 (.returnFields tag [.var 0,.var 1]) (.ret (.var 2)) .tagged63 }
  let caller : AnfFunDecl := {
    name := "decode",params := [(0,.owned),(1,.owned)],nextFreshId := 4
    body := .letVal 2 (.directCall 0 [.var 0,.var 1])
      (.letVal 3 (.projField 2 0) (.ret (.var 3))) }
  let decode : CprUnbox.Decoder := ⟨⟨[arm],false,1,none⟩,true,[]⟩
  (CprUnbox.lowerWith? ⟨[worker,caller],1⟩ #[some decode,none]).map freshenModule

private def decoder (tag : UInt16) := (distributed tag).getD ⟨[],0⟩

private def dispatchArm (tag : UInt16) (dst : Nat) :=
  AnfAlt.mk tag true []
    (.drop 6 (.drop 10 (.letVal dst (.ctorBox tag [.var 8])
      (.letVal (dst+2) (.atom (.var dst)) (.ret (.var (dst+2)))))))

private def dispatch := AnfExp.cases 6 [dispatchArm 0 12,dispatchArm 1 16] none

private def readSum := AnfExp.letVal 8 (.readResult 4 (some 0) false)
    (.letVal 10 (.readResult 4 (some 1) false) dispatch)

private theorem decoder_run {p q : PureVal} {v w : RcVal} (which : tag = 0 ∨ tag = 1)
    (enc : encodeArgs {} [p,q] = ([v,w],h)) (n : Nat) :
    evalRcModule (n+10) (perceusCompileModule (decoder tag)) [p,q] =
      (do let g ← (released h v w tag).dropVal (n+3) w
          return (.ptr g.cells.size,(g.allocFresh (.ctor tag [v])).2)) := by
  let g := snapshot h tag [v,w]
  let d := (perceusCompileModule (decoder tag)).funcs
  let start : RcEnv := {owned := [(4,.ptr h.cells.size)]}
  let taggedEnv := start.bindOwned 6 (.scalar tag.toUInt64)
  have live : g.getCell h.cells.size = .live 1 (.ctor tag [v,w]) :=
    getCell_allocFresh_self h (.ctor tag [v,w])
  have tagRead := (read_tag (e := start) (x := 4) (ps := [p,q])
    (pe := [(4,.ctor tag [p,q])]) rfl rfl live (n+7) d).2
  have seq : Reads 4 0 [.scannedPtr 0,.scannedPtr 0] readSum [8,10] dispatch :=
    .step _ _ (by decide) (.step _ _ (by decide) (.done _ rfl))
  unfold evalRcModule
  rw [enc]
  refine Eq.trans (b := evalRcExp (n+9) d g start []
    (.letVal 6 (.readResult 4 none false) readSum .tagged63))
    (by rcases which with rfl|rfl <;> witness_refl) ?_
  rw [evalRcExp,tagRead]
  · refine Eq.trans (b := evalRcExp (n+8) d g taggedEnv [] readSum) rfl ?_
    refine Eq.trans (seq.rc (e := taggedEnv) rfl live rfl (n+5) d []) ?_
    rcases which with rfl|rfl <;> rfl
  all_goals simp

/-- Both decoder branches are valid producers and consumers. The logical
    result retains the action payload and releases the state, regardless
    of the depth of either value. -/
theorem distributed_owned (which : tag = 0 ∨ tag = 1) (p q : PureVal) :
    ∃ m, distributed tag = some m ∧ PureScope m ∧ ResultSources m ∧
      evalPureModule 12 m [p,q] = some (.ctor tag [p]) ∧
      ∃ r g, Owned (perceusCompileModule m) [p,q] (.ctor tag [p]) r g := by
  refine ⟨decoder tag,?_,?_,?_,?_,?_⟩
  · rcases which with rfl|rfl <;> witness_refl
  · have wf : (decoder tag).funcs.all (fun d => NoShadowDecl d &&
        Syntax.body (decoder tag) (d.params.map Prod.fst) [] d.body) = true := by
      rcases which with rfl|rfl <;> witness_refl
    refine ⟨?_,fun d hd => Bool.and_eq_true_iff.mp (List.all_eq_true.mp wf d hd)⟩
    have valid : decide ((decoder tag).entryFunc < (decoder tag).funcs.length) = true := by
      rcases which with rfl|rfl <;> witness_refl
    exact of_decide_eq_true valid
  · apply List.all_eq_true.mp
    rcases which with rfl|rfl <;> witness_refl
  · rcases which with rfl|rfl <;> witness_refl
  obtain ⟨v,w,h,enc,rel,b⟩ := encode_pair p q
  obtain ⟨g,⟨n,drop⟩,done,hv⟩ := keep_first b rel tag
  have roots : refs [v] + 0 = ref v := by
    funext i
    change valPtrRefs i v + 0 + 0 = valPtrRefs i v
    omega
  rw [← roots] at done
  obtain ⟨out,keep⟩ := allocate (pl := .ctor tag [v]) (R := 0) done
  have zero : ref (.ptr g.cells.size) + 0 = ref (.ptr g.cells.size) := by
    funext i; exact Nat.add_zero _
  change Balanced (g.allocFresh (.ctor tag [v])).2 (ref (.ptr g.cells.size) + 0) 0 at out
  rw [zero] at out
  refine ⟨_,_,Owned.of_run (k := n+10) ?_ (.ctor (by decide)
    (getCell_allocFresh_self _ _) (.cons (keep _ _ hv) .nil)) out.exact⟩
  rw [decoder_run which enc n,drop (n+3) (by omega)]
  rfl

/-- A pair whose two lanes point to the same value. Reading lane zero
twice gives the same pure result as reading both distinct lanes. -/
def aliasPair (last : Nat) : AnfModule :=
  let shape : ResultShape := ⟨[⟨3,[.scannedPtr 0,.scannedPtr 0]⟩],false,1,none⟩
  ⟨[{name := "dup",params := [(0,.owned)],signature := {returns := some shape},
     body := .letVal 1 (.returnFields 3 [.var 0,.var 0]) (.ret (.var 1))},
    {name := "pack",params := [(0,.owned)],
     body := .letVal 2 (.directCall 0 [.var 0])
       (.letVal 4 (.readResult 2 (some 0) false)
       (.letVal 5 (.readResult 2 (some last) false)
       (.letVal 6 (.ctorBox 3 [.var 4,.var 5]) (.ret (.var 6)))))}],1⟩

private theorem alias_run {p : PureVal} {v : RcVal} {g : RcHeap}
    (enc : encodeArgs {} [p] = ([v],h)) (dup : h.dupVal v = .ok g) :
    let j := released g v v
    evalRcModule 8 (perceusCompileModule (aliasPair 1)) [p] =
      .ok (.ptr j.cells.size,(j.allocFresh (.ctor 3 [v,v])).2) := by
  intro j
  let ds := (perceusCompileModule (aliasPair 1)).funcs
  let b := AnfExp.letVal 6 (.ctorBox 3 [.var 4,.var 5]) (.ret (.var 6))
  unfold evalRcModule
  rw [enc]
  let produce := AnfExp.letVal 1 (.returnFields 3 [.var 0,.var 0]) (.ret (.var 1))
  refine Eq.trans (b := (do
      let (r,k,z) ← (do
        let (r,k) ← evalRcExp 6 ds h {owned := [(0,v)]} [] (.dup 0 produce)
        .ok (r,k,({} : RcEnv)))
      evalRcExp 7 ds k (z.bindOwned 2 r) [] (pairReads 2 b))) (by witness_refl) ?_
  have step : evalRcExp 6 ds h {owned := [(0,v)]} [] (.dup 0 produce) =
      .ok (.ptr g.cells.size,snapshot g 3 [v,v]) := by
    rw [evalRcExp]
    simp only [RcEnv.peekVar?,List.find?,beq_self_eq_true,↓reduceIte,dup]
    rfl
  rw [step]
  have live : (snapshot g 3 [v,v]).getCell g.cells.size = .live 1 (.ctor 3 [v,v]) :=
    getCell_allocFresh_self g (.ctor 3 [v,v])
  exact pair_transfer (slot := 2) (b := b) live (by decide) (by decide) rfl 4 ds

theorem alias_owned (p : PureVal) :
    ResultSources (aliasPair 1) ∧ evalPureModule 8 (aliasPair 1) [p] = some (.ctor 3 [p,p]) ∧
    ∃ r g, Owned (perceusCompileModule (aliasPair 1)) [p] (.ctor 3 [p,p]) r g := by
  refine ⟨?_,rfl,?_⟩
  · apply List.all_eq_true.mp; witness_refl
  have ok := encodeVal_sound p balancedNil
  unfold Encoded at ok
  cases enc : encodeVal {} p with
  | mk v h =>
    rw [enc] at ok
    obtain ⟨rel,b,_⟩ := ok
    obtain ⟨g,dup,bg,keep⟩ := duplicate b rel
    have hv := keep _ _ rel
    have roots : ref v + (ref v + 0) = refs [v,v] + 0 := by
      funext i
      change valPtrRefs i v + (valPtrRefs i v + 0) = valPtrRefs i v + (valPtrRefs i v + 0) + 0
      omega
    rw [roots] at bg
    obtain ⟨bj,hj⟩ := released_owned bg (.cons hv (.cons hv .nil))
    obtain ⟨out,kj⟩ := allocate (pl := .ctor 3 [v,v]) (R := 0) bj
    have encoded : encodeArgs {} [p] = ([v],h) := by simp only [encodeArgs,enc]
    let j := released g v v
    have zero : ref (.ptr j.cells.size) + 0 = ref (.ptr j.cells.size) := by
      funext i; exact Nat.add_zero _
    change Balanced (j.allocFresh (.ctor 3 [v,v])).2 (ref (.ptr j.cells.size) + 0) 0 at out
    rw [zero] at out
    exact ⟨_,_,Owned.of_run (alias_run encoded dup)
      (.ctor (by decide) (getCell_allocFresh_self _ _) (hj.map_rel fun hv => kj _ _ hv)) out.exact⟩

/-- Replaying lane zero leaves both the snapshot and its two edges
    behind. This is undetectable by observing the returned fields alone. -/
theorem tooth_duplicate_lane :
    let m := aliasPair 0
    let p := PureVal.ctor 9 []
    PureScope m ∧
    (∀ d ∈ m.funcs, Syntax.results false (fun i => m.funcs[i]?.any fun w =>
      w.signature.returns.isSome) [] d.body = true) ∧
    ¬ ResultSources m ∧ evalPureModule 8 m [p] = some (.ctor 3 [p,p]) ∧
    (∀ r g, ¬ Owned (perceusCompileModule m) [p] (.ctor 3 [p,p]) r g) ∧
    ∃ r g, Owned (perceusCompileModule (aliasPair 1)) [p] (.ctor 3 [p,p]) r g := by
  intro m p
  have wf : m.funcs.all (fun d => NoShadowDecl d &&
      Syntax.body m (d.params.map Prod.fst) [] d.body) = true := by witness_refl
  refine ⟨⟨by change 1 < 2; decide,fun _ hd => Bool.and_eq_true_iff.mp (List.all_eq_true.mp wf _ hd)⟩,
    ?_,?_,rfl,?_,(alias_owned p).2.2⟩
  · apply List.all_eq_true.mp
    witness_refl
  · intro accepted
    have bad := (Bool.and_eq_true_iff.mp (accepted _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2
    have rejected : WorkerResults.check m m.funcs[1]! = false := by witness_refl
    exact Bool.noConfusion (rejected.symm.trans bad)
  · intro r g own
    have run : evalRcModule 16 (perceusCompileModule m) [p] =
        .ok (.ptr 2,{cells := #[.live 2 (.ctor 9 []),.live 1 (.ctor 3 [.ptr 0,.ptr 0]),
          .live 1 (.ctor 3 [.ptr 0,.ptr 0])],freshAllocs := 2}) := by witness_refl
    obtain ⟨rfl,rfl⟩ := OwnershipBoundary.unique own run
    have leaked : (1 : Nat) = 0 := own.exactCounts.counts 1
    contradiction

end Sinter.Assurance.OwnershipWorkers
