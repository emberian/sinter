/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringWitness

/-! Counterexamples to signature-only lowering. All failures have a
representable, nonempty procedure table. None is a validator premise. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
namespace Sinter.Assurance.Lowering
open Ir Perceus Cert

def SignatureOnly (p : AnfModule) := PureScope p ∧ p.funcs.all scalarSignature = true

theorem signature_only {p : AnfModule} (wf : PureWf p) : SignatureOnly p :=
  ⟨wf.1,List.all_eq_true.mpr fun d hd => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp wf.2 d hd)).1⟩

namespace Domain

def Rejected (p : AnfModule) :=
  SignatureOnly p ∧ ¬ PureWf p ∧ TableFits (perceusCompileModule p) ∧
    checkModuleWf (image p) = false

private theorem reject {e : AnfExp} (scope : Syntax.body (single e) [] [] e = true)
    (clean : NoShadowExp {} e = true) (sig : (single e).funcs.all scalarSignature = true)
    (bad : (single e).funcs.all scalarDecl = false)
    (fit : TableFits (perceusCompileModule (single e)))
    (invalid : checkModuleWf (image (single e)) = false) : Rejected (single e) := by
  refine ⟨⟨⟨Nat.zero_lt_succ _,?_⟩,sig⟩,fun wf => Bool.noConfusion (wf.2.symm.trans bad),fit,invalid⟩
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  exact ⟨clean,scope⟩

def bind (rhs : AnfRhs) := AnfExp.letVal 0 rhs (.ret (.var 0))
def read := AnfExp.letVal 0 (.ctorBox 2 [.scalar 7])
  (.letVal 1 (.readResult 0 (some 0) false) (.ret (.var 1)))
def packet := bind (.papData 0 [(0,0)] 0 [])
def dispatch := bind (.dispatch [(0,0)] (.scalar 0) [])
def missing := bind (.runtimeCall (.numeric .add) [.scalar 1])
def badField := bind (.runtimeCall (.flat 1 (.read 1 none)) [.scalar 0,.scalar 0])

private theorem clean (rhs : AnfRhs) : NoShadowExp {} (bind rhs) = true := by
  simp [bind,NoShadowExp,AlphaHygiene.scan,AlphaHygiene.mark,BitSet.contains_empty]

local macro "#tooth " id:ident " : " t:term " := " prf:term : command =>
  `(theorem $id : $t := $prf)

#tooth tooth_read : Rejected (single read) := by
  refine reject rfl ?_ rfl rfl (by unfold TableFits; decide +kernel) ?_
  · simp [read,NoShadowExp,AlphaHygiene.scan,AlphaHygiene.mark,BitSet.contains_empty,
      BitSet.contains_insert]
  · rw [image,linked_wf_suffix]; witness_refl

#tooth tooth_packet : Rejected (single packet) := by
  refine reject rfl (clean _) rfl rfl (by unfold TableFits; decide +kernel) ?_
  rw [image,linked_wf_suffix]; witness_refl

#tooth tooth_dispatch : Rejected (single dispatch) := by
  refine reject rfl (clean _) rfl rfl (by unfold TableFits; decide +kernel) ?_
  rw [image,linked_wf_suffix]; witness_refl

#tooth tooth_runtime_arity : Rejected (single missing) := by
  refine reject rfl (clean _) rfl rfl (by unfold TableFits; decide +kernel) ?_
  rw [image,linked_wf_suffix]; witness_refl

#tooth tooth_flat_field : Rejected (single badField) := by
  refine reject rfl (clean _) rfl rfl (by unfold TableFits; decide +kernel) ?_
  rw [image,linked_wf_suffix]; witness_refl

/-- A path to a subexpression of a pure declaration. The cases rule can
select any arm and the join rule includes the recursive step. -/
inductive Within (e : AnfExp) : AnfExp → Prop where
  | here : Within e e
  | bind {x r b rep} : Within e b → Within e (.letVal x r b rep)
  | thenArm {c a b} : Within e a → Within e (.ifScalar c a b)
  | elseArm {c a b} : Within e b → Within e (.ifScalar c a b)
  | step {j ps a b} : Within e a → Within e (.jp j ps a b)
  | cont {j ps a b} : Within e b → Within e (.jp j ps a b)
  | arm {x tag sc ps b bs d} : AnfAlt.mk tag sc ps b ∈ bs → Within e b → Within e (.cases x bs d)
  | fallback {x bs b} : Within e b → Within e (.cases x bs (some b))

private abbrev scalarBody := Syntax.results true (fun _ => false) []

private theorem arm_body {bs : List AnfAlt} {tag sc ps b}
    (ok : Syntax.resultArms true (fun _ => false) [] bs = true)
    (mem : AnfAlt.mk tag sc ps b ∈ bs) : scalarBody b = true := by
  induction bs with
  | nil => contradiction
  | cons arm bs ih =>
    cases arm
    rw [Syntax.resultArms,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with h | h
    · cases h
      exact ok.1
    exact ih ok.2 h

private theorem within_body {e b : AnfExp} (path : Within e b)
    (ok : scalarBody b = true) : scalarBody e = true := by
  induction path with
  | here => exact ok
  | @bind x r b rep _ ih =>
    have nil : Syntax.resultBinder (fun _ => false) [] x r = [] := by cases r <;> rfl
    rw [scalarBody,Syntax.results,nil,Bool.and_eq_true] at ok
    exact ih ok.2
  | thenArm _ ih =>
    rw [scalarBody,Syntax.results,Bool.and_eq_true] at ok
    exact ih ok.1
  | step _ ih =>
    simp only [scalarBody,Syntax.results,Bool.and_eq_true] at ok
    exact ih ok.1.2
  | elseArm _ ih | cont _ ih =>
    rw [scalarBody,Syntax.results,Bool.and_eq_true] at ok
    exact ih ok.2
  | @arm _ _ _ _ _ _ d mem _ ih =>
    cases d <;> rw [scalarBody,Syntax.results,Bool.and_eq_true] at ok <;>
      exact ih (arm_body ok.1 mem)
  | fallback _ ih =>
    rw [scalarBody,Syntax.results,Bool.and_eq_true] at ok
    exact ih ok.2

theorem no_return_fields {p : AnfModule} (wf : PureWf p) {d : AnfFunDecl} (hd : d ∈ p.funcs)
    {x t xs b rep} : ¬ Within (.letVal x (.returnFields t xs) b rep) d.body := by
  intro path
  have bad := within_body path (Bool.and_eq_true_iff.mp (List.all_eq_true.mp wf.2 d hd)).2
  exact Bool.noConfusion (show false = true from bad)

/-- The pure prefix has no process port. This holds even for a call in
an unreachable case arm, join body or branch. -/
theorem no_process {p : AnfModule} (wf : PureWf p) {d : AnfFunDecl} (hd : d ∈ p.funcs)
    {x op xs b rep} : ¬ Within (.letVal x (.runtimeCall (.process op) xs) b rep) d.body := by
  intro path
  have bad := within_body path (Bool.and_eq_true_iff.mp (List.all_eq_true.mp wf.2 d hd)).2
  exact Bool.noConfusion (show false = true from bad)

def processCall (op : ProcessOp) (xs : List UInt64) :=
  single (bind (.runtimeCall (.process op) (xs.map AnfAtom.scalar)))

/-- An arity check alone accepted these programs. Every process selector
and every list of up to two literal arguments produces a bad pure image,
even with a nonempty table and enough room for all its procedures. -/
theorem process_rejected (op : ProcessOp) (xs : List UInt64) (ok : xs.length ≤ 2) :
    Syntax.runtimeShape xs.length (.process op) true = true ∧ Rejected (processCall op xs) := by
  refine ⟨decide_eq_true ok,?_⟩
  unfold processCall
  match xs with
  | [] | [_] | [_,_] =>
    refine reject rfl (clean _) rfl rfl (by unfold TableFits; exact of_decide_eq_true (by witness_refl)) ?_
    rw [image,linked_wf_suffix]
    as_aux_lemma => witness_refl
  | _::_::_::_ => simp at ok

open Sinter.Runtime in
/- Re-link the same source with the process prefix. Check the actual
port and the whole generated suffix against its complete call table.
The port itself is a trap stub until the Linux launcher supplies it. -/
#tooth tooth_process :
    Rejected (processCall .getpid []) ∧
    let m := Tmc.lower (perceusCompileModule (processCall .getpid [])) processRuntime
    m.funcs[runtimeProcessIdx.toNat]!.name = "mach_process" ∧
    WfFast.check m.funcs.toList m.funcs[runtimeProcessIdx.toNat]! = true ∧
    checkSuffix processRuntime.size m = true := by
  refine ⟨(process_rejected .getpid [] (by decide)).2,?_⟩
  dsimp only
  exact ⟨by witness_refl,by witness_refl,by witness_refl⟩

/-- Scan both branches, the join step and continuation, the first and
later arms, and the default even when the offending site is unreachable. -/
theorem nested (r : AnfRhs) (bad : Syntax.resultOp true [] r = false) :
    let ok := AnfExp.ret (.scalar 0)
    let e := bind r
    let rejected := fun b => Syntax.results true (fun _ => false) [] b = false
    rejected (.ifScalar (.scalar 0) e ok) ∧ rejected (.ifScalar (.scalar 1) ok e) ∧
    rejected (.jp 0 [] e ok) ∧ rejected (.jp 0 [] ok e) ∧
    rejected (.cases 0 [.mk 1 false [] ok,.mk 2 false [] e] none) ∧
    rejected (.cases 0 [] (some e)) := by
  simp [bind,Syntax.results,Syntax.resultArms,bad]

/-- Both block headers and jump edges use this encoder. Its round trip
is exact precisely on the same byte bound as procedure parameters. -/
theorem join_count (rs : List VReg) (s : LowerSt) :
    ((LowerM.pushArgRegs rs).run s).1.2.toNat = rs.length ↔ rs.length ≤ 255 := by
  change rs.length.toUInt8.toNat = rs.length ↔ _
  constructor
  · intro exactCount
    have bound := rs.length.toUInt8.toNat_lt
    omega
  · intro small
    rw [Nat.toUInt8,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]

private theorem run_bind {α β : Type} (m : LowerM α) (f : α → LowerM β) (s : LowerSt) :
    ((m >>= f).run s) = (f (m.run s).1).run (m.run s).2 := by
  simp only [Bind.bind]

private theorem register_count (f : Nat → LowerM VReg) (xs : List Nat)
    (acc : List VReg) (s : LowerSt) :
    ((List.mapM.loop f xs acc).run s).1.length = xs.length + acc.length := by
  induction xs generalizing acc s with
  | nil =>
    change acc.reverse.length = _
    simp
  | cons x xs ih =>
    rw [List.mapM.loop,run_bind,ih]
    simp [Nat.add_comm,Nat.add_left_comm]

/-- The join header allocates one register per source parameter
regardless of register class, then stores the count in a byte. -/
theorem header_count (xs floats : List AnfVar) (s : LowerSt) :
    ((LowerM.allocBlockHeader xs floats).run s).1.2.2.2.2 = xs.length.toUInt8 := by
  rw [LowerM.allocBlockHeader,run_bind]
  change ((xs.mapM (fun v => LowerM.freshVReg (if floats.contains v then .f64 else .i64))).run s).1.length.toUInt8 = _
  rw [List.mapM,register_count]
  rfl

#tooth tooth_header : ∀ (floats : List AnfVar) (s : LowerSt),
    ((LowerM.allocBlockHeader (List.range 255) floats).run s).1.2.2.2.2 = 255 ∧
    ((LowerM.allocBlockHeader (List.range 256) floats).run s).1.2.2.2.2 = 0 := by
  intro floats s
  rw [header_count,header_count,List.length_range,List.length_range]
  exact ⟨rfl,rfl⟩

def wideJoin (n : Nat) := single (.jp 0 (List.range n)
  (.ret (.var 0)) (.jmp 0 (List.replicate n (.scalar 2))))

private theorem mark_success (xs : List Nat) (nd : xs.Nodup) (seen : BitSet)
    (free : ∀ x ∈ xs, seen.contains x = false) :
    ∃ out, AlphaHygiene.markAll xs seen = some out := by
  induction xs generalizing seen with
  | nil => exact ⟨_,rfl⟩
  | cons v vs ih =>
    rw [List.nodup_cons] at nd
    rw [AlphaHygiene.markAll,AlphaHygiene.mark,free v (List.mem_cons_self ..)]
    apply ih nd.2
    intro w hw
    have ne : v ≠ w := by rintro rfl; exact nd.1 hw
    simp [BitSet.contains_insert,ne,free w (List.mem_cons_of_mem _ hw)]

theorem join_signature (n : Nat) : SignatureOnly (wideJoin (n+1)) := by
  refine ⟨⟨Nat.zero_lt_succ _,?_⟩,rfl⟩
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  obtain ⟨out,eq⟩ := mark_success (List.range (n+1)) List.nodup_range {} (fun _ _ => BitSet.contains_empty _)
  constructor
  · simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,eq]
  · simp [Syntax.body,Syntax.atom,List.lookup,List.nodup_range]

/- The old source check accepts the first unrepresentable transfer.
Both lists have the declared length. Encoding 256 writes zero. -/
#tooth tooth_join :
    PureWf (wideJoin 255) ∧ SignatureOnly (wideJoin 256) ∧ ¬ PureWf (wideJoin 256) ∧
    ∀ s, ((LowerM.pushArgRegs (List.replicate 255 0)).run s).1.2 = 255 ∧
         ((LowerM.pushArgRegs (List.replicate 256 0)).run s).1.2 = 0 :=
  ⟨⟨(join_signature 254).1,rfl⟩,join_signature 255,
    fun wf => Bool.noConfusion (show false = true from wf.2),fun _ => ⟨rfl,rfl⟩⟩

end Domain
end Sinter.Assurance.Lowering
