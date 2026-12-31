/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendData
import Sinter.Assurance.AnfRules

/-! Connect the primitive rules of CicEval with the stage boundary.
The two source evaluators have different value types. A common
representation lets the same proof handle nested array payloads. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Erasure
open Frontend Perceus

mutual
inductive Payload : Value → BoundaryValue → Prop where
  | nat (n) : Payload (.nat n) (.nat n)
  | int (i) : Payload (.int i) (.int i)
  | chars (cs) : Payload (.chars cs) (.string (String.ofList cs))
  | word (w) : Payload (.word w) (.core (.scalar w))
  | byte (b : UInt8) : Payload (.bits 8 b.toBitVec) (.core (.scalar b.toUInt64))
  | array {xs ys} : Payloads xs ys → Payload (.array xs) (.array ys)
inductive Payloads : List Value → List BoundaryValue → Prop where
  | nil : Payloads [] []
  | cons {x y xs ys} : Payload x y → Payloads xs ys → Payloads (x::xs) (y::ys)
end

private theorem byte_encoded (c : Representation) (b : UInt8) :
    encode c (.bits 8 b.toBitVec) = .scalar b.toUInt64 := by
  rw [encode,ite_eq_left (by decide)]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [UInt8.toNat_toUInt64]
  change b.toNat % 2^64 = b.toNat
  exact Nat.mod_eq_of_lt (Nat.lt_trans (UInt8.toNat_lt b) (by decide))

mutual
theorem Payload.rep {v x} (h : Payload v x) (c : Representation) (ds : Table) :
    Represents ds x (encode c v) := by
  cases h with
  | nat n => rw [encode]; exact .nat n
  | int i => rw [encode]; exact .int i
  | chars cs => rw [encode]; exact .string _
  | word w => rw [encode]; exact .core (.scalar _)
  | byte b => rw [byte_encoded]; exact .core (.scalar _)
  | array h => rw [encode]; exact .array (Payloads.args h c ds)
theorem Payloads.args {vs xs} (h : Payloads vs xs) (c : Representation) (ds : Table) :
    Arguments ds xs (vs.map (encode c)) := by
  cases h with
  | nil => exact .nil
  | cons head tail => exact .cons (Payload.rep head c ds) (Payloads.args tail c ds)
end

variable {ds : Table} {xs : List BoundaryValue} {vs : List PureVal}
  {i : Nat} {x : BoundaryValue} {w : PureVal}

/-- Under an in-bounds index the fallback is unreachable. -/
theorem array_read {k r ρ a fallback} (arr : PureEnv.lookup? ρ r = some (.array vs))
    (idx : evalPureAtom ρ a = some (.scalar i.toUInt64))
    (args : Arguments ds xs vs) (get : xs[i]? = some x) (small : i < 2^62) :
    ∃ v, Represents ds x v ∧ evalPureRhs (k+1) ds ρ (.arrayGet r a fallback) = some v := by
  obtain ⟨v,eq,h⟩ := read_argument args get
  have wi : i.toUInt64.toNat = i := Nat.mod_eq_of_lt (by change i < 2^64; omega)
  exact ⟨v,h,by simp [evalPureRhs,arr,idx,wi,eq]⟩

theorem array_write {k r ρ a b} (arr : PureEnv.lookup? ρ r = some (.array vs))
    (idx : evalPureAtom ρ a = some (.scalar i.toUInt64))
    (val : evalPureAtom ρ b = some w) (args : Arguments ds xs vs) (rep : Represents ds x w)
    (lt : i < xs.length) (small : i < 2^62) :
    ∃ v, Represents ds (.array (xs.set i x)) v ∧
      evalPureRhs (k+1) ds ρ (.arraySetCow r a b) = some v := by
  have wi : i.toUInt64.toNat = i := Nat.mod_eq_of_lt (by change i < 2^64; omega)
  rw [argument_length args] at lt
  exact ⟨_,.array (replace_argument args rep i),by simp [evalPureRhs,arr,idx,val,wi,lt]⟩

namespace Production
open CicErasureSim.Examples

def bytesEnv : KEnv :=
  let str := constE (.mkSimple "String")
  {decls := [.defn root [] (piE str (constE (.mkSimple "ByteArray")))
    (lam str (call (.mkStr2 "String" "toUTF8") [] [.bvar 0])) none]}

private theorem bytes_payload (bs : List UInt8) :
    Payloads (bs.map fun b => .bits 8 b.toBitVec) (bs.map fun b => .core (.scalar b.toUInt64)) := by
  induction bs with
  | nil => exact .nil
  | cons b _ ih => exact .cons (.byte b) ih

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

theorem utf8 (cs : List Char) (c : Representation) :
    let s := String.ofList cs
    let bytes := s.toUTF8.data.toList
    let result := Value.array (bytes.map fun b => .bits 8 b.toBitVec)
    let m := output bytesEnv
    CicEval bytesEnv [.chars cs] (call (.mkStr2 "String" "toUTF8") [] [.bvar 0]) result ∧
    Arguments m.funcs [.string s] [encode c (.chars cs)] ∧
    Represents m.funcs (.array (bytes.map fun b => .core (.scalar b.toUInt64))) (encode c result) ∧
    evalPureModule 8 m [encode c (.chars cs)] = some (encode c result) := by
  refine ⟨.prim (.keep (.var rfl) .nil) (.utf8 cs),.cons ((Payload.chars cs).rep c _) .nil,
    (Payload.array (bytes_payload _)).rep c _,?_⟩
  have id (p : PureVal) : evalPureModule 8 (output bytesEnv) [p] = some p := by witness_refl
  rw [id]
  rw [encode,encode,List.map_map]
  simp only [Function.comp_def,byte_encoded]

theorem push {ys v} (vals : Payloads ys xs) (val : Payload v x) (c : Representation) :
    let m := output pushEnv
    let args := [encode c (.array ys),encode c v]
    let result := Value.array (ys ++ [v])
    CicEval pushEnv [v,.array ys] (call (.mkStr2 "Array" "push") [one] [nat,.bvar 1,.bvar 0]) result ∧
    Arguments m.funcs [.array xs,x] args ∧ Represents m.funcs (.array (xs ++ [x])) (encode c result) ∧
    evalPureModule 8 m args = some (encode c result) := by
  have tail := vals.args c (output pushEnv).funcs
  have last := val.rep c (output pushEnv).funcs
  refine ⟨.prim (.erase nat (.keep (.var rfl) (.keep (.var rfl) .nil))) (.push ys v),
    .cons ((Payload.array vals).rep c _) (.cons last .nil),?_,?_⟩
  · simp only [encode,List.map_append,List.map_nil,List.map_cons]
    exact .array (append_argument tail last)
  · simp only [encode,List.map_append,List.map_nil,List.map_cons]
    witness_refl

end Production
end Sinter.Assurance.Erasure
