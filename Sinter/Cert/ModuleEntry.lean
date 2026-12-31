/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.NativeIsaSim

/-! Public native calls. The scalar certificates use their own fixed, small
    entry states. A module call additionally needs a selected procedure, the
    caller's stack arguments and the actual arena array. -/
set_option autoImplicit false

namespace Sinter.Cert
open Sinter.Ir Sinter.Backend ZellicX86

namespace CallImage

def pages (bytes : Nat) := (bytes + 4095) / 4096

/-- Page aligned, beyond both incoming stack pages and the complete text. -/
def table (code : ByteArray) : Nat := 0x21000 + 4096 * pages code.size

def base (ar : Array ArenaView) : BitVec 64 :=
  (ar[0]?.map (·.basePtr.toBitVec)).getD 0

def byte (x : UInt64) (i : Nat) : BitVec 8 := x.toBitVec.extractLsb' (8 * (i % 8)) 8

def stackByte (args : List UInt64) (i : Nat) :=
  byte (args[i / 8]?.getD 0) i

/-- The native header has a zero padding word at +24. -/
def descriptor (ar : Array ArenaView) (i : Nat) : BitVec 8 :=
  match ar[i / 32]? with
  | none => 0
  | some v =>
    byte (match i % 32 / 8 with
      | 0 => v.basePtr
      | 1 => v.maskPow2Minus1
      | 2 => v.byteLen
      | _ => 0) i

def payload (addr : Nat) : List ArenaView → BitVec 8
  | [] => 0
  | v :: vs =>
    if v.basePtr.toNat ≤ addr && addr < v.basePtr.toNat + v.bytes.size then
      (v.bytes.data[addr - v.basePtr.toNat]?.getD 0).toBitVec
    else payload addr vs

def arenaByte (code : ByteArray) (ar : Array ArenaView) (addr : Nat) :=
  let t := table code
  if t ≤ addr && addr < t + 32 * ar.size then descriptor ar (addr - t)
  else payload addr ar.toList

/-- Physical placement is an extra condition on host-provided pointers.
    ArenaView.wf alone does not preclude aliases. Reserve the executable
    pages, both argument pages and the x86 return stack. Deeper ARM frames
    also require the usual frame separation condition. -/
def fits (code : ByteArray) (ar : Array ArenaView) : Bool :=
  table code + 32 * ar.size ≤ 2^47 &&
  ar.toList.all fun v =>
    let a := v.basePtr.toNat
    let b := a + v.bytes.size
    v.wf && b ≤ 2^47 && (b ≤ 0x11000 || 0x13000 ≤ a) &&
      (b ≤ 0x20000 || table code + 32 * ar.size ≤ a) &&
      (ar.toList.filter fun u =>
        a < u.basePtr.toNat + u.bytes.size && u.basePtr.toNat < b).length == 1

/-- Arity is a UInt8. Even a maximal call fits in one incoming page.
    k is the zero-based index after dropping the register arguments. -/
theorem stack_separation (code : ByteArray) (args : List UInt64) (arity : args.length ≤ 255)
    (k : Nat) (h : k < (args.drop 5).length) :
    0x11ff8 + 8 + 8*k + 8 ≤ 0x13000 ∧ 0x13000 ≤ table code ∧
    0x20000 + 8*k + 8 ≤ 0x21000 ∧ 0x21000 ≤ table code := by
  rw [List.length_drop] at h
  unfold table
  omega

theorem stackByte_at {args : List UInt64} {k j : Nat} (hk : k < args.length) (hj : j < 8) :
    stackByte args (8*k+j) = args[k].toBitVec.extractLsb' (8*j) 8 := by
  simp only [stackByte,byte,show (8*k+j)/8 = k by omega,show (8*k+j)%8 = j by omega,
    List.getElem?_eq_getElem hk,Option.getD_some]

end CallImage

open CallImage

/-- The AAPCS64 public entry takes the table in X0 and seven user words
    in X1..X7. BL leaves the return address in X30, so the eighth user
    word starts at the original SP. Arm.Exec has a separate program map
    based at zero. X16 is also initialized for direct heap accesses. -/
def armModuleCallEntry (m : SinterModule) (code : ByteArray) (wit : Arm64.Arm64ModWitness)
    (args : List UInt64) (ar : Array ArenaView) : ArmState :=
  let init := set_program ArmState.default (Scalar.armImage code)
  let regs := (args.take 7).zipIdx.foldl (init := init) fun s (v,i) =>
    write_gpr 64 (BitVec.ofNat 5 (i+1)) v.toBitVec s
  let s := write_pc (BitVec.ofNat 64 wit.funcs[m.entryFunc.toNat]!.entryOff) <|
    write_gpr 64 31 armStackTop <| write_gpr 64 30 0x100 <|
    write_gpr 64 0 (BitVec.ofNat 64 (table code)) <|
    write_gpr 64 16 (CallImage.base ar) regs
  { s with mem := fun a =>
      if armStackTop.toNat ≤ a.toNat && a.toNat < armStackTop.toNat + 4096 then
        stackByte (args.drop 7) (a.toNat - armStackTop.toNat)
      else arenaByte code ar a.toNat }

theorem armModuleCallEntry_registers (m : SinterModule) (code : ByteArray)
    (wit : Arm64.Arm64ModWitness) (args : List UInt64) (ar : Array ArenaView) :
    let s := armModuleCallEntry m code wit args ar
    read_pc s = BitVec.ofNat 64 wit.funcs[m.entryFunc.toNat]!.entryOff ∧
    read_gpr 64 0 s = BitVec.ofNat 64 (table code) ∧ read_gpr 64 16 s = CallImage.base ar ∧
    read_gpr 64 31 s = armStackTop ∧ read_gpr 64 30 s = 0x100 := by
  dsimp only [armModuleCallEntry]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> with_unfolding_all rfl

namespace Compositional

/-- SysV entry. RDI carries the table, followed by RSI, RDX, RCX, R8,
    R9. The caller's return word ends at 0x12000, the start of the
    incoming argument page. The table is also available in R15 and the
    initial arena-zero pointer in R11. Ordinary allocation can reuse R11. -/
def x64ModuleCallEntry (m : SinterModule) (code : ByteArray) (wit : X64.X64ModWitness)
    (args : List UInt64) (ar : Array ArenaView) : State :=
  let s := x64CallEntry code args
  let t := table code
  let regions := ar.toList.map fun v =>
    (v.basePtr.toNat / 4096, pages (v.basePtr.toNat % 4096 + v.bytes.size))
  let runs := [(17,2), (32,pages code.size), (t / 4096,pages (32 * ar.size))] ++ regions
  let text := fun p => 32 ≤ p && p < 32 + pages code.size
  let map := mapOn runs fun p =>
    let rights : Prot := if text p.toNat then ⟨true,false,true⟩ else ⟨true,true,false⟩
    some { prot := rights, backing := p.toNat, pkey := 0, special := false,
           origin := none, area := p.toNat, maxProt := rights, growsDown := false }
  let mem : ZellicX86.Memory := {
    map, cover := runs, covers := mapOn_covers, fresh := 2^52, growsDown := []
    files := s.proc.mm.mem.files
    backings := fun page => .priv fun off =>
      if page == 17 then (if off == 0xff9 then 1 else 0)
      else if page == 18 then stackByte (args.drop 5) off.toNat
      else if text page then (code.data[4096 * (page - 32) + off.toNat]?.getD 0).toBitVec
      else arenaByte code ar (4096 * page + off.toNat) }
  let ptr := BitVec.ofNat 64 t
  let cpu := { s.cpu with
    rip := BitVec.ofNat 64 (0x20000 + wit.funcs[m.entryFunc.toNat]!.entryOff)
    gpr := { s.cpu.gpr with rdi := ptr, r15 := ptr, r11 := CallImage.base ar } }
  { s with cpu, proc := { s.proc with mm := { s.proc.mm with mem } } }

theorem x64ModuleCallEntry_registers (m : SinterModule) (code : ByteArray)
    (wit : X64.X64ModWitness) (args : List UInt64) (ar : Array ArenaView) :
    let s := x64ModuleCallEntry m code wit args ar
    s.cpu.rip = BitVec.ofNat 64 (0x20000 + wit.funcs[m.entryFunc.toNat]!.entryOff) ∧
    s.cpu.gpr.rdi = BitVec.ofNat 64 (table code) ∧ s.cpu.gpr.r15 = s.cpu.gpr.rdi ∧
    s.cpu.gpr.r11 = CallImage.base ar ∧ s.cpu.gpr.rsp = 0x11ff8 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Every byte of every incoming SysV stack word, independently of
    the loaded text, procedure index and arena table contents. -/
theorem x64ModuleCallEntry_stack (m : SinterModule) (code : ByteArray)
    (wit : X64.X64ModWitness) (args : List UInt64) (ar : Array ArenaView)
    (arity : args.length ≤ 255) {k j : Nat} (hk : k < (args.drop 5).length) (hj : j < 8) :
    let s := x64ModuleCallEntry m code wit args ar
    let a := Addr.add s.cpu.gpr.rsp (8 + 8*k + j)
    s.proc.mm.mem.check Scalar.baseProfile.feat s.cpu.pkru .read a = none ∧
    s.proc.mm.mem.readByte a = (args.drop 5)[k].toBitVec.extractLsb' (8*j) 8 := by
  let s := x64ModuleCallEntry m code wit args ar
  let a := Addr.add s.cpu.gpr.rsp (8 + 8*k + j)
  have small := (stack_separation code args arity k hk).1
  have ha : a.toNat = 0x12000 + 8*k+j := by
    change (Addr.add 0x11ff8 (8 + 8*k + j)).toNat = _
    rw [Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat]
    change (73720 + (8 + 8*k + j) % 2^64) % 2^64 = _
    omega
  have page : pageOf a = 18 := by
    apply BitVec.eq_of_toNat_eq
    change a.toNat >>> 12 % 2^52 = 18
    rw [Nat.shiftRight_eq_div_pow,ha]
    omega
  have off : (pageOffset a).toNat = 8*k+j := by
    change a.toNat % 4096 = _
    rw [ha]
    omega
  change s.proc.mm.mem.check _ _ .read a = none ∧ s.proc.mm.mem.readByte a = _
  unfold ZellicX86.Memory.check ZellicX86.Memory.readByte
  rw [page]
  refine ⟨rfl,?_⟩
  change stackByte (args.drop 5) (pageOffset a).toNat = _
  rw [off,stackByte_at hk hj]

end Compositional

/-- The ARM stack has no return-address word above SP. -/
theorem armModuleCallEntry_stack (m : SinterModule) (code : ByteArray)
    (wit : Arm64.Arm64ModWitness) (args : List UInt64) (ar : Array ArenaView)
    (arity : args.length ≤ 255) {k j : Nat} (hk : k < (args.drop 7).length) (hj : j < 8) :
    let s := armModuleCallEntry m code wit args ar
    read_mem (Addr.add (read_gpr 64 31 s) (8*k+j)) s =
      (args.drop 7)[k].toBitVec.extractLsb' (8*j) 8 := by
  dsimp only
  rw [(armModuleCallEntry_registers m code wit args ar).2.2.2.1]
  have bound : 8*k+j < 4096 := by rw [List.length_drop] at hk; omega
  have addr : (Addr.add armStackTop (8*k+j)).toNat = 0x20000 + (8*k+j) := by
    rw [Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat]
    change (131072 + (8*k+j) % 2^64) % 2^64 = _
    omega
  simp only [read_mem,read_store,armModuleCallEntry,addr,show armStackTop.toNat = 0x20000 from rfl,
    Nat.le_add_right,decide_true,Nat.add_lt_add_iff_left,bound,Bool.and_self,↓reduceIte,
    Nat.add_sub_cancel_left]
  exact stackByte_at hk hj

end Sinter.Cert
