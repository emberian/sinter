/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeEdges
import Sinter.Assurance.X64Examples
import Sinter.Ir.EvalFast

/-! A SysV leaf loaded at the raw executable base. There is no fixed oracle,
    argument, cursor or budget. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Sinter.Assurance.Native.Leaf
open Sinter.Ir Sinter.Cert Sinter.Backend Sinter.Cert.Cfg.X ZellicX86
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

def program : SinterModule :=
  { funcs := #[SinterFunc.ofSlots "identity" 1 .i64 #[.i64,.tok] #[⟨0,1,0,1,1⟩]
      #[.ret .i64 0 1] #[0]], entryFunc := 0 }

def text : ByteArray := ⟨#[0x48,0x89,0xf0,0xc3]⟩

/-- Reuse the scalar text backing at page 16, moving its mapping to the
    public base. Page 17 retains the caller's return address. -/
def start (x : UInt64) : State :=
  let s := Scalar.x64Entry text x 0
  let page := xBase / 4096
  let pages := [(17,2),(page,1)]
  let map := mapOn pages fun p =>
    let code := p.toNat == page
    let rights : Prot := if code then ⟨true,false,true⟩ else ⟨true,true,false⟩
    some {
      prot := rights, backing := if code then 16 else p.toNat, pkey := 0
      special := false, origin := none, area := p.toNat, maxProt := rights, growsDown := false }
  let mem : ZellicX86.Memory := { s.proc.mm.mem with map,cover := pages,covers := mapOn_covers }
  { s with
    cpu := {s.cpu with rip := BitVec.ofNat 64 xBase}
    proc := {s.proc with mm := {s.proc.mm with mem}} }

theorem entry (x : UInt64) : XEntry xBase text text 0 [x] #[] (start x) := by
  have image : ImageAt (XRead (start x)) xBase text := by
    intro i b h
    have all : ∀ i : Fin 4, text[i.val]? =
        some (UInt8.ofBitVec (XRead (start 0) (BitVec.ofNat 64 (xBase+i.val)))) := by decide +kernel
    have lt : i < 4 := (getElem?_eq_some_iff.mp h).1
    have eq := Option.some.inj (h.symm.trans (all ⟨i,lt⟩))
    subst b
    rfl
  refine ⟨image,image,rfl,?_,?_,by change (0x11ff8 : Addr).toNat % 16 = 8; decide,?_⟩
  · intro i v h; simp at h
  · intro i v h; simp at h
  · rintro (_|i) v h
    · cases h; rfl
    · simp at h

private theorem fetch {s : State} {pc : Addr} {bs : List Byte}
    (pos : s.cpu.rip = pc) (mem : s.proc.mm.mem = (start 0).proc.mm.mem) (pk : s.cpu.pkru = 0)
    (ok : (List.range bs.length).all (fun i =>
      (pc.add i).canonical profile.feat.la57 &&
      ((start 0).proc.mm.mem.check profile.feat 0 .fetch (pc.add i)).isNone &&
      decide (bs[i]? = some ((start 0).proc.mm.mem.readByte (pc.add i)))) = true) :
    BytesAt profile.feat s s.cpu.rip bs := by
  intro i hi
  have a := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.getElem?_eq_getElem hi,
    Option.some.injEq] at a
  rw [pos,mem,pk]
  exact ⟨a.1.1,a.1.2,a.2.symm⟩

theorem execution (x : UInt64) : XExecution xBase text text 0 [x] #[] (.returned x #[] []) := by
  apply XExecution.of_path (entry x)
  intro o quiet cursor
  let s := start x
  have first : BytesAt profile.feat s s.cpu.rip (mov64rr rax rsi) :=
    fetch (pc := 0x401000) rfl rfl rfl (by decide +kernel)
  obtain ⟨t,j,path,post⟩ := X.move (vs := #[]) (top := s.cpu.gpr.rsp) quiet cursor rax rsi rfl first
  have pc : t.cpu.rip = 0x401003 := post.rip_eq
  have sp : t.cpu.gpr.rsp = 0x11ff8 := by rw [post.gprs_eq]; rfl
  have mem : t.proc.mm.mem = (start 0).proc.mm.mem := by rw [post.proc_eq]; rfl
  have pk : t.cpu.pkru = 0 := post.pkru_eq
  have last : BytesAt profile.feat t t.cpu.rip Trjitt.Emit.X64Encoder.ret :=
    fetch pc mem pk (by decide +kernel)
  have perm : X.Accessible t t.cpu.gpr.rsp .read := by
    intro i hi
    rw [sp,mem,pk]
    have all : ∀ i : Fin 8,
        (Addr.add 0x11ff8 i.val).canonical profile.feat.la57 = true ∧
        (start 0).proc.mm.mem.check profile.feat 0 .read (Addr.add 0x11ff8 i.val) = none := by
      decide +kernel
    exact all ⟨i,hi⟩
  have can : Addr.canonical profile.feat.la57 (word t.proc.mm.mem t.cpu.gpr.rsp) = true := by
    rw [mem,sp]; decide +kernel
  obtain ⟨u,k,tail,out⟩ := X.ret (vs := #[]) (top := s.cpu.gpr.rsp) quiet j post.tf_false
    post.ac_eq (by rw [post.thread_eq]; rfl) perm can last
  refine ⟨(u,k),path.trans tail,?_⟩
  change XExit s u (.returned x #[] [])
  simp only [XExit,out.rip_eq,out.gprs_eq,post.proc_eq,post.gprs_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun i v h => by simp at h⟩

theorem identity_execution (x : UInt64) :
    checkModuleWf program = true ∧ evalModule 1 program [x] #[] = some (.returned x #[] []) ∧
    ∃ w, X64.emitModuleX64 program = some (text,w) ∧
      XExecution xBase text text w.funcs[program.entryFunc.toNat]!.entryOff
        [x] #[] (.returned x #[] []) := by
  obtain ⟨w,emit,zero⟩ := emittedAtZero program text (by decide +kernel)
  refine ⟨by decide +kernel,?_,w,emit,by rw [zero]; exact execution x⟩
  rw [evalModule_eq_indexed]
  rfl

end Sinter.Assurance.Native.Leaf
