-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Splice.EulerNative
import ZellicX86.Spec.MemoryEval

/-! Loaded examples. Entry holds M(z^127), and the symbol is z. The
result's top left entry must include reduction across the limb boundary. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option maxHeartbeats 2000000
namespace Sinter.Splice.Euler.Witness
open ZellicX86 hiding Op
open Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.LnsymSim

def top : F := 1 <<< 127
def expected : Mat := ⟨0x86,top,2,1⟩

theorem reduced : M top * M 2 = expected := by decide +kernel

theorem trace : auth [top,2] = expected := by
  change auth ([top] ++ [2]) = _
  rw [auth_append, auth_one, auth_one, reduced]

theorem replaced : replaceWhole (auth [top]) (auth [3]) (auth [2]) (auth [top,3]) = expected := by
  rw [← trace]
  exact (hot_splice_whole [top] [3] [2] []).symm

theorem transposed : auth [2,top] ≠ expected := by
  rw [← trace]
  exact transpose_context (x := 2) (y := top) (by decide) [] []

def aInit :=
  write_sfp 128 (allocated.av 5) 0x86 <|
  write_sfp 128 (allocated.av 4) 2 <|
  write_sfp 128 (allocated.av 2) 1 <|
  write_sfp 128 (allocated.av 1) 1 <|
  write_sfp 128 (allocated.av 0) top ArmState.default

def aEntry := set_program aInit (wordsToProgram 0 (A64.words image.arm64))

theorem aLoaded : ProgramLoadedAt aEntry (read_pc aEntry) (A64.words (kernel.emitArm64 allocated)) := by
  have pc : read_pc aEntry = 0 := by decide +kernel
  rw [pc]
  have e : image.arm64 = kernel.emitArm64 allocated := List.append_nil _
  rw [← e]
  exact programLoadedAt_set_program _ _ _ (by decide +kernel)

theorem arm_example : matrix (allocated.readsA (_root_.run 44 aEntry)).simd = expected := by
  have start : matrix (allocated.readsA aEntry).simd = M top := by decide +kernel
  have symbol : (allocated.readsA aEntry).simd 4 = 2 := by decide +kernel
  rw [arm64_advance allocated allocated_fits aEntry (by decide +kernel) (by decide +kernel) aLoaded,
    start, symbol, reduced]

def page : Mapping :=
  { prot := ⟨true,false,true⟩, backing := 0, pkey := 0, special := false,
    origin := none, area := 0, maxProt := ⟨true,false,true⟩, growsDown := false }

def mem : ZellicX86.Memory :=
  { map := mapOn [(16,1)] (fun _ => some page), cover := [(16,1)], covers := mapOn_covers,
    growsDown := [], fresh := 1,
    files := { page := fun _ _ => 0, size := fun _ => 0, denyWrite := fun _ => false,
               regular := fun _ => false }
    backings := fun _ => .priv fun off => image.x64[off.toNat]?.getD 0 }

/-- Supply an arbitrary process and thread. Only the code page, PC,
two debug flags and SIMD input registers are needed to enter the block. -/
def xEntry (host : State) : State :=
  let atPort (i : Port) := xmmOf (allocated.xv i)
  let zmm := fun j =>
    if j = atPort 0 then top.setWidth 512
    else if j = atPort 1 ∨ j = atPort 2 then 1
    else if j = atPort 4 then 2
    else if j = atPort 5 then 0x86
    else 0
  (host.withMem mem).modCpu fun c =>
    {c with rip := 0x10000, rflags := {c.rflags with tf := false, rf := false}, vec := {c.vec with zmm}}

theorem address : ∀ i : Fin 252,
    let a := (0x10000 : Addr).add i.val
    a.canonical false = true ∧ a.canonical true = true ∧
    pageOf a = 16 ∧ (pageOffset a).toNat = i.val := by decide +kernel

theorem xLoaded (host : State) (p : Profile) :
    BytesAt p.feat (xEntry host) (xEntry host).cpu.rip (kernel.emitX64 allocated) := by
  have e : image.x64 = kernel.emitX64 allocated := List.append_nil _
  rw [← e]
  intro i hi
  obtain ⟨c,d,m,o⟩ := address ⟨i, by rw [image_size.1] at hi; exact hi⟩
  have hm : mem.map (pageOf ((0x10000 : Addr).add i)) = some page := by rw [m]; rfl
  change ((0x10000 : Addr).add i).canonical p.feat.la57 = true ∧
    (mem.check p.feat host.cpu.pkru .fetch ((0x10000 : Addr).add i)).isNone = true ∧
    mem.readByte ((0x10000 : Addr).add i) = image.x64[i]
  refine ⟨by cases p.feat.la57 <;> assumption, ?_, ?_⟩
  · rw [Memory.check, hm]
    cases hp : p.feat.pku <;> simp [Memory.check.rest, hp, pkeyDenies, Mapping.allows, page,
      mem, Backing.filePage, Backing.noSource, Backing.unpopulated]
  · rw [Memory.readByte, hm]
    change image.x64[(pageOffset ((0x10000 : Addr).add i)).toNat]?.getD 0 = _
    change (pageOffset ((0x10000 : Addr).add i)).toNat = i at o
    rw [o, List.getElem?_eq_getElem hi]; rfl

theorem x86_example (host : State) (p : Profile) :
    ∃ t, X86.steps p 44 (xEntry host) = .pure (some t) ∧ matrix (allocated.readsX t).simd = expected := by
  obtain ⟨t,ex,e⟩ := x64_advance allocated allocated_fits p (xEntry host) rfl rfl (by rfl) (xLoaded host p)
  exact ⟨t,ex,e.trans reduced⟩

/-- #tooth The upstream machine cannot step over this opcode.
A proof about stock instruction alone would be false even at a legal site. -/
theorem stock_stop (p : Profile) (s : State) (d m : X86.V)
    (ht : s.cpu.rflags.tf = false)
    (h : FetchMatches (fetchByte p.feat s) (X86.encode .pmul d m)) :
    instruction p s = .pure (.stopped (.notModelled (.encoding 0x0f3a 0x44))) := by
  have e := X86.decode .pmul d m p.feat _ h
  simp only [instruction, ht, e, X86.decoded]
  rfl
#trjitt_verify_axioms stock_stop

theorem binary_exact (bs : List Byte) :
    (Image.binary bs).data.toList.map UInt8.toBitVec = bs := by
  simp [Image.binary, List.map_map, Function.comp_def]
#trjitt_verify_axioms binary_exact

#trjitt_verify_axioms reduced
#trjitt_verify_axioms trace
#trjitt_verify_axioms replaced
#trjitt_verify_axioms transposed
#trjitt_verify_axioms aLoaded
#trjitt_verify_axioms arm_example
#trjitt_verify_axioms address
#trjitt_verify_axioms xLoaded
#trjitt_verify_axioms x86_example
end Sinter.Splice.Euler.Witness
