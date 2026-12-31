/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.Elf64Exe

/-! Layout of the final freestanding executable. The debug writer relocates
the section directory and changes the program headers, so a certificate
for the intermediate symbol image alone cannot describe this file. -/
set_option autoImplicit false
namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Object Elf64Exe DebugSym DwarfUnwind

def ElfSymbols (img : ByteArray) (count : Nat) (sections := 5) :=
  let sym := u64 img (u64 img 40 + 128 + 24)
  let str := u64 img (u64 img 40 + 192 + 24)
  u64 img 40 + 64*sections = img.size ∧ sym + 24*(count+1) = str ∧
    ∀ i < count, sym + 24*(i+1) + 24 ≤ str ∧ str ≤ img.size

/-- The relocated .text section starts immediately after the four
program headers, at the launch address. It covers the stub and code. -/
def ElfDebugText (img code : ByteArray) :=
  let t := u64 img 40 + 64
  u64 img (t+24) = u64 img 32 + 4*56 ∧ u64 img (t+16) = u64 img 24 ∧
  u64 img (t+32) = codeOff + code.size - startOff

structure ElfDebugLayout (img code : ByteArray) (cfg : Launch) (xs : Symbols)
    (m : SinterModule) (wit : X64.X64ModWitness) (heap : Bool) (sources : Sources)
    (runtime : Nat) : Prop where
  entry : u64 img 24 = base + startOff
  phoff : u64 img 32 = debugPhOff
  phnum : u32 img 56 % 65536 = 4
  shentsize : u32 img 56 / 65536 = 64
  shnum : u32 img 60 % 65536 = 10
  shstrndx : u32 img 60 / 65536 = 4
  textSection : ElfDebugText img code
  text : img.extract codeOff (codeOff+code.size) = code
  arity : cfg.arity ≤ 5
  targets : ∀ off ∈ cfg.targets,
    base + codeOff + off < base + (codeOff + code.size) ∧ base + codeOff + off < 2^32
  launch : ∃ stub, startBytes cfg = some stub ∧
    img.extract startOff (startOff+stub.length) = ByteArray.mk ⟨stub⟩ ∧
    ∃ original eh body ps t rows line, writeWithSymbols cfg code xs = some original ∧
      DwarfUnwind.layout m wit code xs heap (cfg.arity != 0) (base+codeOff) sources runtime =
        some (body,rows) ∧
      ps = #[⟨base+startOff,stub.length,⟨#[7,16]⟩⟩] ++ body ∧
      DwarfUnwind.emit (base+eh) ps = some t ∧ debugBounds img original code eh t = true ∧
      u32 img (debugPhOff+168) = gnuEhFrame.toNat ∧
      debugLine rows = some line ∧ img.extract (lineOff img) (lineOff img+line.size) = line ∧
      img.extract eh (eh+t.header.size) = t.header ∧
      img.extract (eh+frameOff ps.size) (eh+frameOff ps.size+t.frames.size) = t.frames

private theorem u32_slice (b : ByteArray) (p i : Nat)
    (fits : p+256 ≤ b.size) (inside : i+4 ≤ 256) :
    u32 (b.extract p (p+256)) i = u32 b (p+i) := by
  have n : i+4 ≤ (b.extract p (p+256)).size := by rw [ByteArray.size_extract]; omega
  simp only [u32,CodeBuf.readU32LE,dite_eq_left n,dite_eq_left (show p+(i+4) ≤ b.size by omega),
    ByteArray.getElem_extract,Nat.add_assoc]

private theorem u64_slice (b : ByteArray) (p i : Nat)
    (fits : p+256 ≤ b.size) (inside : i+8 ≤ 256) :
    u64 (b.extract p (p+256)) i = u64 b (p+i) := by
  rw [u64,u64,u32_slice b p i fits (by omega),u32_slice b p (i+4) fits (by omega),Nat.add_assoc]

private theorem debug_sections {cfg : Launch} {code img original : ByteArray}
    {xs : Symbols} {eh : Nat} {t : Tables}
    (plain : writeWithSymbols cfg code xs = some original)
    (checked : debugBounds img original code eh t = true) :
    ElfDebugText img code ∧ ElfSymbols img (xs.size+1) 10 := by
  have bounds := (writeWithSymbols_certified plain).2
  simp only [elfBounds,Bool.false_eq_true,↓reduceIte,Nat.reduceMul,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at bounds
  simp only [debugBounds,Bool.and_eq_true,beq_iff_eq,and_assoc] at checked
  obtain ⟨_,_,size,entry,phoff,_,_,_,_,_,_,_,directory,data,_⟩ := checked
  -- The first four directory entries moved together. The symbol data
  -- itself stays at the same file offset, below the relocated directory.
  have moved (s i : Nat) (hi : s+i+8 ≤ 256) :
      u64 img (u64 img 40+s+i) = u64 original (u64 original 40+s+i) := by
    rw [Nat.add_assoc,Nat.add_assoc (u64 original 40),← u64_slice img _ _ (by omega) hi,
      directory,u64_slice original _ _ (by omega) hi]
  constructor
  · unfold ElfDebugText
    dsimp only
    rw [entry,phoff,moved 64 24 (by decide),moved 64 16 (by decide),moved 64 32 (by decide)]
    change _ = startOff ∧ _
    omega
  have extent := congrArg ByteArray.size data
  rw [ByteArray.size_extract,ByteArray.size_extract] at extent
  unfold ElfSymbols
  dsimp only
  rw [moved 128 24 (by decide),moved 192 24 (by decide)]
  refine ⟨size,by omega,fun i hi => ?_⟩
  omega

theorem elf_debug_layout {cfg : Launch} {code img : ByteArray} {xs : Symbols}
    {m : SinterModule} {wit : X64.X64ModWitness} {heap : Bool}
    {sources : Sources} {runtime : Nat}
    (ok : writeWithDebug cfg code xs m wit heap sources runtime = some img) :
    ElfDebugLayout img code cfg xs m wit heap sources runtime ∧ ElfSymbols img (xs.size+1) 10 := by
  obtain ⟨text,stub,orig,eh,body,ps,t,rows,line,start,bytes,plain,launch,layoutEq,root,
    emitted,checked,rest⟩ := writeWithDebug_certified ok
  obtain ⟨_,arity,_,targets,_⟩ := checkLaunch_sound _ _ _ launch
  have fields := checked
  simp only [debugBounds,Bool.and_eq_true,beq_iff_eq,and_assoc] at fields
  obtain ⟨_,_,_,entry,phoff,phnum,shnum,_⟩ := fields
  obtain ⟨sectionOk,syms⟩ := debug_sections plain checked
  refine ⟨⟨entry,phoff,by rw [phnum],by rw [phnum],by rw [shnum],
    by rw [shnum],sectionOk,text,arity,?_,stub,start,bytes,orig,eh,body,ps,t,
    rows,line,plain,layoutEq,root,emitted,checked,rest⟩,syms⟩
  intro off h
  obtain ⟨bound,fit⟩ := targets off h
  rw [ByteArray.size_extract] at bound
  exact ⟨by omega,fit⟩

end Sinter.Assurance
