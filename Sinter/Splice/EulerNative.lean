-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Splice.NativeContract
import Sinter.Splice.EulerContinuant

/-! Two independent row updates. Ports 0..3 hold a,b,c,d, port 4 holds
the symbol, port 5 the reduction multiplier (low limb 0x86), 6..9 are
scratch. All numbers here name logical ports, never machine registers. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Sinter.Splice.Euler
open Sinter.Backend Sinter.Ir
open Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.LnsymSim

abbrev Port := Fin 10
abbrev File := Port → F

def row (x y : Port) : List (Instr Port) :=
  [⟨.swap,6,x⟩, ⟨.swap,7,4⟩, ⟨.copy,8,6⟩, ⟨.pmul,8,7⟩,  -- high × high
   ⟨.pmul,6,4⟩, ⟨.copy,9,x⟩, ⟨.pmul,9,7⟩, ⟨.xor,9,6⟩,   -- cross terms
   ⟨.swap,8,8⟩, ⟨.copy,6,8⟩, ⟨.pmul,6,5⟩, ⟨.xor,8,6⟩,
   ⟨.xor,9,8⟩,
   ⟨.swap,9,9⟩, ⟨.copy,6,9⟩, ⟨.pmul,6,5⟩, ⟨.xor,9,6⟩,
   ⟨.copy,6,x⟩, ⟨.pmul,x,4⟩, ⟨.xor,x,9⟩, ⟨.xor,x,y⟩, ⟨.copy,y,6⟩]

def code := row 0 1 ++ row 2 3
def writes : List Port := [0,1,2,3,6,7,8,9]
def outputs : List Port := [0,1,2,3]

def reduce (r x : F) := swap64 x ^^^ clmul64 (lo (swap64 x)) (lo r)

def product (r x y : F) :=
  clmul64 (lo x) (lo y) ^^^ reduce r
    ((clmul64 (lo x) (lo (swap64 y)) ^^^ clmul64 (lo (swap64 x)) (lo y)) ^^^
      reduce r (clmul64 (lo (swap64 x)) (lo (swap64 y))))

theorem product_eq (r x y : F) (h : lo r = 0x86) : product r x y = gf128Mul x y := by
  simp only [product, reduce, swap_lo, h, fold_swap, gf128Mul]
#trjitt_verify_axioms product_eq

def matrix (a : File) : Mat := ⟨a 0,a 1,a 2,a 3⟩

def update (a : File) (i : Port) : F :=
  match i.val with
  | 0 => product (a 5) (a 0) (a 4) ^^^ a 1
  | 1 => a 0
  | 2 => product (a 5) (a 2) (a 4) ^^^ a 3
  | 3 => a 2
  | _ => a i

/-- Expose the row boundary so reduction of the second row never
recomputes the first row for each individual register lookup. -/
theorem second_row (a : File) :
    matrix (interpret (row 2 3) a) =
      ⟨a 0, a 1, product (a 5) (a 2) (a 4) ^^^ a 3, a 2⟩ := by rfl
#trjitt_verify_axioms second_row

theorem code_matrix (a : File) : matrix (interpret code a) = matrix (update a) := by
  have e : interpret code a = interpret (row 2 3) (interpret (row 0 1) a) :=
    List.foldl_append
  rw [e, second_row]
  rfl
#trjitt_verify_axioms code_matrix

theorem implements (a : File) : ∀ i ∈ outputs, interpret code a i = update a i := by
  intro i hi
  simp only [outputs, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact congrArg Mat.a (code_matrix a)
  · exact congrArg Mat.b (code_matrix a)
  · exact congrArg Mat.c (code_matrix a)
  · exact congrArg Mat.d (code_matrix a)
#trjitt_verify_axioms implements

theorem declared : ∀ i ∈ code, i.dst ∈ writes := by decide +kernel
#trjitt_verify_axioms declared

def kernel : NativeSpliceSpec 1 10 := vectorSplice code writes outputs update declared implements

theorem computes (a : File) (h : lo (a 5) = 0x86) :
    matrix (update a) = advance (matrix a) (a 4) := by
  change Mat.mk (product (a 5) (a 0) (a 4) ^^^ a 1) (a 0)
    (product (a 5) (a 2) (a 4) ^^^ a 3) (a 2) = _
  rw [product_eq _ _ _ h, product_eq _ _ _ h]; rfl
#trjitt_verify_axioms computes

theorem output_eq (a t : Values 1 10) (h : lo (a.simd 5) = 0x86)
    (o : Outputs kernel.toEffects t (kernel.spec a)) :
    matrix t.simd = matrix a.simd * M (a.simd 4) := by
  rw [← advance_eq, ← computes _ h]
  have e : ∀ i ∈ outputs, t.simd i = update a.simd i := o.2
  unfold matrix
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
#trjitt_verify_axioms output_eq

theorem x64_advance (b : Site 1 10) (fit : b.Fits kernel.toEffects)
    (p : ZellicX86.Profile) (s : ZellicX86.State)
    (ht : s.cpu.rflags.tf = false) (hr : s.cpu.rflags.rf = false)
    (k : lo ((b.readsX s).simd 5) = 0x86)
    (load : BytesAt p.feat s s.cpu.rip (kernel.emitX64 b)) :
    ∃ t, X86.steps p 44 s = .pure (some t) ∧
      matrix (b.readsX t).simd = matrix (b.readsX s).simd * M ((b.readsX s).simd 4) := by
  obtain ⟨t,ex,_,_,_,_,o,_⟩ := kernel.refineX64 b fit p s ht hr load
  exact ⟨t,ex,output_eq _ _ k o⟩
#trjitt_verify_axioms x64_advance

theorem arm64_advance (b : Site 1 10) (fit : b.Fits kernel.toEffects)
    (s : ArmState) (ok : read_err s = .None)
    (k : lo ((b.readsA s).simd 5) = 0x86)
    (load : ProgramLoadedAt s (read_pc s) (A64.words (kernel.emitArm64 b))) :
    matrix (b.readsA (run 44 s)).simd = matrix (b.readsA s).simd * M ((b.readsA s).simd 4) := by
  obtain ⟨_,_,_,_,o,_⟩ := kernel.refineArm64 b fit s ok load
  exact output_eq _ _ k o
#trjitt_verify_axioms arm64_advance

/-- A call site may carry a pointer and a live SIMD neighbor. Simultaneous
block formals model the register pressure at inline entry, including scratch. -/
def pressure : SinterFunc :=
  SinterFunc.ofSlots "continuant" 12 .i64
    #[.v128,.v128,.v128,.v128,.v128,.v128,.v128,.v128,.v128,.v128,.v128,.i64,.tok]
    #[{startOp := 0, endOp := 1, paramsOff := 0, paramsCnt := 12, tokParam := 12}]
    #[.ret .i64 11 12] #[0,1,2,3,4,5,6,7,8,9,10,11]

def allocated : Site 1 10 where
  xp := linearScanAlloc pressure 10 12
  ap := linearScanAlloc pressure 16 16
  gpr _ := 11
  simd i := i.val.toUInt16
  liveThrough := [4,5,10,11]
  flagsLive := true

theorem allocated_fits : allocated.Fits kernel.toEffects := by decide +kernel
#trjitt_verify_axioms allocated_fits

def image := weaveNativeSplice kernel allocated allocated_fits ⟨[],[]⟩

theorem image_size : image.x64.length = 252 ∧ image.arm64.length = 176 := by decide +kernel
#trjitt_verify_axioms image_size

/-- Raw, fall-through code. Register files list the ten physical vector
indices in port order. Callers provide the input registers and continuation. -/
def writeKernel (dir : String) : IO Unit := do
  IO.FS.createDirAll dir
  let ports := List.finRange 10
  let regs (f : Port → Nat) := String.intercalate " " (ports.map fun i => toString (f i)) ++ "\n"
  IO.FS.writeBinFile (dir ++ "/x64.bin") (Image.binary image.x64)
  IO.FS.writeBinFile (dir ++ "/arm64.bin") (Image.binary image.arm64)
  IO.FS.writeFile (dir ++ "/x64.regs") (regs fun i => (allocated.xv i).val)
  IO.FS.writeFile (dir ++ "/arm64.regs") (regs fun i => (allocated.av i).toNat)

/-- #tooth A scratch port cannot reuse the symbol. -/
theorem alias_refused :
    (bindSite kernel.toEffects {allocated with simd := fun i => if i = 7 then 4 else allocated.simd i}).isSome
      = false := by decide +kernel
#trjitt_verify_axioms alias_refused

/-- #tooth A live-through neighbor in the write set blocks allocation. -/
theorem live_refused :
    (bindSite kernel.toEffects {allocated with liveThrough := [8]}).isSome = false := by decide +kernel
#trjitt_verify_axioms live_refused

/-- #tooth Hiding even one scratch write fails the upstream proof obligation. -/
theorem undeclared_refused : ¬ (∀ i ∈ code, i.dst ∈ (writes.erase 6)) := by decide +kernel
#trjitt_verify_axioms undeclared_refused

/-- #tooth The high-limb immediate cannot inhabit the low-limb decoder proof. -/
theorem immediate_refused (f : X86.Fetch) :
    X86.pclmul (X86.feed f [0x66,0x40,0x0f,0x3a,0x44,0xc1,1]) = none := by rfl
#trjitt_verify_axioms immediate_refused

/-- #tooth Changing the element width cannot inhabit the PMULL decoder proof. -/
theorem width_refused : decode_raw_inst 0x0e21e000 ≠ some (A64.decoded .pmul 0 1) := by
  decide +kernel
#trjitt_verify_axioms width_refused

theorem swapped_fits :
    ({ allocated with simd := fun i => if i = 0 then 9 else if i = 9 then 0 else allocated.simd i }
      : Site 1 10).Fits kernel.toEffects := by decide +kernel
#trjitt_verify_axioms swapped_fits

/-- #tooth Spilled SIMD operands cannot silently select a scratch register. -/
theorem spill_refused :
    (bindSite kernel.toEffects {allocated with xp :=
      {allocated.xp with locs := allocated.xp.locs.set! 0 (.spill128 0)}}).isSome = false := by
  decide +kernel
#trjitt_verify_axioms spill_refused

/-- #tooth A flag-writing replacement would invalidate the live condition. -/
theorem flags_refused :
    (bindSite {kernel.toEffects with clobbersFlags := true} allocated).isSome = false := by
  decide +kernel
#trjitt_verify_axioms flags_refused

end Sinter.Splice.Euler
