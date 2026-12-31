/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalBuffers
import Sinter.Assurance.PhysicalReplay

/-! In-place COW for a one-element array or byte array. A real store to
element zero agrees with logical initialization because the existing
header, length and capacity are already the desired words. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 131072
set_option maxHeartbeats 1600000
namespace Sinter.Assurance.HeapSim.Cow
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation Sinter.Runtime
open Allocator (rd wr depth skip observe invoke)
open HeapInjection (Injection storeWords)

theorem bytes_ext {x y : ByteArray} (eq : ∀ i : Nat, x[i]? = y[i]?) : x = y := by
  cases x
  cases y
  congr 1
  exact Array.ext_getElem? eq

theorem write_back {x : ByteArray} {off : Nat} {v : UInt64} (fit : off + 8 ≤ x.size)
    (read : baReadU64LE x off = v) : baWriteU64LE x off v = x := by
  let y := baWriteU64LE x off v
  have size : y.size = x.size := baWriteU64LE_size ..
  apply bytes_ext
  intro i
  by_cases bound : i < x.size
  · by_cases apart : i < off ∨ off + 8 ≤ i
    · rw [byte_get _ (by rw [baWriteU64LE_size]; exact bound),byte_get x bound,
        baWriteU64LE_get!_out _ _ _ _ apart]
    · let j : Fin 8 := ⟨i-off,by omega⟩
      have eq : off+j.val = i := by dsimp [j]; omega
      have after := read_byte y off j (by rw [size]; exact fit)
      have before := read_byte x off j fit
      rw [eq,read] at before
      rw [eq,show baReadU64LE y off = v from baReadU64LE_write_self _ _ _ fit] at after
      exact after.trans before.symm
  · change y.data[i]? = x.data[i]?
    have lt : ¬ i < y.data.size := by change ¬ i < y.size; rw [size]; exact bound
    rw [getElem?_neg _ i lt,getElem?_neg _ i bound]

inductive Item where
  | word (v : RcVal) (x : UInt64)
  | byte (b : UInt8)

def data : Item → Data
  | .word v x => .array [v] [x]
  | .byte b => .bytes [b]

def proc : Item → UInt16
  | .word .. => ArrayLayout.set
  | .byte .. => ByteOp.idx .set

def value : Item → UInt64
  | .word _ x => x
  | .byte b => b.toUInt64

variable (v u : ArenaView) (p : UInt64)

def store : Item → ArenaView
  | .word _ x => wr v (p + ((0 : UInt64) <<< 3)) x 24
  | .byte b => v.writeMasked .w8 (p + 0) 24 b.toUInt64

def validIndex := (evalCmp .ult false 0 (rd v p 8) != 0) = true
def noDrain :=
  ((evalCmp .ugt true (rd v p) 1 &&& evalCmp .ne false (depth v u) 0) != 0) = false

def fast : Item → Prop
  | .word .. =>
    let grow := 0 &&& evalCmp .eq false (rd v p 8) (rd v p 16)
    validIndex v p ∧ noDrain v u p ∧
      ((evalCmp .eq true (rd v p) 1 &&& evalCmp .eq false grow 0) != 0) = true ∧
      (Allocator.atomicRead v 0 offGcPhase != 0) = false ∧
      skip (rd v (p+((0 : UInt64) <<< 3)) 24) = true ∧ True
  | .byte .. =>
    validIndex v p ∧ noDrain v u p ∧
      ((evalCmp .eq true (rd v p) 1 &&& evalCmp .ule false (rd v p 8) (rd v p 16)) != 0) = true ∧ True

theorem word_path (z : RcVal) (x : UInt64) :
    Allocator.trace ArrayLayout.set [p,0,x] v u [true,false,true,false,true] =
      (fast v u p (.word z x),.ok p #[store v p (.word z x),u]) := by path_refl

theorem byte_path (b : UInt8) :
    Allocator.trace (ByteOp.idx .set) [p,0,b.toUInt64] v u [true,false,true] =
      (fast v u p (.byte b),.ok p #[store v p (.byte b),u]) := by path_refl

variable {v u p} {w : World} {ρ : Injection} {h : RcHeap} {a : Nat} {pl : ObjPayload} {i : Item}

theorem call (ok : fast v u p i) :
    observe (invoke (proc i) [p,0,value i] v u) = .ok p #[store v p i,u] := by
  cases i with
  | word z x => exact Allocator.replayObs (word_path v u p z x) ok
  | byte b => exact Allocator.replayObs (byte_path v u p b) ok

def cap (w : World) (p : UInt64) := (baReadU64LE w.heap.bytes (p.toNat+16)).toNat

theorem same_store (im : Physical h ρ w) (live : h.getCell a = .live 1 pl)
    (atP : w.At (ρ a) (data i).block) (buf : Buffer w (ρ a) (data i).block 1 (data i).stride)
    (room : (ρ a).toNat+32 ≤ w.heap.byteLen.toNat) :
    store w.heap (ρ a) i = (data i).init w.heap (ρ a) (cap w (ρ a)) := by
  let x := ρ a
  have fit : x.toNat + 32 ≤ w.heap.bytes.size := Nat.le_trans room (capacity im.valid)
  have sl : HeapInjection.Slab w.heap w.heap.byteLen.toNat :=
    ⟨(im.valid.spatial 0 _ im.valid.arena).1,im.valid.mask,Nat.le_refl _⟩
  obtain ⟨c,hc,rc,_⟩ := im.cells _ _ _ live
  cases im.valid.unique _ _ _ atP hc
  have head := header_read im.valid atP
  rw [rc] at head
  have read : baReadU64LE w.heap.bytes x.toNat = hdr (data i).block 1 := by
    simpa only [rd,ArenaView.readMasked,unmasked im.valid (p := ρ a) (by omega)] using head
  have len : baReadU64LE w.heap.bytes (x.toNat+8) = (data i).len.toUInt64 := by
    rw [← UInt64.toNat_inj,buf.2.1]; cases i <;> rfl
  have space : baReadU64LE w.heap.bytes (x.toNat+16) = (cap w x).toUInt64 := by
    simp [cap]
  have eq : storeWords w.heap.bytes x.toNat
      [hdr (data i).block 1,(data i).len.toUInt64,(cap w x).toUInt64] = w.heap.bytes := by
    simp only [storeWords]
    rw [write_back (by omega) read,write_back (by omega) len,
      show x.toNat+8+8 = x.toNat+16 by omega,write_back (by omega) space]
  have off : w.heap.maskedOff x 24 = x.toNat+24 := sl.address (x := x) (d := 24) room
  have inside : x.toNat + 24 < w.heap.bytes.size := by omega
  unfold Data.init
  rw [eq]
  cases i <;> simp [store,wr,ArenaView.writeMasked,x] at off ⊢ <;>
    simp [off,show (ρ a).toNat+24 < w.heap.bytes.size from inside,data,Data.store,storeWords,putBytes]

theorem run (im : Physical h ρ w) (live : h.getCell a = .live 1 pl)
    (atP : w.At (ρ a) (data i).block) (buf : Buffer w (ρ a) (data i).block 1 (data i).stride)
    (room : (ρ a).toNat+32 ≤ w.heap.byteLen.toNat) (good : (data i).valid w ρ)
    (views : w.views = #[w.heap,u]) (ok : fast w.heap u (ρ a) i) :
    let g := {h.setCell a (.live 1 (data i).payload) with reuseHits := h.reuseHits+1}
    ∃ r : Run, r.initial = w ∧ r.args = [ρ a,0,value i] ∧ r.result = .answer (ρ a) ∧
      r.exec (Allocator.procedure (proc i)) ∧ r.safe (Allocator.procedure (proc i)) ∧
      r.decoded (.ptr a) g := by
  have size : (data i).len ≤ cap w (ρ a) := by
    rw [show (data i).len = 1 by cases i <;> rfl]
    exact buf.2.2.1
  obtain ⟨phys,frame⟩ := Data.unique im live atP buf rfl good size
  have result := call ok
  rw [same_store im live atP buf room] at result
  obtain ⟨log,exec,safe⟩ := invoke_safe im.valid views result
  let v := (data i).init w.heap (ρ a) (cap w (ρ a))
  have mem : (update w v).views = #[v,u] := by change w.views.set! 0 v = _; rw [views]; rfl
  have pres : Preserved w.views #[v,u] := by rw [← mem]; exact frame
  exact ⟨⟨[ρ a,0,value i],w,256,#[v,u],log,.answer (ρ a)⟩,rfl,rfl,rfl,exec,safe,
    pres,update w v,mem,phys.valid,ρ,phys,rfl⟩

end Sinter.Assurance.HeapSim.Cow
