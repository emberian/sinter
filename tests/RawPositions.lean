-- SPDX-License-Identifier: AGPL-3.0-only
/-! Raw positions are byte offsets. Include embedded NUL, every change
    of UTF-8 width, empty strings, positions in the middle of a character
    and arbitrarily large offsets. -/
set_option autoImplicit false
namespace RawPositions

def sample (n : Nat) : String :=
  match n % 4 with
  | 0 => "aβ界🙂z"
  | 1 => ""
  | 2 => String.ofList ['\x00','\x7f','\u0080','\u07ff','\u0800','\uffff',Char.ofNat 0x10000,Char.ofNat 0x10ffff]
  | _ => ("Aβ".push (Char.ofNat (0x1f600+n%63))).push '🦆'

def observe (s : String) (i : Nat) : Nat :=
  let p : String.Pos.Raw := ⟨i⟩
  let c := p.get s
  let n := p.next s
  c.toNat*1009 + (n.byteIdx-i)

def both (n : Nat) := observe (sample n) (n/4)
def huge (n : Nat) := observe (sample n) (2^70+n/4)
def edge (n : Nat) := observe (sample n) (2^63-1+n/4)
def read (n : Nat) := (String.Pos.Raw.get (sample n) ⟨n/4⟩).toNat
def skip (n : Nat) := (String.Pos.Raw.next (sample n) ⟨n/4⟩).byteIdx

#guard observe "β" 0 == 'β'.toNat*1009 + 2
#guard observe "β" 1 == (default : Char).toNat*1009 + 1
#guard observe "" 0 == (default : Char).toNat*1009 + 1
#guard observe "β" (2^70) == (default : Char).toNat*1009 + 1
end RawPositions

def main (args : List String) : IO Unit := do
  let x := (args.headD "0").toNat!
  IO.println (RawPositions.both x)
  IO.println (RawPositions.huge x)
  IO.println (RawPositions.edge x)
  IO.println (RawPositions.read x)
  IO.println (RawPositions.skip x)
