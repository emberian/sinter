-- SPDX-License-Identifier: AGPL-3.0-only
namespace LiteralTables
def texts : Array String := #["a","bb","πππ","😺😺😺😺","abcde"]
def safe (n : Nat) := texts[n % 5]'(show n%5 < texts.size from Nat.mod_lt _ (by decide))
def plain (n : Nat) := (safe n).utf8ByteSize + texts.size
def boxed (n : Nat) :=
  let k : Fin texts.size := ⟨n%5,Nat.mod_lt _ (by decide)⟩
  texts[k].utf8ByteSize + texts.size
section
local instance : GetElem (Array String) Nat String (fun _ _ => True) := ⟨fun _ _ _ => "wrong-dict!"⟩
def changed (n : Nat) := texts[n]'True.intro |>.length
end
#guard (List.range 5).map plain == [6,7,11,21,10]
#guard (List.range 5).map boxed == [6,7,11,21,10]
#guard changed 3 == 11
end LiteralTables
