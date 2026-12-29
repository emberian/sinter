-- SPDX-License-Identifier: AGPL-3.0-only
-- Stack operations and indexed local registers. Branch targets are absolute.
inductive Op where
  | push (n : Nat)
  | load (r : Nat)
  | store (r : Nat)
  | add
  | sub
  | mul
  | rem
  | dup
  | swap
  | jump (target : Nat)
  | jz (target : Nat)
  | halt
  deriving Inhabited

partial def execute (code : Array Op) (pc : Nat) (regs : Array Nat) (stack : List Nat) : Nat :=
  match code[pc]! with
  | .push n => execute code (pc+1) regs (n::stack)
  | .load r => execute code (pc+1) regs (regs[r]!::stack)
  | .store r => match stack with
    | x::xs => execute code (pc+1) (regs.set! r x) xs
    | _ => 0
  | .jump k => execute code k regs stack
  | .jz k => match stack with
    | x::xs => execute code (if x = 0 then k else pc+1) regs xs
    | _ => 0
  | .dup => match stack with
    | x::xs => execute code (pc+1) regs (x::x::xs)
    | _ => 0
  | .halt => regs[1]!
  | op => match stack with
    | x::y::xs =>
      let next := match op with
        | .add => (y+x)::xs
        | .sub => (y-x)::xs
        | .mul => (y*x)::xs
        | .rem => (y%x)::xs
        | .swap => y::x::xs
        | _ => []
      execute code (pc+1) regs next
    | _ => 0

-- Split module
-- Polynomial rolling hash of the descending counter, modulo 65521.
partial def assemble (ops : List Op) (code : Array Op) : Array Op :=
  match ops with
  | [] => code
  | x::xs => assemble xs (code.push x)

def program : Array Op :=
  assemble [.load 0, .dup, .jz 16, .load 1, .push 131, .mul, .swap, .add,
    .push 65521, .rem, .store 1, .load 0, .push 1, .sub, .store 0,
    .jump 0, .halt] (Array.mkEmpty 17)

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  UInt64.ofNat (execute program 0 ((Array.mkEmpty 2).push n |>.push 1) [])
