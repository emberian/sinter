-- SPDX-License-Identifier: AGPL-3.0-only
set_option autoImplicit false
namespace AddModTest

-- Exercise a literal denominator after another numeric operation, where
-- the general numeric emitter can see it instead of the prefix pass.
def limb (n : Nat) :=
  match n % 4 with
  | 0 => n
  | 1 => 4611686018427387903
  | 2 => 4611686018427387904 + n
  | _ => 1267650600228229401496703205376 + n

def probe (x y : Nat) :=
  let a := x + y
  (a + x) % 23 + (x + y) % 32 + (x + x) % 1000003 +
    (y + 1) % 1 + (x + y) % 4611686018427387903

def small (n : Nat) := probe (limb n) (limb (n / 4)) % 1000003

-- Zero and dynamic or boxed divisors must retain the full runtime path.
def full (n : Nat) :=
  let x := limb n
  let y := limb (n / 4)
  (x + y) % 0 + (x + y) % 4611686018427387905 + (y + x) % (n / 3)

end AddModTest
