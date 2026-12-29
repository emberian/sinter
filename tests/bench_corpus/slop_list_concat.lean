-- SPDX-License-Identifier: AGPL-3.0-only
-- A left spine makes append traverse a growing prefix on every return.
inductive Rope where
  | leaf (x : Nat)
  | join (a b : Rope)
  deriving Inhabited

partial def spine (n : Nat) : Rope :=
  if n = 0 then .leaf 11 else .join (spine (n-1)) (.leaf ((n*17)%251))

partial def flatten (t : Rope) : List Nat :=
  match t with
  | .leaf x => [x]
  | .join a b => flatten a ++ flatten b

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  (flatten (spine n)).foldl (fun h x => h*131 + UInt64.ofNat x) 0
