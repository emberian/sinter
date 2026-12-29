/- SPDX-License-Identifier: AGPL-3.0-only -/
import tests.standalone.Support

def throughProof (n : Nat) : Nat := Support.slow n
def throughOverride (n : Nat) : Nat := Support.logical n
