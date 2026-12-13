/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_ThePickupForLinkGeometryAndReceiverExecution
title: Pickup in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Pickup142.lean and its original source and build records.
statement: Defines pickup data for link geometry and receiver execution, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_native_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_geometry_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Pickup142

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWays APFPaper6.TwoWaysGrid

open Seeker.Native142 Seeker.Patterns139 APFSib.Links

open APFOne.TicksBeforePair (site)

def point : V3 := ⟨0,2,2⟩

abbrev startRow : Num4 := ⟨-4,0,0,-4⟩

abbrev zeroN : Num4 := ⟨0,0,0,0⟩

def reaches : Nat → V3 → Bool
  | 0,p => decide (p = site)
  | n+1,p => reaches n (behind (axis n) p) || reaches n (ahead (axis n) p)

def ready (A : ℤ → ℤ → ZMod 4) (p : V3) : Joint2 :=
  if p = point then (zeroN,(value (links A) 6 point).2) else zeroJ

end Seeker.Pickup142
