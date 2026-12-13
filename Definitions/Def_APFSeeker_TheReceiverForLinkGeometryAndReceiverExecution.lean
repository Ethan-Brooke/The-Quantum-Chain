/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheReceiverForLinkGeometryAndReceiverExecution
title: Receiver in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Receiver142.lean and its original source and build records.
statement: Defines receiver data for link geometry and receiver execution, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_interference_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Receiver142

open APFOne.Quarter APFOne.AWaysCarrying

open APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFPaper6.MarkGrid APFSib.Links Seeker.Interference142

def column (first : Bool) (q : V3) (f : JField) (p : V3) : Num4 :=
  if first then (swapJ (f p q)).1 else (swapJ (f p q)).2

def component (first : Bool) (j : Joint2) : ℤ × ℤ :=
  if first then (j.2.r,j.2.x) else (j.2.y,j.2.z)

def clockLeg (L : LinksQ) (f : JField) : JField :=
  let tick := fun k => tickFirstThrough k (L k)
  tick 2 (tick 1 (tick 0 (tick 2 (tick 1 (madeFirstF pickup false f)))))

end Seeker.Receiver142
