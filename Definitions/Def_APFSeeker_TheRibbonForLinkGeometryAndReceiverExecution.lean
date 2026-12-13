/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheRibbonForLinkGeometryAndReceiverExecution
title: Ribbon in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Ribbon142.lean and its original source and build records.
statement: Signed link sums of the two paths up to their meeting point (1,2,3). Their final propagation to the detector uses a common link.
-/
import Theorems.Thm_APFSeeker_the_receiver_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Ribbon142

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

open APFOne.AWaysCarrying APFOne.Quarter Seeker.Interference142

/-- Signed link sums of the two paths up to their meeting point (1,2,3).
Their final propagation to the detector uses a common link. -/
def northArm (L : LinksQ) : ZMod 4 :=
  L 1 ⟨0,2,2⟩ + L 2 ⟨0,3,2⟩ + L 0 ⟨0,3,3⟩ - L 1 ⟨1,2,3⟩

def southArm (L : LinksQ) : ZMod 4 :=
  -L 1 ⟨0,1,2⟩ + L 2 ⟨0,1,2⟩ + L 0 ⟨0,1,3⟩ + L 1 ⟨1,1,3⟩

def contrast (L : LinksQ) : ZMod 4 := southArm L - northArm L

def surrogate (L : LinksQ) (_ y : ℤ) : ZMod 4 :=
  if y = 2 then -northArm L else southArm L

def carry (L : LinksQ) (u v : ℤ) : Num4 :=
  runW L [.tick 1,.tick 2,.tick 0,.tick 1,.tick 2]
    (onlyAt pickup ⟨0,0,u,v⟩) detector

end Seeker.Ribbon142
