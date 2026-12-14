/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheRibbonSurfaceForLinkGeometryAndReceiverExecution
title: Ribbon surface in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, RibbonSurface142.lean and its original source and build records.
statement: Defines ribbon surface data for link geometry and receiver execution, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_ribbon_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.RibbonSurface142

open APFOne.TilingUnderH APFPaper6.MarkGrid APFOne.SibsFluxClosure

open APFOccupant.LocalHalfTurn Seeker.Incidence139

def transverse (L : LinksQ) : ZMod 4 :=
  squareFlux L 0 (0,1,2) + squareFlux L 0 (0,2,2)

end Seeker.RibbonSurface142
