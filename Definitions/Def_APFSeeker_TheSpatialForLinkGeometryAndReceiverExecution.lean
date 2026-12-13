/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheSpatialForLinkGeometryAndReceiverExecution
title: Spatial in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Spatial142.lean and its original source and build records.
statement: One occupied xy face through this pivot at height zero suffices.
-/
import Theorems.Thm_APFSeeker_the_ribbon_surface_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Spatial142

open APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace APFOccupant.LocalHalfTurn

open Seeker.Incidence139 APFPaper6.MarkGrid

/-- One occupied xy face through this pivot at height zero suffices. -/
def covered (L : LinksQ) : Prop := ∃ s ∈ Rect616.planeTurns L 0, corner (0,2) s

end Seeker.Spatial142
