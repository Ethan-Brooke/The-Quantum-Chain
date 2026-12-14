/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheFourFacesForLinkGeometryAndReceiverExecution
title: Four faces in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, FourFaces142.lean and its original source and build records.
statement: Defines four faces data for link geometry and receiver execution, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_spatial_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Spatial142

open APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace APFOccupant.LocalHalfTurn

open Seeker.Incidence139 Seeker.RibbonSurface142

def sideFaces (L : LinksQ) : Prop :=
  squareFlux L 0 (0,1,2) ≠ 0 ∨ squareFlux L 0 (0,2,2) ≠ 0

end Seeker.Spatial142
