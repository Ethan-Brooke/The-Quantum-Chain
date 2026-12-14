/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_ribbon_surface_statements_for_link_geometry_and_receiver_execution
title: Ribbon surface in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, RibbonSurface142.lean and its original source and build records.
statement: Vanishing transverse sum suffices. This is the exact weaker condition if the comparison asks only whether the loop is present.
-/
import Definitions.Def_APFSeeker_TheRibbonSurfaceForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.RibbonSurface142

open APFOne.TilingUnderH APFPaper6.MarkGrid APFOne.SibsFluxClosure

open APFOccupant.LocalHalfTurn Seeker.Incidence139

/-- The two horizontal faces are at height three. A vertical strip connects their
    left edge to the pickup at height two. Shared interior links cancel. -/
theorem surface (L : LinksQ) : Ribbon142.contrast L = Rect616.horizontal L 0 2 3 - transverse L := by
  simp [Ribbon142.contrast,Ribbon142.southArm,Ribbon142.northArm,Rect616.horizontal,transverse,
    squareFlux,loopCount,ahead]
  abel

theorem visible (L : LinksQ) : Ribbon142.contrast L ≠ 0 ↔
    Rect616.horizontal L 0 2 3 ≠ transverse L := by rw [surface,sub_ne_zero]

theorem edge (L : LinksQ) (hk : K (Rect616.planeTurns L 3)) (flush : transverse L = 0) :
    Ribbon142.contrast L ≠ 0 ↔ SameLoop (Rect616.planeTurns L 3) (0,2) (1,2) := by
  rw [visible,flush]
  exact Rect616.horizontalIff L 0 2 3 hk

/-- Vanishing transverse sum suffices. This is the exact weaker condition if the
    comparison asks only whether the loop is present. -/
theorem agreesIff (L : LinksQ) (hk : K (Rect616.planeTurns L 3)) :
    (Ribbon142.contrast L ≠ 0 ↔ SameLoop (Rect616.planeTurns L 3) (0,2) (1,2)) ↔
    (Rect616.horizontal L 0 2 3 = 0 → transverse L = 0) ∧
    (Rect616.horizontal L 0 2 3 ≠ 0 → Rect616.horizontal L 0 2 3 ≠ transverse L) := by
  have e : Rect616.horizontal L 0 2 3 ≠ 0 ↔
      SameLoop (Rect616.planeTurns L 3) (0,2) (1,2) := Rect616.horizontalIff L 0 2 3 hk
  rw [visible,← e]
  by_cases hz : Rect616.horizontal L 0 2 3 = 0
  · simp [hz,eq_comm]
  · simp [hz]

end Seeker.RibbonSurface142
