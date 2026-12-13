/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_spatial_statements_for_link_geometry_and_receiver_execution
title: Spatial in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Spatial142.lean and its original source and build records.
statement: K3 alone prevents cancellation of the two horizontal faces of this ribbon.
-/
import Definitions.Def_APFSeeker_TheSpatialForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Spatial142

open APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace APFOccupant.LocalHalfTurn

open Seeker.Incidence139 APFPaper6.MarkGrid

/-- Cube closure is an identity for the native link counts. -/
theorem nativeClosure (L : LinksQ) : closure (squareFlux L) := by
  rintro ⟨x,y,z⟩
  simp only [up, squareFlux, APFOne.SibsFluxClosure.loopCount, ahead]
  abel

private theorem sectionEq (L : LinksQ) (hk : K3 (squareFlux L)) :
    Rect616.planeTurns L 3 = Rect616.planeTurns L 0 :=
  the_section_is_the_same_at_every_height _ hk (nativeClosure L) 3

private theorem sumIff (a b : ZMod 4) (one : a ≠ 0 → b ≠ 0 → False) :
    a+b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb,ha]
    · exact (one ha hb).elim

/-- K3 alone prevents cancellation of the two horizontal faces of this ribbon. -/
theorem horizontal (L : LinksQ) (hk : K3 (squareFlux L)) :
    Rect616.horizontal L 0 2 3 ≠ 0 ↔ SameLoop (Rect616.planeTurns L 0) (0,2) (1,2) := by
  rw [← sectionEq L hk, Rect616.horizontalSum]
  change _ ↔ SameLoop _ (0,2) (0+1,2)
  rw [EdgePairs141.horizontalSource]
  apply sumIff
  intro a b
  have eq := one_square3 _ hk (v := (0,2,3)) (n:=2) (n':=2)
    (c:=(0,2,3)) (c':=(0,1,3)) a b (by simp [corner3]) (by simp [corner3])
  exact (by decide : ((0,2,3) : Place) ≠ (0,1,3)) eq.2

theorem noTransverse (L : LinksQ) (hk : K3 (squareFlux L)) (has : covered L) :
    squareFlux L 0 (0,1,2) = 0 ∧ squareFlux L 0 (0,2,2) = 0 := by
  obtain ⟨⟨a,b⟩, hot, place⟩ := has
  have up3 : squareFlux L 2 (a,b,3) ≠ 0 := by
    rw [along2 _ hk (nativeClosure L) a b 0 hot 3]
    exact hot
  have at3 : corner3 (0,2,3) 2 (a,b,3) := ⟨rfl,place⟩
  exact ⟨zero_of_share _ hk up3 at3 (by simp [corner3]) (by decide),
    zero_of_share _ hk up3 at3 (by simp [corner3]) (by decide)⟩

theorem readsEdge (L : LinksQ) (hk : K3 (squareFlux L)) (has : covered L) :
    Ribbon142.contrast L ≠ 0 ↔ SameLoop (Rect616.planeTurns L 0) (0,2) (1,2) := by
  obtain ⟨a,b⟩ := noTransverse L hk has
  rw [RibbonSurface142.visible, RibbonSurface142.transverse, a, b, add_zero]
  exact horizontal L hk

theorem fromSection (L : LinksQ) (hk : K3 (squareFlux L)) (plane : K (Rect616.planeTurns L 0)) :
    Ribbon142.contrast L ≠ 0 ↔ SameLoop (Rect616.planeTurns L 0) (0,2) (1,2) :=
  readsEdge L hk (plane (0,2)).exists

end Seeker.Spatial142
