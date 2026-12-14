/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_four_faces_statements_for_link_geometry_and_receiver_execution
title: Four faces in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, FourFaces142.lean and its original source and build records.
statement: On spatial K the precise obstruction to reading the top edge with this word is a live vertical face in the ribbon, including fields with no top xy cover.
-/
import Definitions.Def_APFSeeker_TheFourFacesForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Spatial142

open APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace APFOccupant.LocalHalfTurn

open Seeker.Incidence139 Seeker.RibbonSurface142

private theorem sides (L : LinksQ) (hk : K3 (squareFlux L)) :
    transverse L ≠ 0 ↔ sideFaces L := by
  let a := squareFlux L 0 (0,1,2)
  let b := squareFlux L 0 (0,2,2)
  change a+b ≠ 0 ↔ a≠0 ∨ b≠0
  by_cases ha : a=0
  · simp [ha]
  · have hb : b=0 := by
      by_contra hb
      have e := one_square3 _ hk (n:=0) (n':=0) (c:=(0,1,2)) (c':=(0,2,2))
        (v:=(0,2,3)) ha hb (by simp [corner3]) (by simp [corner3])
      exact (by decide : ((0,1,2) : Place) ≠ (0,2,2)) e.2
    simp [ha,hb]

theorem exclusive (L : LinksQ) (hk : K3 (squareFlux L))
    (edge : SameLoop (Rect616.planeTurns L 0) (0,2) (1,2)) : ¬sideFaces L := by
  obtain ⟨s,hot,source,_⟩ := edge
  obtain ⟨h1,h2⟩ := noTransverse L hk ⟨s,hot,source⟩
  simp [sideFaces,h1,h2]

/-- With spatial K alone, the native circuit detects one of four participating
    faces. The top-edge answer and the two vertical alternatives are exclusive. -/
theorem fourFaces (L : LinksQ) (hk : K3 (squareFlux L)) :
    Ribbon142.contrast L ≠ 0 ↔ SameLoop (Rect616.planeTurns L 0) (0,2) (1,2) ∨ sideFaces L := by
  rw [visible]
  by_cases h : Rect616.horizontal L 0 2 3 = 0
  · have no : ¬ SameLoop (Rect616.planeTurns L 0) (0,2) (1,2) := fun e => ((horizontal L hk).mpr e) h
    rw [h, ne_comm, sides L hk]
    simp [no]
  · have yes := (horizontal L hk).mp h
    have flat := not_imp_not.mpr (sides L hk).mp (exclusive L hk yes)
    have zero : transverse L = 0 := not_ne_iff.mp flat
    simp [zero,h,yes]

/-- On spatial K the precise obstruction to reading the top edge with this word
    is a live vertical face in the ribbon, including fields with no top xy cover. -/
theorem faithfulIff (L : LinksQ) (hk : K3 (squareFlux L)) :
    (Ribbon142.contrast L ≠ 0 ↔ SameLoop (Rect616.planeTurns L 0) (0,2) (1,2)) ↔
      ¬sideFaces L := by
  rw [fourFaces L hk]
  constructor
  · intro agree side
    exact exclusive L hk (agree.mp (Or.inr side)) side
  · intro no
    simp [no]

end Seeker.Spatial142
