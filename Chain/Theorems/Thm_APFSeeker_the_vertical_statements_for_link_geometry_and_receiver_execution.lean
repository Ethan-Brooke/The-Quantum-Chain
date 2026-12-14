/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_vertical_statements_for_link_geometry_and_receiver_execution
title: Vertical in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Vertical142.lean and its original source and build records.
statement: Spatial K and closure hold. The physical ribbon is lit by a vertical face, while the horizontal section has no turned face at either end of the edge.
-/
import Definitions.Def_APFSeeker_TheVerticalForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Vertical142

open APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace APFOccupant.LocalHalfTurn

open Seeker.Incidence139 APFPaper6.MarkGrid

theorem flux (n : Fin 3) (p : Place) : squareFlux links n p =
    if n = 0 ∧ p.2.1%2=0 ∧ p.2.2%2=0 then 1 else 0 := by
  rcases p with ⟨x,y,z⟩
  fin_cases n
  · simpa [squareFlux,links,sparse,APFOne.SibsFluxClosure.loopCount,ahead] using sparseFlux 2 (y,z,x)
  · simp [squareFlux,links,APFOne.SibsFluxClosure.loopCount,ahead]
  · simp [squareFlux,links,APFOne.SibsFluxClosure.loopCount,ahead]

private theorem incident (p : Place) (n : Fin 3) (c : Place) :
    squareFlux links n c ≠ 0 ∧ corner3 p n c ↔
    n = 0 ∧ (c.2.1,c.2.2) ∈ tubeArray (0,0) ∧ corner (p.2.1,p.2.2) (c.2.1,c.2.2) ∧ c.1=p.1 := by
  fin_cases n
  · have nz : (1 : ZMod 4) ≠ 0 := by decide
    by_cases hy : c.2.1%2 = 0 <;> by_cases hz : c.2.2%2 = 0 <;>
      simp [flux, corner3, tubeArray, corner, hy, hz, nz, eq_comm, and_assoc, and_comm] <;> omega
  · simp [flux]
  · simp [flux]

theorem spatialK : K3 (squareFlux links) := by
  intro p
  obtain ⟨s, ⟨hs,hc⟩, unique⟩ := the_tube_array_meets_K (0,0) (p.2.1,p.2.2)
  refine ⟨(0,(p.1,s.1,s.2)), (incident _ _ _).mpr ⟨rfl,hs,hc,rfl⟩, ?_⟩
  rintro ⟨n,x,y,z⟩ hw
  obtain ⟨rfl,mem,cr,rfl⟩ := (incident _ _ _).mp hw
  have yz := unique (y,z) ⟨mem,cr⟩
  simpa using congrArg (fun v : ℤ × ℤ => ((0 : Fin 3),(p.1,v.1,v.2))) yz

/-- Spatial K and closure hold. The physical ribbon is lit by a vertical face,
    while the horizontal section has no turned face at either end of the edge. -/
theorem sideOnly : K3 (squareFlux links) ∧ closure (squareFlux links) ∧
    ¬SameLoop (Rect616.planeTurns links 0) (0,2) (1,2) ∧ Ribbon142.contrast links ≠ 0 := by
  refine ⟨spatialK,Spatial142.nativeClosure _,?_,(Spatial142.fourFaces _ spatialK).mpr (Or.inr ?_)⟩
  · rintro ⟨⟨x,y⟩,h,_,_⟩
    change squareFlux links 2 (x,y,0) ≠ 0 at h
    simp [flux] at h
  · exact Or.inr (by decide +kernel)

end Seeker.Vertical142
