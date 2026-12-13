/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_models_statements_for_link_geometry_and_receiver_execution
title: Models in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Models142.lean and its original source and build records.
statement: A supplied shear obeys spatial unique incidence and cube closure while the two flanks of an unturned square can differ.
-/
import Theorems.Thm_APFSeeker_the_geometry_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_flank_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_rect_statements_for_original_field_and_joint_readings

set_option autoImplicit false

namespace Seeker.Models142

open APFOne.TilingUnderH APFOne.TubesInSpace APFOccupant.OneRound

open Seeker.Incidence139 Seeker.Patterns139 Seeker.Geometry142

private theorem incidence (A : ℤ → ℤ → ZMod 4) (p : Place) (n : Fin 3) (c : Place) :
    squareFlux (links A) n c ≠ 0 ∧ corner3 p n c ↔
    n = 2 ∧ (c.1,c.2.1) ∈ Rect616.planeTurns (links A) 0 ∧
    corner (p.1,p.2.1) (c.1,c.2.1) ∧ c.2.2 = p.2.2 := by
  fin_cases n <;> simp [prescribed,Rect616.planeTurns,Rect616.xy,corner3,corner,
    eq_comm, and_assoc, and_comm]

theorem spatialK (A : ℤ → ℤ → ZMod 4) (hk : K (Rect616.planeTurns (links A) 0)) :
    K3 (squareFlux (links A)) := by
  intro p
  obtain ⟨s, ⟨hs,hc⟩, unique⟩ := hk (p.1,p.2.1)
  refine ⟨(2,(s.1,s.2,p.2.2)), (incidence _ _ _ _).mpr ⟨rfl,hs,hc,rfl⟩, ?_⟩
  rintro ⟨n,x,y,z⟩ hw
  obtain ⟨rfl, mem, cr, rfl⟩ := (incidence _ _ _ _).mp hw
  simpa using congrArg (fun v : ℤ × ℤ => ((2 : Fin 3),(v.1,v.2,p.2.2)))
    (unique (x,y) ⟨mem,cr⟩)

/-- A supplied shear obeys spatial unique incidence and cube closure while the
two flanks of an unturned square can differ. -/
theorem shear :
    K3 (squareFlux (link true)) ∧ closure (squareFlux (link true)) ∧
    K (Rect616.planeTurns (link true) 0) ∧ ¬ Flank142.alike (Rect616.planeTurns (link true) 0) := by
  have shapeEq : Rect616.planeTurns (link true) 0 = shearedTiling := (realized true).2
  have k : K (Rect616.planeTurns (link true) 0) := (top true).1
  refine ⟨spatialK (pattern true) k, (realized true).1, k,?_⟩
  rw [shapeEq, ← Flank142.opposite]
  exact EdgePairs141.diagonalsDoNotSuffice.2.2

end Seeker.Models142
