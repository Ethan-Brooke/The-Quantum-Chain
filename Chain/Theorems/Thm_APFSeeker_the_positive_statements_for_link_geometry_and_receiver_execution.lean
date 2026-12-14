/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_positive_statements_for_link_geometry_and_receiver_execution
title: Positive in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Positive142.lean and its original source and build records.
statement: The positive upper edge already has unmatched flanks about the unturned square immediately below it.
-/
import Definitions.Def_APFSeeker_ThePositiveForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Positive142

open APFOne.TilingUnderH APFOne.TubesInSpace APFOccupant.OneRound

open Seeker.Incidence139 Seeker.Rect616

open Seeker.LocalLoop141 (Plane)

theorem cover : K shape := by
  rintro ⟨x,y⟩
  obtain ⟨⟨u,w⟩,⟨hs,hc⟩,unique⟩ := (APFOccupant.LocalHalfTurn.the_sheared_tiling_does_not_meet_the_local_condition.1) (x-1,y)
  refine ⟨(u+1,w), ⟨?_,?_⟩, ?_⟩
  · change (u+1-1,w) ∈ shearedTiling
    simpa using hs
  · change ((x-1-u=0 ∨ x-1-u=1) ∧ (y-w=0 ∨ y-w=1)) at hc
    change ((x-(u+1)=0 ∨ x-(u+1)=1) ∧ (y-w=0 ∨ y-w=1))
    omega
  · rintro ⟨a,b⟩ ⟨mem,cr⟩
    have shifted : corner (x-1,y) (a-1,b) := by
      change (x-a=0 ∨ x-a=1) ∧ (y-b=0 ∨ y-b=1) at cr
      change (x-1-(a-1)=0 ∨ x-1-(a-1)=1) ∧ (y-b=0 ∨ y-b=1)
      omega
    have e := unique (a-1,b) ⟨mem,shifted⟩
    rw [Prod.mk.injEq] at e ⊢
    omega

theorem sectionShape : planeTurns links 0 = shape := by
  ext ⟨x,y⟩
  change squareFlux (Patterns139.links pattern) 2 (x,y,0) ≠ 0 ↔ (x-1,y) ∈ shearedTiling
  rw [Patterns139.prescribed]
  simp [pattern,Geometry142.pattern,shearedTiling]
  intros
  decide

/-- The positive upper edge already has unmatched flanks about the unturned
    square immediately below it. -/
theorem result : K3 (squareFlux links) ∧ closure (squareFlux links) ∧
    K (planeTurns links 0) ∧ (pattern 0 2 + pattern 0 1 ≠ 0) ∧
    ¬ Flank142.alike (planeTurns links 0) := by
  have hk : K (planeTurns links 0) := sectionShape.symm ▸ cover
  refine ⟨Models142.spatialK pattern hk, Patterns139.closed pattern, hk, by decide +kernel, ?_⟩
  rw [sectionShape]
  have on : ((0,2) : Plane) ∈ shape := by change (2:ℤ)%2=0 ∧ (0-1-2/2:ℤ)%2=0; decide
  have absent : ((0,0) : Plane) ∉ shape := by change ¬((0:ℤ)%2=0 ∧ (0-1-0/2:ℤ)%2=0); decide
  have middle : ((0,1) : Plane) ∉ shape := by change ¬((1:ℤ)%2=0 ∧ (0-1-1/2:ℤ)%2=0); decide
  intro same
  exact absent ((same 0 1 middle).1.mpr on)

end Seeker.Positive142
