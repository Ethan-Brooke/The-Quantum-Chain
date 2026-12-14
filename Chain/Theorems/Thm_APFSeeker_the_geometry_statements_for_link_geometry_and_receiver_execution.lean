/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_geometry_statements_for_link_geometry_and_receiver_execution
title: Geometry in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Geometry142.lean and its original source and build records.
statement: Establishes geometry results for link geometry and receiver execution, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheGeometryForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Geometry142

open APFOne APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open APFOccupant.OneRound APFOccupant.LocalHalfTurn

open Seeker.Incidence139 Seeker.LocalLoop141

theorem realized (shear : Bool) :
    closure (squareFlux (link shear)) ∧ turned (link shear) = shape shear := by
  refine ⟨Patterns139.closed _, ?_⟩
  ext ⟨x,y⟩
  change squareFlux (Patterns139.links (pattern shear)) 2 (x,y,0) ≠ 0 ↔ _
  rw [Patterns139.prescribed]
  cases shear <;>
    simp [pattern, shape, tubeArray, shearedTiling, and_comm] <;>
    intros <;> decide

theorem top (shear : Bool) :
    K (turned (link shear)) ∧
    (SameLoop (turned (link shear)) (1,2) (0,2) ↔ shear = false) := by
  rw [(realized shear).2]
  cases shear
  · exact ⟨the_tube_array_meets_K _, iff_of_true topEdge.1 rfl⟩
  · exact ⟨the_sheared_tiling_does_not_meet_the_local_condition.1,
      iff_of_false topEdge.2 Bool.noConfusion⟩

end Seeker.Geometry142
