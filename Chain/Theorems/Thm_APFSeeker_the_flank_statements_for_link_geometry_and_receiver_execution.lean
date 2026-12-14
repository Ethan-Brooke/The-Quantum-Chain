/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_flank_statements_for_link_geometry_and_receiver_execution
title: Flank in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Flank142.lean and its original source and build records.
statement: Establishes flank results for link geometry and receiver execution, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheFlankForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Flank142

open APFOne.TilingUnderH Seeker.EdgePairs141 APFOccupant.LocalHalfTurn

theorem opposite (S : Set Point) : OppositeEdges S ↔ alike S := by
  have localEq (x y : ℤ) :
      ((SameLoop S (x,y) (x+1,y) ↔ SameLoop S (x,y+1) (x+1,y+1)) ∧
       (SameLoop S (x,y) (x,y+1) ↔ SameLoop S (x+1,y) (x+1,y+1))) ↔
      ((x,y) ∉ S →
        ((x,y-1) ∈ S ↔ (x,y+1) ∈ S) ∧ ((x-1,y) ∈ S ↔ (x+1,y) ∈ S)) := by
    simp only [horizontalSource,verticalSource,add_sub_cancel_right]
    tauto
  constructor
  · intro h x y
    exact (localEq x y).mp (h (x,y))
  · intro h ⟨x,y⟩
    exact (localEq x y).mpr (h x y)

theorem tube (S : Set Point) (hk : K S) : (∃ c, S = tubeArray c) ↔ alike S :=
  (tubeIffEdges S hk).trans (opposite S)

end Seeker.Flank142
