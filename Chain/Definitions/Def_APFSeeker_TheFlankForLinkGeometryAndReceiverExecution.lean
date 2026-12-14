/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheFlankForLinkGeometryAndReceiverExecution
title: Flank in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Flank142.lean and its original source and build records.
statement: Membership of the two squares across each pair of opposite edges, restricted to an unturned central square.
-/
import Theorems.Thm_APFSeeker_the_edge_pairs_statements_for_original_field_and_joint_readings

set_option autoImplicit false

namespace Seeker.Flank142

open APFOne.TilingUnderH Seeker.EdgePairs141 APFOccupant.LocalHalfTurn

/-- Membership of the two squares across each pair of opposite edges, restricted
to an unturned central square. -/
def alike (S : Set Point) : Prop := ∀ x y : ℤ, (x,y) ∉ S →
  ((x,y-1) ∈ S ↔ (x,y+1) ∈ S) ∧ ((x-1,y) ∈ S ↔ (x+1,y) ∈ S)

end Seeker.Flank142
