/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheVerticalForLinkGeometryAndReceiverExecution
title: Vertical in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Vertical142.lean and its original source and build records.
statement: The existing sparse tube field with its axes cyclically permuted.
-/
import Theorems.Thm_APFSeeker_the_four_faces_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Vertical142

open APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace APFOccupant.LocalHalfTurn

open Seeker.Incidence139 APFPaper6.MarkGrid

/-- The existing sparse tube field with its axes cyclically permuted. -/
def links : LinksQ := fun k p =>
  if k = 2 ∧ p.z % 2 = 0 then (((p.y+1)/2 : ℤ) : ZMod 4) else 0

end Seeker.Vertical142
