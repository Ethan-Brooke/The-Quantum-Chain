/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_TheUnitLinkForStripHomogeneity
title: Unit link in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, UnitLink159.lean and its original source and build records.
statement: Evaluate the native one-edge rotation on the unit and read its first complex pair.
-/
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Theorems.Thm_APFOccupant_with_each_link_acting_as_its_number_the_circles_end_needs_no_walking_back_and_on_a_reversing_link_the_mirrored_back_hop_is_not_the_walk_back_of_the_hop_forward

set_option autoImplicit false

namespace Seeker.UnitLink159

open APFOccupant.AnyRings APFOriented

/-- Evaluate the native one-edge rotation on the unit and read its first complex pair. -/
def edgeResponse (k : ZMod 4) : GaussianInt :=
  let q := APFSib.Links.iPow k ⟨1, 0, 0, 0⟩
  ⟨q.r, q.x⟩

end Seeker.UnitLink159
