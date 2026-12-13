/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheGeneralPickupForLinkGeometryAndReceiverExecution
title: General pickup in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, GeneralPickup142.lean and its original source and build records.
statement: The phase on Y+, Z+, X+, Y+, Z+, X− from the home to the lower side at the pickup.
-/
import Theorems.Thm_APFSeeker_the_pickup_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.GeneralPickup142

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.Links

open APFOne.TicksBeforePair (site)

open Seeker.Native142

open Seeker.Pickup142 (point startRow zeroN)

/-- The phase on Y+, Z+, X+, Y+, Z+, X− from the home to the lower side at the pickup. -/
def ray (L : LinksQ) : ZMod 4 :=
  -L 0 point + (L 2 ⟨1,2,1⟩ + (L 1 ⟨1,1,1⟩ +
  (L 0 ⟨0,1,1⟩ + (L 2 ⟨0,1,0⟩ + L 1 site))))

end Seeker.GeneralPickup142
