/-
name: APFSib_WhereARecordsPlaceRestsWhileItsLineIsCrossed
title: Where a records place rests while its line is crossed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: placeCrossed. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_A_mover_that_follows_and_a_ring_that_is_set_and_a_records_place_that_reads_come_to_stand_as_what_they_read_says_in_any_order

set_option autoImplicit false

namespace APFSib.AnyOrder

open Filter APFSib.TheMoverDrawn APFBuilder.TheBookDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

/-- where a place comes to rest while its line is crossed -/
def placeCrossed (b κ : Bool) (p q : Out) : Cell := (cellStep b true (ringRest p).seen (ringRest q).seen)^[8] (cellRest b κ p q)

end APFSib.AnyOrder
