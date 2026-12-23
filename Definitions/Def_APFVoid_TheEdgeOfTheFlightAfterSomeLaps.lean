/-
name: APFVoid_TheEdgeOfTheFlightAfterSomeLaps
title: The edge of the flight after some laps
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 036, two local sign controls on one 096 flight (Closet void/member-local-units-096), 23 December 2026, 13:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: edge. Where nothing has mixed.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_GuardsThatAskOneBankAndTheLapsThatTheyAdd
import Theorems.Thm_APFVoid_On_096_each_bank_by_a_guard_of_its_own_adds_none_or_two_or_four_laps_to_one_flight_and_two_opposite_settings_have_every_paid_future_of_two_empty_ones

set_option autoImplicit false

noncomputable section

namespace Astra.LocalRim096

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open TicksBeforePair (site)

open OccupiedFlight (charge)

open EmissionMultiplicity (W state source kept front point ways imbalance)

open UnitSeats096 (Seat val)

open LocalFlights096 (level chosen)

def edge (n : Nat) (k : ℤ) := front (((state n).1.2 site (point n k)).1)

end Astra.LocalRim096
