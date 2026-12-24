/-
name: APFVoid_WhenThePortOpensAndARivalOrderOfDelays
title: When the port opens and a rival order of delays
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: support, reaches, serves, byLap, swapVacant, rival. The rival gives the empty seat the longest wait.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_RowsOfTwoSettingsLoadedOnOneFlight
import Theorems.Thm_APFVoid_On_096_any_list_of_settings_loaded_one_row_after_another_on_one_flight_is_prepared_for_three_units_and_two_lists_have_the_same_paid_futures_exactly_when_their_laps_agree

set_option autoImplicit false

noncomputable section

namespace Astra.FamilyPort096

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open TicksBeforePair (site)

open TwoWaysGrid (zeroJ)

open LocalKernel096 (atPort)

open UnitSeats096 (Seat)

open FamilyFlight096

open LocalFlights096 (duration chosen)

open EmissionMultiplicity (state source W)

open OccupiedFlight (charge)

open Seeker.Dispatch (keys)

def support (n : ℕ) (F : TwoWaysGrid.JField) :=
  ∀ p q, q.x % 2 ≠ (n:ℤ) % 2 → F p q=zeroJ

def reaches (n : ℕ) := runs LocalDeliver096.pick (state n)

def serves (f : Clock) := ∀ a b : Seat, reaches (2+f a+f b)

def byLap (f : Clock) (m : ℕ) := ∀ a b : Seat, 2+f a+f b≤m

/-- The trial reads the input before any new port. All alternative local schedules
    below use the original detector and the original four-lap merge. -/
def swapVacant (s : Seat) : Seat := ![0,2,1] s

def rival (s : Seat) := duration (swapVacant s)

end Astra.FamilyPort096
