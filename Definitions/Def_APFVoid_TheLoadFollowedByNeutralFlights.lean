/-
name: APFVoid_TheLoadFollowedByNeutralFlights
title: The load followed by neutral flights
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: drift, path, point. And the room it stands in.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTwoListedMarksReadMarkedAndTheTwoAddressesOfTheList
import Theorems.Thm_APFVoid_After_the_loading_run_both_listed_marks_read_marked_and_the_usual_clearing_pays_for_just_those_two_so_clearing_after_the_run_adds_nothing_to_its_three_units

set_option autoImplicit false

noncomputable section

namespace Astra.Intact096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open TwoRouteCounts096 (advance)

open EmissionMultiplicity (W source kept)

open Once096 (live launch)

open JointReading096 (Family finalRoom grid)

open JointFlight096 (Slot leg)

open LineWire096 (tab)

open ContactRun096 (shift)

def drift (s : Room) : ℕ → Room
  | 0 => s
  | n+1 => shift 4 (drift s n)

def path (a b : Family) (n : ℕ) := SameStop096.coast (launch a b) n

def point (a b : Family) (n : ℕ) := drift (live a b) n

end Astra.Intact096
