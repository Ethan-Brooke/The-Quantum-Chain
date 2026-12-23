/-
name: APFVoid_ARunClearedAfterTheFirstMeeting
title: A run cleared after the first meeting
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: hit, slot, short, output, rot. With three neutral flights in the place of the others.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AWordThatHasSpentItsKeysAndStandsAtAListOfFlightsAndFourNeutralFlights
import Theorems.Thm_APFVoid_If_one_family_is_a_member_with_its_reverse_then_skipping_every_meeting_and_waiting_four_flights_leaves_the_very_same_room_and_the_same_paid_futures_as_the_full_run

set_option autoImplicit false

noncomputable section

namespace Astra.OneContact096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open JointReading096 (Family finalRoom measured unit)

open JointFlight096 (Slot route)

open Line096 LineWire096 Crossings096

open CommonLine096 (atCut played advanced)

open ContactRun096 (stepWord moved)

open SameStop096 (coast coasts Ends)

open TwoInputs096 (Phase answer)

/-- Take the very first enabled exchange of 040, then clean up early
    and keep the same four-slot flight reference as the full protocol. -/
def hit (s : Room) := LocalChoice096.now (tab s) .bc

def slot (s : Room) := obs (pair (tab s) .bc)

def short (a b : Family) (n : ℕ) : W :=
  coast (((played a b n).append (stepWord (hit (atCut a b n)))).append HeldRoute096.clean) 3

def output (a b : Family) (n : ℕ) := [none,none,none,slot (atCut a b n)]

def rot (x : Phase) (n : ℕ) := (fun q : Phase => q+1)^[n] x

end Astra.OneContact096
