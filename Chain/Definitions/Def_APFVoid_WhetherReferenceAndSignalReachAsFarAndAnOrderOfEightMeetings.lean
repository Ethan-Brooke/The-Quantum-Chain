/-
name: APFVoid_WhetherReferenceAndSignalReachAsFarAndAnOrderOfEightMeetings
title: Whether reference and signal reach as far and an order of eight meetings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: blank, interlaced. Latest first.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheMeetingsOfAHistoryAsMarksSideBySide
import Definitions.Def_APFVoid_RoundsWithWaitsOnTheComparingLoad
import Theorems.Thm_APFVoid_Counting_a_meeting_made_twice_as_made_once_can_hold_of_a_reading_that_carries_every_later_nought_only_for_the_empty_history_though_it_holds_of_parallel_calls
import Theorems.Thm_APFVoid_One_round_with_four_waits_and_two_rounds_have_the_same_reference_at_forty_two_and_signals_at_forty_two_and_thirty_eight_so_one_question_at_four_records_tells_them_apart

set_option autoImplicit false

noncomputable section

namespace Astra.FirstVoid096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open OpenContact096

open FirstRound096 (minimal qualifies)

open VoidCounts096 (bank zeroProfile)

open RoundVoid096 (reversals)

/-- Equality of reference and signal reach, used only as a yes/no reading. -/
def blank (t : Trace) (x y : Family) :=
  sSup (ports t x y true) = sSup (ports t x y false)

/-- Latest position first. Neither an immediate repeat nor an earlier
    simultaneous return of the three reversal answers is required to double. -/
def interlaced : Trace := [a,b,c,b,d,c,d,a]

end Astra.FirstVoid096
