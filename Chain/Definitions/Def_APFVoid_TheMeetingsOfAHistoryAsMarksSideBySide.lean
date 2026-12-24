/-
name: APFVoid_TheMeetingsOfAHistoryAsMarksSideBySide
title: The meetings of a history as marks side by side
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: form, parallel. Whether any is marked.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheThreeReversalNoughtsAndTheFourth
import Theorems.Thm_APFVoid_The_three_reversal_noughts_and_one_more_asked_after_two_further_meetings_of_the_first_pair_hold_exactly_when_each_pair_was_met_once_and_no_fewer_than_two_do_for_full_loads

set_option autoImplicit false

noncomputable section

namespace Astra.Calling096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open LawsOfForm

open VoidCounts096 (zeroProfile quiet)

open FirstRound096 (qualifies minimal)

/-- Separate, parallel calls to the contact names. No flight is evaluated here. -/
def form (f : Site → Form) : Trace → Form
  | [] => .blank
  | i::t => .beside (f i) (form f t)

def parallel (t : Trace) (f : Site → Form) := value (form f t)

end Astra.Calling096
