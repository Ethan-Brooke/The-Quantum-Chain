/-
name: APFVoid_TheThreeReversalNoughtsAndTheFourth
title: The three reversal noughts and the fourth
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: reversals, check. The fourth on the load of nought and one on either side.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheFourSettingsOfTheComparingLoadAndTheNoughtsAHistoryHasWithEveryLaterRun
import Theorems.Thm_APFVoid_Which_later_runs_of_meetings_bring_the_sign_to_nought_gives_how_often_each_of_the_four_pairs_was_met_and_two_histories_agree_on_it_just_when_one_reorders_the_other

set_option autoImplicit false

noncomputable section

namespace Astra.RoundVoid096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open VoidCounts096 (skew quiet bank)

open OpenContact096

open Rounds096 (test)

open FirstRound096 (minimal qualifies)

def reversals (t : Trace) := test 2 t b=0 ∧ test 2 t c=0 ∧ test 2 t d=0

def check (t : Trace) := quiet a ([a,a]++t)

end Astra.RoundVoid096
