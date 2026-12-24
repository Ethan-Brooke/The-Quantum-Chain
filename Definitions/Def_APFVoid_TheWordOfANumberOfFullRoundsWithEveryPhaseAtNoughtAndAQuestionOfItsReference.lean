/-
name: APFVoid_TheWordOfANumberOfFullRoundsWithEveryPhaseAtNoughtAndAQuestionOfItsReference
title: The word of a number of full rounds with every phase at nought and a question of its reference
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: endAt, output, ask. And the room it ends in.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhenTwoWordsLeaveTheSamePaidFutures
import Theorems.Thm_APFVoid_Every_run_of_any_number_of_meetings_keeps_the_whole_task_at_three_records_and_at_three_units_no_later_word_at_any_meeting_tells_one_number_of_meetings_from_another

set_option autoImplicit false

noncomputable section

namespace Astra.Reach096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open JointReading096 (finalRoom observations Family)

open JointFlight096 (Slot)

open FourChecks096 (Trace a b c d)

open Diagonal096 (slots finished)

open LiveRounds096 (visits number each three four)

open Width096 (port position)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

def endAt (n : ℕ) := finished (visits n) [0,0] [0,0]

def output (n : ℕ) := finalRoom (slots (visits n) [0,0] [0,0])

def ask (n : ℕ) (q : Bool) : W := .single (probe true (diagonal (n:ℤ)) q)

end Astra.Reach096
