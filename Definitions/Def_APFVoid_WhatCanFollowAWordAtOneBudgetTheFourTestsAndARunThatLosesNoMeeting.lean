/-
name: APFVoid_WhatCanFollowAWordAtOneBudgetTheFourTestsAndARunThatLosesNoMeeting
title: What can follow a word at one budget, the four tests, and a run that loses no meeting
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: future, qualifies, minimal. No number or length is asked.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhenTwoWordsLeaveTheSamePaidFutures
import Theorems.Thm_APFVoid_Every_run_of_any_number_of_meetings_keeps_the_whole_task_at_three_records_and_at_three_units_no_later_word_at_any_meeting_tells_one_number_of_meetings_from_another

set_option autoImplicit false

noncomputable section

namespace Astra.FirstRound096

open APFPaper1.Continuation APFOne

open EmissionMultiplicity (source W)

open Diagonal096 (line finished)

open JointReading096 (Family)

open FourChecks096 (Trace Site a b c d allOnce)

open Rounds096 (test)

open LiveRounds096 (visits three four)

def future (w : W) : WordFrom Fr gTwo → Prop :=
  fun u => InClass 1 gTwo source ⟨u.1,w.append u.2⟩

/-- Four response conditions without any prescribed amplitude, length, or range. -/
def qualifies (t : Trace) := test 2 t a ≠ 0 ∧ test 2 t b=0 ∧ test 2 t c=0 ∧ test 2 t d=0

def minimal (t : Trace) := qualifies t ∧ ∀ s : Trace, s.Sublist t → qualifies s → s=t

end Astra.FirstRound096
