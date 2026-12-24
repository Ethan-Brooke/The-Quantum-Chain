/-
name: APFVoid_TheSignOfARunOfMeetingsOnALoadWhetherItIsNoughtAndTheLaterWord
title: The sign of a run of meetings on a load, whether it is nought, and the later word
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: ports, read, cancels, sign, tail. The later word goes by the load and the further meetings only.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhatCanFollowAWordAtOneBudgetTheFourTestsAndARunThatLosesNoMeeting
import Definitions.Def_APFVoid_TheWordOfANumberOfFullRoundsWithEveryPhaseAtNoughtAndAQuestionOfItsReference
import Theorems.Thm_APFVoid_No_rule_that_goes_by_what_can_follow_at_three_units_can_tell_none_from_one_round_and_among_runs_that_pass_the_four_tests_those_that_lose_no_meeting_met_each_pair_once
import Theorems.Thm_APFVoid_With_every_phase_at_nought_the_reference_is_found_as_far_as_two_and_sixteen_a_round_so_at_four_units_one_question_tells_more_rounds_from_fewer_and_at_three_none_does

set_option autoImplicit false

noncomputable section

namespace Astra.OpenContact096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Complete096 (input)

open Selected096 (tape contact)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

/-- Complete trials on the one loaded launch, keeping the cost of its entire past. -/
def ports (t : Trace) (x y : Family) : RailReading096.Profile := fun way =>
  {n | ∃ s, InClass 2 gTwo source ⟨gTwo,(finished t x y).append
    (.single (probe way (diagonal (if way then (n:ℤ) else -(n:ℤ))) s))⟩}

def read (t : Trace) (x y : Family) := RailReading096.read (ports t x y)

def cancels (t : Trace) (x y : Family) := read t x y=0

def sign (i : Site) (x y : Family) := unit (contact i (input x y))

/-- Lists here are latest contact first. The later trials and the finishing
    operation depend on the load and challenge only. -/
def tail (p : Trace) (x y : Family) : W :=
  (tape (input x y) p).append ((Shield096.run PassBy096.move).append LineWire096.finish)

end Astra.OpenContact096
