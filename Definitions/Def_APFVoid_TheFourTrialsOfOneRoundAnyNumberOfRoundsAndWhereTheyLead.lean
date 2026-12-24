/-
name: APFVoid_TheFourTrialsOfOneRoundAnyNumberOfRoundsAndWhereTheyLead
title: The four trials of one round, any number of rounds, and where they lead
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: block, visits, round, atRound, whereAt. From one live load.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_every_three_key_test_agrees_on_the_named_trial_at_all_flight_lengths
import Definitions.Def_APFVoid_AListOfPairsWithEmptyTurnsAndWhereItsReferenceIsFound
import Theorems.Thm_APFVoid_If_the_answer_is_not_nought_the_three_cancellations_hold_and_the_reference_is_never_found_as_far_as_place_thirty_four_then_each_pair_is_met_just_once

set_option autoImplicit false

noncomputable section

namespace Astra.LiveRounds096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (source W)

open FourChecks096 (a b c d Trace)

open Complete096 (input)

open Selected096 (tape)

open JointReading096 (Family finalRoom)

open Diagonal096 (slots line finished stage)

def block : Trace := [a,b,c,d]

def visits : ℕ → Trace
  | 0 => []
  | n+1 => block ++ visits n

def round (l r : Family) := tape (input l r) block

def atRound (l r : Family) (n : ℕ) := line (visits n) l r

def whereAt (l r : Family) (n : ℕ) := stage (visits n) l r

end Astra.LiveRounds096
