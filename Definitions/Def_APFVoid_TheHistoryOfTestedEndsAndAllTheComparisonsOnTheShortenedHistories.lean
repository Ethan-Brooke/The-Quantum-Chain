/-
name: APFVoid_TheHistoryOfTestedEndsAndAllTheComparisonsOnTheShortenedHistories
title: The history of tested ends and all the comparisons on the shortened histories
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 050, which distinctions survive the held family comparison on 096 (Closet void/held-096), 23 December 2026, 19:31. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: onPair, looks. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTableThat096ReadsOffTheEndsOfTestsOnPreparations
import Definitions.Def_APFVoid_AListOfPlannedVisitsShortenedByItsNeighboursAlone
import Theorems.Thm_APFVoid_The_table_that_096_reads_off_the_tested_ends_of_families_is_side_by_side_in_the_tests_and_in_the_preparations_and_with_correct_tests_it_is_the_sum_of_the_separate_bills
import Theorems.Thm_APFVoid_A_planned_history_shortened_by_skipping_vacant_visits_and_dropping_opposite_neighbours_is_the_shortest_with_its_reading_and_such_histories_are_told_apart_by_nothing_else

set_option autoImplicit false

noncomputable section

namespace Astra.Scope050

open APFPaper1.Continuation APFOne

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open Lone096 (Tap Tape cell done play val)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open Reading048 (sync signed cancellation)

open ReturnPass096 (blank)

open EmissionMultiplicity (source W)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open JointReading096 (finalRoom)

open LiveRounds096 (three four)

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open Pair050 (line row width join)

variable {n : ℕ}

open Reduce050 (trim exactProfile)

open KOne050 (table)

variable (eps : ℝ) (T : Outs n → List (Hold n))

def onPair (E P : List (Outs n)) := line (ends T E P)

/-- Complete B01 questions on all delivered comparison words. -/
def looks (P Q : List (Outs n)) :=
  (∀ E C, point C (done (trim (onPair T E P)))=point C (done (trim (onPair T E Q)))) ∧
  (∀ x C, point C (done (trim (Ask050.run T P x)))=
    point C (done (trim (Ask050.run T Q x))))

end Astra.Scope050
