/-
name: APFVoid_ThreeKindsOfVisitToOneFilledPlaceTheWordTheyAreRunByAndWhatItReads
title: Three kinds of visit to one filled place, the word they are run by, and what it reads
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Tap, Tape, cell, beginWord, add, play, done, val. And the finished run.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARunFollowedByAWholeRunOnTheTurnedPair
import Theorems.Thm_APFVoid_If_the_whole_run_is_made_again_on_the_turned_pair_in_place_of_one_meeting_then_any_number_of_rounds_made_alike_in_both_cancels
import Theorems.Thm_APFVoid_With_the_reference_brought_to_thirty_eight_in_both_one_question_of_the_signal_at_forty_tells_two_rounds_from_one_at_four_records_and_nothing_does_at_three

set_option autoImplicit false

noncomputable section

namespace Astra.Lone096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Reopen096 (Live)

open SingleReturn096 (single turned)

open Sweep096 (back)

open CommonLine096 (spin rise rotate)

open HeldPortGate (applyWire)

inductive Tap | up | down | rest deriving DecidableEq

open Tap

abbrev Tape := List Tap

def cell : Tap → Slot
  | up => some (0,0)
  | down => some (1,1)
  | rest => none

def beginWord := (Once096.launch single single).append Reopen096.flipWord

/-- Each step is a specified word, not an internal selector. The opposite
    use turns the same occupied pair and restores its orientation. -/
def add (w : W) : Tap → W
  | up => w.append (AtStop096.again single single a)
  | rest => w.append (AtStop096.again single single b)
  | down =>
    let u := (w.append (applyWire spin)).append (AtStop096.again turned turned a)
    ((u.append (applyWire spin)).append (applyWire spin)).append (applyWire spin)

def play : Tape → W
  | [] => beginWord
  | i::t => add (play t) i

def done (t : Tape) := (play t).append finish

def val (t : Tape) := measured 2 (t.map cell)

end Astra.Lone096
