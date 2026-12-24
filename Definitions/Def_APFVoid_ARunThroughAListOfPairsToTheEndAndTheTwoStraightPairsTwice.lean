/-
name: APFVoid_ARunThroughAListOfPairsToTheEndAndTheTwoStraightPairsTwice
title: A run through a list of pairs to the end and the two straight pairs twice
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: slots, stage, line, present, gate, finished, diagonal, score. And the score of such a run.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AGuardedMeetingOfOneChosenPairAndARowOfThem
import Theorems.Thm_APFVoid_Any_one_of_the_four_pairs_can_be_met_by_a_guarded_word_that_runs_only_with_the_right_sign_and_leaves_the_four_places_as_they_were

set_option autoImplicit false

noncomputable section

namespace Astra.Diagonal096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open Once096 (live launch)

open JointReading096 (Family finalRoom measured unit)

open Complete096 (input)

open NativeGuard096 (data)

open LineWire096 (tab)

open TwoInputs096 (Phase answer)

open Selected096 (Cut tape contact)

open PassBy096 (move swap)

open JointFlight096 (Slot)

variable (order : FourChecks096.Trace)

def slots (a b : Family) := order.map fun i => contact i (input a b)

def stage (a b : Family) := Selected096.after (live a b) (input a b) order

def line (a b : Family) := (launch a b).append (tape (input a b) order)

def present (a b : Family) := (line order a b).append (Shield096.run move)

def gate (a b : Family) := Shield096.out move (stage order a b)

def finished (a b : Family) := (present order a b).append LineWire096.finish

def diagonal : FourChecks096.Trace := [(true,true),(true,true),(false,false),(false,false)]

def score (C : NNReal) (x y z w : Phase) := measured C (slots diagonal [x,y] [z,w])

variable (C : NNReal) (ok : 4≤cap C gTwo)

include ok

end Astra.Diagonal096
