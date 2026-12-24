/-
name: APFVoid_AListWithAReadingAndItsOppositePutBeforeItAndAnAnswerToTheInterruptedHistory
title: A list with a reading and its opposite put before it and an answer to the interrupted history
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: pair, answer. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheHistoryOfAListOfReadingsInterruptedOnceBeforeItsLastMember
import Theorems.Thm_APFVoid_For_families_of_one_size_on_held_rings_and_one_number_such_an_answer_is_one_answer_for_every_first_comparison_and_for_every_later_question_that_may_be_asked

set_option autoImplicit false

noncomputable section

namespace Astra.Neutral051

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open Lone096 (Tap Tape add play done val cell)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open JointReading096 (finalRoom)

open LineWire096 (finish)

open LiveRounds096 (three four)

open Local046 (suffix)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal firstLap secondLap)

open TwoWaysGrid (JField tickFirst tickSecond)

open Reopen096 (Live)

open SingleReturn096 (single)

open Sweep096 (back)

open NativeGuard096 (data)

open Flight047 (R S)

open Erase047 (writes)

open Seeker.Cells151 (residual)

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K1OnNRings APFSib.K2Readout APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant

open Pair050 (line row)

open Family051 (experiment made)

variable {n : ℕ} {Y : Type*}

def pair (o : Outs n) (P : List (Outs n)) := o::(fun i => !o i)::P

def answer (w : W) (A : W → Y) (P : List (Outs n)) := A (experiment w P)

end Astra.Neutral051
