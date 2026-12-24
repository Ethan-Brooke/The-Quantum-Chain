/-
name: APFVoid_AHistoryWithVacantVisitsAddedAndAWordThatBringsOneHistoryToAnotherSoDelayed
title: A history with vacant visits added and a word that brings one history to another so delayed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 048, the returns already on 096 (Closet void/return-096), 23 December 2026, 18:51. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: later, goes, restore. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheLapsOfOneVacantVisitAndTheLapsThatAnswerTheTwoMoreOfTheSignal
import Theorems.Thm_APFVoid_After_two_more_laps_of_the_signal_a_further_four_of_the_reference_and_two_of_the_signal_give_the_very_room_that_one_vacant_visit_more_would_have_given

set_option autoImplicit false

noncomputable section

namespace Astra.Later048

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

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open Lone096 (play)

open Local046 (suffix)

open APFB01 (physicalClass PhysicalState)

open Divide047 (point atEnd equal)

open Balance046 (form shown bound)

open Reach047 (can cone back along inverse reflect width)

open APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open TwoWaysGrid (JField zeroJ)

open RouteRim096 (Rim level contrast diagonal)

open Flight047 (R S onward height)

open TwoRouteCounts096 (room probe field)

open RoundVoid096 (reversals check)

open SingleReturn096 (single)

open Order047 (free iffOnward)

open Flight047 (flight coordinates)

open Result047 (target base)

open Keep047 (moved)

open Reuse047 (varies)

open Moving048 (answerBack waitOne)

open Strict047 (one two twice)

open LevelTrial096 (portsOf edges)

def later (k : ℕ) (p : Tape) := List.replicate k rest ++ p

def goes (p q : Tape) := ∃ (w : W) (y : Room), Executes step w (finalRoom (p.map cell)) y ∧
    charge w ⊆ keys ∧ point 2 ((done p).append w)=atEnd q ∧ varies w

def restore (k : ℕ) (t : Trace) := ∃ (w : W) (y : Room),
  Executes step w (finalRoom (slots t single single)) y ∧ charge w ⊆ keys ∧
  point 2 ((finished t single single).append w)=atEnd (later k (base t)) ∧ varies w

end Astra.Later048
