/-
name: APFVoid_AWordAfterWhichSomeTwoHistoriesAreStillToldApartAndAReturnOnTheThreePaidKeys
title: A word after which some two histories are still told apart and a return on the three paid keys
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: varies, backPaid. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AStepThatMakesAGridMarkAndAWordThatHasOne
import Theorems.Thm_APFVoid_Once_a_word_writes_on_the_grid_with_the_three_paid_keys_alone_every_finished_history_of_visits_gives_the_same_paid_answers_after_it_at_any_budget

set_option autoImplicit false

noncomputable section

namespace Astra.Reuse047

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

open Erase047 (writes collapse)

open Order047 (edgeOf liveProbe)

open Result047 (base target)

def varies (w : W) := ∃ p q : Tape, point 2 ((done p).append w)≠point 2 ((done q).append w)

def backPaid (t : Trace) := ∃ (w : W) (y : Room),
    Executes step w (finalRoom (slots t single single)) y ∧ charge w ⊆ keys ∧
    point 2 ((finished t single single).append w)=atEnd (base t) ∧ varies w

end Astra.Reuse047
