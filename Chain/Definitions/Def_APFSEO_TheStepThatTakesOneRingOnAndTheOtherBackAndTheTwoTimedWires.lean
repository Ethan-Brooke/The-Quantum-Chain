/-
name: APFSEO_TheStepThatTakesOneRingOnAndTheOtherBackAndTheTwoTimedWires
title: The step that takes one ring on and the other back and the two timed wires
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: mixed, times, effect, trialWire, Timed. The two wires differ in the second ring's timing alone.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AWireForEachListOfWaitingTimesOnEachOfTwoRings
import Theorems.Thm_APFSEO_Any_two_lists_of_waiting_times_are_run_on_the_two_rings_of_the_original_pair_by_one_fixed_wire_each_ring_as_it_would_go_alone

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open ServedStudy RawRotation

open APFPaper5.K1.SideAndRing (knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (ReEnters)

def mixed (o : PairState) := advance (RingExperiment.turn.act (RingExperiment.turn.act o))

/-- The two values of back choose matched schedules. The leading bank is
    unchanged between trials. The ending condition is the original paid one. -/
def times (back : Bool) := if back then reverseTiming else straight

def effect (back : Bool) := if back then mixed else advance

def trialWire (back : Bool) := gate (parallelRead straight (times back))

def Timed (C : NNReal) (hr : Respects C) (x s : Room) (w : Local) (back : Bool) : Prop :=
  let f := trialWire back
  Executes step (wireAt f) s (runAt f s) ∧ charge (wireAt f) = ∅ ∧
  paid C hr x (w.append (wireAt f)) (runAt f s) ∧
  raw (runAt f s).2 = effect back (raw s.2)

end OwnMotion
