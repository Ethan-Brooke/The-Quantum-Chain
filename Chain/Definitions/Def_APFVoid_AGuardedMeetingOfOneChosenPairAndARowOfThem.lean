/-
name: APFVoid_AGuardedMeetingOfOneChosenPairAndARowOfThem
title: A guarded meeting of one chosen pair and a row of them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: contact, guard, tryOne, result, Cut, tape, after. With the wait that goes with the sign.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AQuestionOfTheFourPlacesAskedAtTheEnd
import Definitions.Def_APFVoid_AListOfVisitsToTheFourPairsAndTheFourSettings
import Theorems.Thm_APFVoid_Just_before_the_stop_every_yes_or_no_of_the_four_places_can_still_be_asked_and_the_word_that_stops_and_clears_is_refused_before_the_exchange_and_runs_after_it
import Theorems.Thm_APFVoid_For_runs_that_visit_the_same_pairs_whatever_the_phases_four_settings_with_answers_four_nought_nought_nought_hold_exactly_when_each_pair_was_met_once

set_option autoImplicit false

noncomputable section

namespace Astra.Selected096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open EmissionMultiplicity (W source kept)

open JointReading096 (Family finalRoom)

open JointFlight096 (Slot laps)

open NativeGuard096 (Data data ask output law fee writes)

open Line096 (Line arm waitFor obs time)

open LineWire096 (unpack tab)

open ContactRun096 (shift)

open Crossings096 (payload)

def contact (i : FourChecks096.Site) (t : Line) : Slot :=
  obs (payload (if i.1 then t.b else t.a),payload (if i.2 then t.d else t.c))

def guard (i : FourChecks096.Site) (b : Option Bool) (d : Data) := arm (contact i (unpack d)) == b

def tryOne (i : FourChecks096.Site) (b : Option Bool) : W :=
  ((ask (guard i b) id).append (EmissionMultiplicity.run (waitFor b))).append (UnitTests096.trip 4)

def result (s : Room) (i : FourChecks096.Site) (b : Option Bool) :=
  shift (waitFor b) (output (guard i b) id s)

def Cut (s : Room) (t : Line) (l : List Slot) : Prop :=
  s.1=(finalRoom l).1 ∧ Written096.markedHere s ∧ tab s=t

def tape (t : Line) : FourChecks096.Trace → W
  | [] => .nil _
  | i::is => (tape t is).append (tryOne i (arm (contact i t)))

def after (s : Room) (t : Line) : FourChecks096.Trace → Room
  | [] => s
  | i::is => result (after s t is) i (arm (contact i t))

end Astra.Selected096
