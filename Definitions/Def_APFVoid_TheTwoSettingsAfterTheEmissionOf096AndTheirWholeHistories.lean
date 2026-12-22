/-
name: APFVoid_TheTwoSettingsAfterTheEmissionOf096AndTheirWholeHistories
title: The two settings after the emission of 096, and their whole histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 The imports are replaced as the Seeker directs (354). Definitions are placed apart from theorems, and raised compute limits are
 dropped where they are not needed. No statement is changed.
status: definitions only.
statement: in words.
 1. launch, emission, chart, arm, choose: the start, the field after six ticks, and the two settings.
 2. shown, reset, tested, handoff, prewriter: what each step leaves. 3. settingPath, body, whole, flight: the words.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheWordsOfTrial094AndTheEmissionOf096ThatTheTwoEmissionFilesUse
import Theorems.Thm_APFSeeker_the_094_tap_restores_what_it_reads_two_knocks_of_the_second_ring_run_on_the_original_keys_and_the_096_emission_runs_on_the_original_trial_at_three_epsilon

set_option autoImplicit false

namespace Astra.EmissionChoice096
noncomputable section

open APFPaper1.Continuation APFPaper6 APFOne

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TurnWriter (writer writeServe pairKey)

open APFOne.FieldContinuation (terminal answer)

open TwoWaysGrid (gainPair zeroJ)

open APFOccupant.HeldRing (H3)

open Seeker.Dispatch (Room keys)

open Seeker.Derivation (sameWord flatFinish)

open Seeker.Pair083 (named83 reached83)

open Seeker.Lineage091 (nextSix91 atSix91 move91 sixRuns91 lapRuns91 flightWord91 wholeHome91)

open Seeker.Held094

open Seeker.Choice094 (path94 returnWord94 policy94)

open Seeker.Handoff094 (before94)

open Seeker.Coupling (motion)

open Seeker.Price086 (bill86)

abbrev W := Word Fr gTwo gTwo

def launch := FirstPairRecord.start site false named83

def emission := atSix91 (flatFinish named83)

def chart : Room := (emission.1,chart94 false false)

def arm (late : Bool) : Room := if late then chart else (emission.1,afterKnocks94)

def choose (late : Bool) : W := if late then .nil _ else twoKnocks94

def common : W := (Seeker.Coupling.trial.append nextSix91).append (setWord94 H3 H3)

def settingPath (late : Bool) : W := common.append (choose late)

def shown (late : Bool) := terminal tap94 (arm late)

def reset (late : Bool) := terminal reset94 (shown late)

def tested (late : Bool) := RelativeRead.tested (late,late) (reset late)

def handoff (late : Bool) := if late then move91 (tested late) else tested late

def prewriter (late : Bool) := atSix91 (handoff late)

def body (late : Bool) : W := path94 late

def whole (late : Bool) : W := (settingPath late).append (body late)

def flight (late : Bool) : W := ((settingPath late).append
    (tap94.append (reset94.append (before94 late)))).append nextSix91

end

end Astra.EmissionChoice096
