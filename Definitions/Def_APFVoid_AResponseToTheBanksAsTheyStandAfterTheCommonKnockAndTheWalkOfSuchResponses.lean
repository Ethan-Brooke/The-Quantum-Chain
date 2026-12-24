/-
name: APFVoid_AResponseToTheBanksAsTheyStandAfterTheCommonKnockAndTheWalkOfSuchResponses
title: A response to the banks as they stand after the common knock, and the walk of such responses
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Sensor, sample, guard, pulse, phase, tape, walk. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_VisitsWithASetNumberOfNeutralAdvancesForAVacancyOnAFieldTurnedByTheCommonKnock
import Theorems.Thm_APFVoid_On_096_a_visit_with_neutral_advances_for_a_vacancy_can_be_made_after_any_number_of_common_knocks_of_the_field_and_a_list_of_visits_is_delivered_with_no_key_added

set_option autoImplicit false

noncomputable section

namespace Astra.Pulse053

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W kept)

open Divide047 (point)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot laps)

open LiveRounds096 (three four)

open NativeGuard096 (data)

open TwoInputs096 (Phase Pair lamp)

open Banks096 (onBoth held)

open SameStop096 (Ends)

open Flight053 (due post path aligned field)

open ReadTurn096 (phases fromHeld)

open Seeker.Past245 (coupled spinCost)

open OriginalBoth096 (body)

open NativeGuard096 (Data ask law output)

open Written096 (markedHere)

abbrev Sensor := Pair → Bool

def sample (f : Sensor) (p : Pair) : Slot := if f p then some p else none

def guard (f : Sensor) (b : Option Bool) (d : Data) :=
  Line096.arm (sample f (phases d)) == b

/-- First execute the joint knock including its field turn. Then test the
    current two banks. The offered branches use the same test for all k. -/
def pulse (f : Sensor) (k : ℕ) (b : Option Bool) :=
  (coupled.append (ask (guard f b) id)).append (path (due k b))

def phase (p : Pair) (n : ℕ) := onBoth^[n] p

def tape (p : Pair) (f : Sensor) (k : ℕ) : ℕ → List Slot
  | 0 => []
  | n+1 => post k (sample f (phase p (n+1))) ++ tape p f k n

def walk (p : Pair) (f : Sensor) (k : ℕ) : ℕ → W
  | 0 => Banks096.trial p 0
  | n+1 => (walk p f k n).append (pulse f k (Line096.arm (sample f (phase p (n+1)))))

end Astra.Pulse053
