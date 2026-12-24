/-
name: APFVoid_FourCommonKnocksWithTheirResponsesAndTheVisitsThatTheyMake
title: Four common knocks with their responses, and the visits that they make
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: endAt, visits, liveGate. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AResponseToTheBanksAsTheyStandAfterTheCommonKnockAndTheWalkOfSuchResponses
import Definitions.Def_APFVoid_TheEdgesOfTheReferenceAndOfTheSignalAfterAWordAndTheVacanciesInAList
import Theorems.Thm_APFVoid_With_each_response_read_off_the_two_banks_as_they_stand_the_common_knock_on_096_has_one_response_that_is_allowed_at_each_step_and_any_number_of_steps_can_be_run
import Theorems.Thm_APFVoid_Whatever_a_vacancy_advances_two_families_exchanged_on_096_give_one_signed_count_in_every_order_and_the_same_answers_at_three_epsilon_and_at_four_the_edges_tell_it

set_option autoImplicit false

noncomputable section

namespace Astra.Return053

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

open Flight053 (aligned field post)

open Pulse053 (Sensor phase tape walk sample)

open Exchange053 (expand)

open Width053 (ref sig)

open Written096 (markedHere)

def endAt (p : Pair) (f : Sensor) (k : ℕ) :=
  (walk p f k 4).append HeldRoute096.clean

def visits (p : Pair) (f : Sensor) :=
  [sample f (phase p 4),sample f (phase p 3),sample f (phase p 2),sample f (phase p 1)]

/-- Gate 3 on the first bank. It is high on two adjacent phases. -/
def liveGate (p : Pair) := Seeker.Interface149.eight p.1 3

end Astra.Return053
