/-
name: APFVoid_TheExchangeWordOn096WithASetNumberOfNeutralAdvancesForAVacancy
title: The exchange word on 096 with a set number of neutral advances for a vacancy
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: stepWord, actions, word, expand. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_VisitsWithASetNumberOfNeutralAdvancesForAVacancyOnAFieldTurnedByTheCommonKnock
import Theorems.Thm_APFVoid_On_096_a_visit_with_neutral_advances_for_a_vacancy_can_be_made_after_any_number_of_common_knocks_of_the_field_and_a_list_of_visits_is_delivered_with_no_key_added

set_option autoImplicit false

noncomputable section

namespace Astra.Exchange053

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

open Flight053 (due post path aligned)

open Line096 (Try arm obs pair Pass permits)

open LineWire096 (tab check put finish)

open Complete096 (input)

def stepWord (k : ℕ) (u : Try) : W := (check u).append (path (due k u.2))

def actions (k : ℕ) : List Try → W
  | [] => finish
  | u::us => (stepWord k u).append (actions k us)

def word (k : ℕ) (a b : Family) (us : List Try) :=
  (Once096.launch a b).append (actions k us)

def expand (k : ℕ) (l : List Slot) := l.flatMap (post k)

end Astra.Exchange053
