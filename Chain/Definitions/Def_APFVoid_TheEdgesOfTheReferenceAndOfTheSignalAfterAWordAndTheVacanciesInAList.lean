/-
name: APFVoid_TheEdgesOfTheReferenceAndOfTheSignalAfterAWordAndTheVacanciesInAList
title: The edges of the reference and of the signal after a word, and the vacancies in a list
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: ref, sig, blanks. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheExchangeWordOn096WithASetNumberOfNeutralAdvancesForAVacancy
import Theorems.Thm_APFVoid_With_a_vacancy_taking_any_set_number_of_neutral_advances_the_exchanges_on_096_run_in_the_same_orders_on_the_same_keys_and_with_one_advance_the_word_is_the_first_one

set_option autoImplicit false

noncomputable section

namespace Astra.Width053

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

open Exchange053 (word expand)

open Flight053 (post)

open LevelTrial096 (portsOf)

open Complete096 (input)

open Line096 (Pass Try)

def ref (w : W) := sSup (portsOf w true)

def sig (w : W) := sSup (portsOf w false)

def blanks : List Slot → ℕ
  | [] => 0
  | none::l => 1+blanks l
  | some _::l => blanks l

variable {a b : Family} {us : List Try}

end Astra.Width053
