/-
name: APFVoid_AnOrderOfTriesThatFitsTwoFamiliesAndAnAdvanceByWhichOneSignedCountIsOneFuture
title: An order of tries that fits two families, and an advance by which one signed count is one future
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: fits, faithful. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheEdgesOfTheReferenceAndOfTheSignalAfterAWordAndTheVacanciesInAList
import Theorems.Thm_APFVoid_Whatever_a_vacancy_advances_two_families_exchanged_on_096_give_one_signed_count_in_every_order_and_the_same_answers_at_three_epsilon_and_at_four_the_edges_tell_it

set_option autoImplicit false

noncomputable section

namespace Astra.Test053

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

open Width053 (ref sig blanks ends sameFour fixed)

open Exchange053 (word expand)

open Line096 (Pass Try)

open Complete096 (input)

open JointReading096 (score)

def fits (a b : Family) (u : List Try) := ∃ e, Pass (input a b) u e

def faithful (k : ℕ) := ∀ (a b c d : Family) (_ : a.length≤2) (_ : b.length≤2)
    (_ : c.length≤2) (_ : d.length≤2) (u v : List Try), fits a b u → fits c d v →
    score a b=score c d → ∀ C, point C (word k a b u)=point C (word k c d v)

end Astra.Test053
