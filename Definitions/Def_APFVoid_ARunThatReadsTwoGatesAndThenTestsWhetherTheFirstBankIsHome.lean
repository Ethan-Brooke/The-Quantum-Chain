/-
name: APFVoid_ARunThatReadsTwoGatesAndThenTestsWhetherTheFirstBankIsHome
title: A run that reads two gates and then tests whether the first bank is home
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: sensor, home, halt, trial. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ATestThatTheTwoBanksAreBackWhereTheyBegan
import Theorems.Thm_APFVoid_No_one_word_on_096_gives_two_loads_of_opposite_sign_their_two_counts_while_of_the_responses_offered_at_each_common_knock_just_one_can_be_run
import Theorems.Thm_APFVoid_The_full_answers_at_three_epsilon_on_096_first_come_back_at_the_fourth_common_knock_whatever_a_vacancy_advances_and_at_four_epsilon_two_advances_are_told_apart

set_option autoImplicit false

noncomputable section

namespace Astra.AtHome053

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

open Pulse053 (phase walk tape)

open ReadTurn096 (askFor)

open Return053 (visits)

open Width053 (ref sig blanks)

open Seeker.Interface149 (eight)

open Written096 (markedHere)

/-- Same sensor on the actual held banks. This comparison takes three
    existing gate values. No count or presentation label enters it. -/
def sensor (p : Pair) := eight p.1 3 && (!(eight p.1 7) || eight p.2 7)

def home (p : Pair) := decide (p.1=0)

def halt := askFor home true

def trial (y : Phase) (k : ℕ) :=
  ((walk (0,y) sensor k 4).append halt).append HeldRoute096.clean

end Astra.AtHome053
