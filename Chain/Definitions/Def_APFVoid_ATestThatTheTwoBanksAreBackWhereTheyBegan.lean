/-
name: APFVoid_ATestThatTheTwoBanksAreBackWhereTheyBegan
title: A test that the two banks are back where they began
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: test. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FourCommonKnocksWithTheirResponsesAndTheVisitsThatTheyMake
import Theorems.Thm_APFVoid_The_two_banks_on_096_are_first_back_where_they_began_at_the_fourth_common_knock_whatever_a_vacancy_advances_and_four_knocks_with_one_gate_read_give_nought_in_all

set_option autoImplicit false

noncomputable section

namespace Astra.Live053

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

open Pulse053 (phase Sensor walk tape)

open Written096 (markedHere)

open Seeker.Domain089 (context89)

open Seeker.Cells151 (residual)

open Return053 (liveGate endAt loops)

open ReadTurn096 (askFor)

def test (p : Pair) := askFor (fun q => decide (q=p)) true

end Astra.Live053
