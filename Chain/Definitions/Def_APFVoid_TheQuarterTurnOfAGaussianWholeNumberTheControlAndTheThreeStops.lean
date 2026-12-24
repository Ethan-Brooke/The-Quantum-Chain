/-
name: APFVoid_TheQuarterTurnOfAGaussianWholeNumberTheControlAndTheThreeStops
title: The quarter turn of a Gaussian whole number, the control, and the three stops
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 turn: the quarter turn. control: the product with a real term that vanishes where either member's signs agree. stops: at once, after the first, after both.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheSixDeliveredValuesFromThreeAndHowManyQuarterTurnTestsPass
import Definitions.Def_APFVoid_TheWireThatReadsAnyTableOfTheSixExchangeBlindReadings
import Theorems.Thm_APFVoid_for_a_reading_that_adds_and_exchange_leaves_alone_the_thirty_two_quarter_turn_tests_are_two_equalities_so_more_than_sixteen_give_all
import Theorems.Thm_APFVoid_any_yes_or_no_of_the_six_exchange_blind_readings_is_one_wire_and_one_question_at_three_epsilon_at_either_delivery_time_on_both_launches

set_option autoImplicit false

namespace Astra.NumericalInteractions316

open APFSib.JointSheets Astra.CommonRead316 Astra.Interactions316 Astra.HeldCross316

open Astra.ExchangeMates316 (oneNumber leftSign rightSign)

open Astra.ExchangeMates316.Families (product)

def turn : GaussianInt →+ GaussianInt where
  toFun z := ⟨-z.im,z.re⟩
  map_zero' := rfl
  map_add' x y := by apply Zsqrtd.ext <;> simp [add_comm]

/-- Adds a symmetric real term, zero whenever either member's two signs agree. -/
def control : JointM →+ GaussianInt where
  toFun A := productReading A + ⟨A 0 0 - A 0 1 - A 1 0 + A 1 1,0⟩
  map_zero' := by apply Zsqrtd.ext <;> simp [productReading]
  map_add' A B := by apply Zsqrtd.ext <;> simp [productReading] <;> ring

open APFOne LawsOfForm APFPaper1.Continuation Seeker.Self232 Seeker.Meet317

open Seeker.Dispatch (Room)

open Astra.SumKeeper316

def stops {T : Type*} (step : Bool → T → T) (t : T) : Fin 3 → T :=
  ![t,step false t,step true (step false t)]

end Astra.NumericalInteractions316
