/-
name: APFVoid_TheSixDeliveredValuesFromThreeAndHowManyQuarterTurnTestsPass
title: The six delivered values from three, and how many quarter-turn tests pass
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 start: the first setting. values: the six values from three, with their reverses. isWest, family, linked: which of the two equalities a test is. score: how many pass.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheThirtyTwoKnocksTheSixReadingsAndHowManyCross
import Definitions.Def_APFVoid_TheProductAsAnAdditiveAnswerDifferencesOfListsOfOneLengthAndWhatItIsToTellProductsApart
import Theorems.Thm_APFVoid_a_yes_or_no_of_the_exchange_blind_delivery_that_crosses_on_more_than_twenty_four_of_the_thirty_two_knocks_or_on_five_named_ones_crosses_on_all
import Theorems.Thm_APFVoid_one_additive_whole_number_answer_that_tells_different_products_apart_on_every_two_sums_of_one_length_reads_the_two_turns_alike

set_option autoImplicit false

namespace Astra.NumericalInteractions316

open APFSib.JointSheets Astra.CommonRead316 Astra.Interactions316 Astra.HeldCross316

open Astra.ExchangeMates316 (leftSign rightSign sample)

def start : Setting := (leftSign,rightSign)

def values {G : Type*} [Neg G] (u v w : G) : Fin 6 → G := ![u,-u,v,w,-w,-v]

def isWest (j k : Fin 6) := j == 2 || j == 5 || k == 2 || k == 5

def family (t : Trial) := isWest (vertex t.1) (vertex (move t.2 t.1))

def linked (j k : Fin 6) := (j,k) ∈ ([(2,1),(3,1),(4,0),(5,0),
  (0,2),(0,3),(1,4),(1,5)] : List (Fin 6 × Fin 6))

variable {G : Type*} [AddCommGroup G] (R : JointM →+ G)
    (swap : ∀ A, R A.transpose = R A) (Un : G →+ G) (quarter : ∀ z, Un (Un z) = -z)

def score [DecidableEq G] := (trials.filter (fun t =>
  decide (R (array (move t.2 t.1)) = Un (R (array t.1))))).length

end Astra.NumericalInteractions316
