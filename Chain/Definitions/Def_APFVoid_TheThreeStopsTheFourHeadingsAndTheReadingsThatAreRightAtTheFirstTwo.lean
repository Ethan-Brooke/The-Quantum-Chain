/-
name: APFVoid_TheThreeStopsTheFourHeadingsAndTheReadingsThatAreRightAtTheFirstTwo
title: The three stops, the four headings, and the readings that are right at the first two
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 cut: the settings at the three stops. headings: 2i, -2, -2i, 2. weight, readWith: the product and k times one more whole number. upper: a unit array. reader, stopLabel: the product and its rival, and what each shows.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheQuarterTurnOfAGaussianWholeNumberTheControlAndTheThreeStops
import Theorems.Thm_APFVoid_the_product_passes_all_thirty_two_quarter_turn_tests_a_control_sixteen_and_the_same_question_is_had_at_all_three_stops_on_one_prepared_word

set_option autoImplicit false

namespace Astra.DutyTrace316

open APFSib.JointSheets Astra.CommonRead316 Astra.HeldCross316

open Astra.ExchangeMates316.Families (product)

open Astra.NumericalInteractions316 (turn)

def cut : Fin 3 → Setting := ![west, move false west, move true (move false west)]

def headings : Fin 4 → GaussianInt := ![⟨0,2⟩,⟨-2,0⟩,⟨0,-2⟩,⟨2,0⟩]

def weight : JointM →+ ℤ where
  toFun A := A 0 0 - A 0 1 - A 1 0 + A 1 1
  map_zero' := by simp
  map_add' A B := by simp; ring

def readWith (k : GaussianInt) : JointM →+ GaussianInt where
  toFun A := product A + weight A • k
  map_zero' := by simp
  map_add' A B := by simp only [map_add, add_zsmul]; abel

def upper : JointM := fun i j => if i = 0 ∧ j = 1 then 1 else 0

def reader (alt : Bool) := readWith (if alt then ⟨0,1⟩ else 0)

def stopLabel (alt : Bool) (j : Fin 3) : Fin 4 := ![0,1,if alt then 0 else 2] j

end Astra.DutyTrace316
