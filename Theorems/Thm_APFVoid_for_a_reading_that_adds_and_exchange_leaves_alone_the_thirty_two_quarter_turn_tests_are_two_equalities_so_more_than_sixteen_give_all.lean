/-
name: APFVoid_for_a_reading_that_adds_and_exchange_leaves_alone_the_thirty_two_quarter_turn_tests_are_two_equalities_so_more_than_sixteen_give_all
title: For a reading that adds and exchange leaves alone, the thirty-two quarter-turn tests are two equalities, so more than sixteen give all
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. twoComparisons, exactCount: given a change whose square is the reverse, each of the thirty-two tests is one of two equalities of delivered values, and each comes sixteen times.
 2. majority: more than sixteen give all thirty-two and one shared turn on every array.
 3. switchTest: a knock of the one and then of the other, on one pair of two alike, tests both.
note: That the quarter turn shows on more than sixteen is a premise. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheSixDeliveredValuesFromThreeAndHowManyQuarterTurnTestsPass
import Theorems.Thm_APFVoid_a_yes_or_no_of_the_exchange_blind_delivery_that_crosses_on_more_than_twenty_four_of_the_thirty_two_knocks_or_on_five_named_ones_crosses_on_all
import Theorems.Thm_APFVoid_one_additive_whole_number_answer_that_tells_different_products_apart_on_every_two_sums_of_one_length_reads_the_two_turns_alike
import Definitions.Def_APFVoid_TheThirtyTwoKnocksTheSixReadingsAndHowManyCross
import Definitions.Def_APFVoid_TheProductAsAnAdditiveAnswerDifferencesOfListsOfOneLengthAndWhatItIsToTellProductsApart

set_option autoImplicit false

namespace Astra.NumericalInteractions316

open APFSib.JointSheets Astra.CommonRead316 Astra.Interactions316 Astra.HeldCross316

open Astra.ExchangeMates316 (leftSign rightSign sample)

private theorem native : ∀ a : Setting,
    let z := values (array start) (array west) (array east) (vertex a)
    array a = z ∨ array a = z.transpose := by decide

private theorem links : ∀ t : Trial, linked (vertex t.1) (vertex (move t.2 t.1)) := by
  unfold linked
  decide

variable {G : Type*} [AddCommGroup G] (R : JointM →+ G)
    (swap : ∀ A, R A.transpose = R A) (Un : G →+ G) (quarter : ∀ z, Un (Un z) = -z)

include swap in
private theorem observed (a : Setting) :
    R (array a) = values (R (array start)) (R (array west)) (R (array east)) (vertex a) := by
  let z := values (array start) (array west) (array east) (vertex a)
  have e : R (array a) = R z := by
    rcases native a with h|h
    · exact congrArg R h
    · exact (congrArg R h).trans (swap z)
  refine e.trans ?_
  unfold z
  generalize vertex a = j
  fin_cases j <;> simp [values]

include quarter in
private theorem families (u v w : G) (j k : Fin 6) (h : linked j k) :
    (values u v w k = Un (values u v w j)) ↔
      (if isWest j k then v = Un u else w = Un u) := by
  have back (a b : G) : -a = Un b ↔ b = Un a := by
    constructor
    · intro e
      have eq := congrArg Un e
      rw [map_neg,quarter] at eq
      exact (neg_inj.mp eq).symm
    · rintro rfl
      exact (quarter _).symm
  have reverse (a b : G) : a = -Un b ↔ b = Un a := by
    rw [← back a b]
    constructor <;> intro e <;> simpa using congrArg Neg.neg e
  fin_cases j <;> fin_cases k <;>
    simp_all [linked,isWest,values]

include swap quarter in
/-- Every numerical comparison is literally one of two equalities on delivered
    values. Each equality occurs on sixteen of the thirty-two distinct trials. -/
theorem twoComparisons (t : Trial) :
    (R (array (move t.2 t.1)) = Un (R (array t.1))) ↔
    (if family t then R (array west) = Un (R (array start)) else R (array east) = Un (R (array start))) := by
  rw [observed R swap (move t.2 t.1),observed R swap t.1]
  exact families Un quarter _ _ _ _ _ (links t)

include swap quarter in
theorem exactCount [DecidableEq G] :
    score R Un = (if R (array west) = Un (R (array start)) then 16 else 0) +
      (if R (array east) = Un (R (array start)) then 16 else 0) := by
  have pred : (fun t : Trial => decide (R (array (move t.2 t.1)) = Un (R (array t.1)))) =
      (fun t : Trial => if family t then decide (R (array west) = Un (R (array start)))
        else decide (R (array east) = Un (R (array start)))) := by
    funext t
    have e := twoComparisons R swap Un quarter t
    cases q : family t <;> simp only [q,Bool.false_eq_true,if_true,if_false] at e ⊢ <;>
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using e)
  unfold score
  rw [pred]
  by_cases l : R (array west) = Un (R (array start)) <;>
    by_cases r : R (array east) = Un (R (array start)) <;> simp only [l,r,decide_true,decide_false,
      if_true,if_false] <;> decide

include swap quarter in
theorem majority [DecidableEq G] (double : ∀ z : G, z+z=0 → z=0) (many : 16 < score R Un) :
    score R Un = 32 ∧ ∀ A, R (knockSecond A) = R (knockFirst A) := by
  have total := exactCount R swap Un quarter
  by_cases l : R (array west) = Un (R (array start)) <;>
    by_cases r : R (array east) = Un (R (array start)) <;> simp only [l,r,if_true,if_false] at total
  · refine ⟨total,(Astra.ExchangeMates316.sampleTest R double swap).mp ?_⟩
    have actual : array east = knockFirst sample ∧ array west = knockFirst sample.transpose := by decide
    rw [← actual.1,← actual.2]
    exact r.trans l.symm
  all_goals omega

include swap quarter in
/-- A then B on the 11/11 preparation covers both numerical comparisons.
    A complete quarter-turn trace on these two steps certifies the full deck. -/
theorem switchTest [DecidableEq G] :
    (R (array (move false west)) = Un (R (array west)) ∧
      R (array (move true (move false west))) = Un (R (array (move false west)))) ↔ score R Un = 32 := by
  have first := twoComparisons R swap Un quarter (west,false)
  have next := twoComparisons R swap Un quarter (move false west,true)
  have tags : family (west,false) = true ∧ family (move false west,true) = false := by decide
  simp only [tags.1,if_true] at first
  simp only [tags.2,Bool.false_eq_true,if_false] at next
  have total := exactCount R swap Un quarter
  change (R (array (move false west)) = Un (R (array west)) ↔ _) at first
  change (R (array (move true (move false west))) = Un (R (array (move false west))) ↔ _) at next
  rw [first,next,total]
  by_cases l : R (array west) = Un (R (array start)) <;>
    by_cases r : R (array east) = Un (R (array start)) <;> simp [l,r]

end Astra.NumericalInteractions316
