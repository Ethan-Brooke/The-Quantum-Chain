/-
name: APFVoid_with_the_first_two_stops_given_an_exchange_blind_adding_reading_has_four_k_beside_the_product_at_the_third_and_of_four_headings_one_rival
title: With the first two stops given, an exchange-blind adding reading has four k beside the product at the third, and of four headings one rival
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. threeValues, lastIff: a reading that adds and exchange leaves alone, right at the first two stops, reads at the third the product and four times some whole k, and every k can be had.
 2. palette, labels, allFour: the rival with k = i reads one of the four headings at every setting, and at the third stop it reads as at the first.
 3. lastOfFour: with the four headings, the third is the product's exactly when it is not what it was at the first.
note: The first two values are premises. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheThreeStopsTheFourHeadingsAndTheReadingsThatAreRightAtTheFirstTwo
import Theorems.Thm_APFVoid_the_product_passes_all_thirty_two_quarter_turn_tests_a_control_sixteen_and_the_same_question_is_had_at_all_three_stops_on_one_prepared_word
import Definitions.Def_APFVoid_TheQuarterTurnOfAGaussianWholeNumberTheControlAndTheThreeStops

set_option autoImplicit false

namespace Astra.DutyTrace316

open APFSib.JointSheets Astra.CommonRead316 Astra.HeldCross316

open Astra.ExchangeMates316.Families (product)

open Astra.NumericalInteractions316 (turn)

theorem symmetric (k : GaussianInt) (A : JointM) :
    readWith k A.transpose = readWith k A := by
  have p : product A.transpose = product A := by
    apply Zsqrtd.ext <;> simp [product,productReading,Matrix.transpose_apply,add_comm]
  have q : weight A.transpose = weight A := by simp [weight,Matrix.transpose_apply]; ring
  change product A.transpose + weight A.transpose • k = _
  rw [p,q]; rfl

theorem threeValues (k : GaussianInt) :
    readWith k (array (cut 0)) = headings 0 ∧
    readWith k (array (cut 1)) = headings 1 ∧
    readWith k (array (cut 2)) = headings 2 + (4 : ℤ) • k := by
  have data : product (array (cut 0)) = headings 0 ∧ product (array (cut 1)) = headings 1 ∧
      product (array (cut 2)) = headings 2 ∧ weight (array (cut 0)) = 0 ∧
      weight (array (cut 1)) = 0 ∧ weight (array (cut 2)) = 4 := by decide
  rcases data with ⟨a,b,c,d,e,f⟩
  simp [readWith,a,b,c,d,e,f]

/-- The entire possible last value after the first two calibrations. -/
theorem lastIff (y : GaussianInt) :
    (∃ R : JointM →+ GaussianInt, (∀ A, R A.transpose = R A) ∧
      R (array (cut 0)) = headings 0 ∧ R (array (cut 1)) = headings 1 ∧ R (array (cut 2)) = y) ↔
    ∃ k : GaussianInt, y = headings 2 + (4 : ℤ) • k := by
  constructor
  · rintro ⟨R,swap,h,_,l⟩
    let D := R - product
    have start : D (array (cut 0)) = 0 := by
      change R _ - product _ = 0
      rw [h,show product (array (cut 0)) = headings 0 from by decide, sub_self]
    have sw : D upper.transpose = D upper := by
      change R _ - product _ = R _ - product _
      rw [swap,show product upper.transpose = product upper from by decide]
    have raw : array (cut 2) = array (cut 0) - (2 : ℤ) • (upper + upper.transpose) := by decide
    have d : D (array (cut 2)) = (4 : ℤ) • (-D upper) := by
      rw [raw,map_sub,map_zsmul,map_add,start,sw]
      abel
    refine ⟨-D upper,?_⟩
    change R (array (cut 2)) - product (array (cut 2)) = _ at d
    rw [l,show product (array (cut 2)) = headings 2 from by decide] at d
    rw [← d]; abel
  · rintro ⟨k,rfl⟩
    exact ⟨readWith k,symmetric k,threeValues k⟩

theorem palette : ∀ (alt : Bool) (a : Setting), ∃ h : Fin 4, reader alt (array a) = headings h := by decide

theorem labels : ∀ (alt : Bool) (j : Fin 3), reader alt (array (cut j)) = headings (stopLabel alt j) := by decide

theorem allFour : ∀ (alt : Bool) (h : Fin 4), ∃ a : Setting, reader alt (array a) = headings h := by decide

/-- With the four calibrated outputs, a single nonreturn to the starting value
    is necessary and sufficient for the third stop to be the forward answer. -/
theorem lastOfFour (R : JointM →+ GaussianInt) (sw : ∀ A, R A.transpose = R A)
    (h : R (array (cut 0)) = headings 0) (m : R (array (cut 1)) = headings 1)
    (inRange : ∃ j, R (array (cut 2)) = headings j) :
    R (array (cut 2)) ≠ R (array (cut 0)) ↔ R (array (cut 2)) = headings 2 := by
  obtain ⟨j,hj⟩ := inRange
  obtain ⟨k,eq⟩ := (lastIff (headings j)).mp ⟨R,sw,h,m,hj⟩
  have re := congrArg Astra.ExchangeMates316.Families.realPart eq
  rw [map_add,map_zsmul] at re
  rw [h,hj]
  fin_cases j
  · decide
  · change (-2 : ℤ) = 0 + (4 : ℤ) • k.re at re
    have rem := congrArg (fun z : ℤ => z % 4) re
    norm_num [zsmul_eq_mul,Int.mul_emod] at rem
  · decide
  · change (2 : ℤ) = 0 + (4 : ℤ) • k.re at re
    have rem := congrArg (fun z : ℤ => z % 4) re
    norm_num [zsmul_eq_mul,Int.mul_emod] at rem

end Astra.DutyTrace316
