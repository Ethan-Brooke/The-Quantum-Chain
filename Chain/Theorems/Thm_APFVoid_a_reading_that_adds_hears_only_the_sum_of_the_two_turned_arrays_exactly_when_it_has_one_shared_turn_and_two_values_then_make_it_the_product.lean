/-
name: APFVoid_a_reading_that_adds_hears_only_the_sum_of_the_two_turned_arrays_exactly_when_it_has_one_shared_turn_and_two_values_then_make_it_the_product
title: A reading that adds hears only the sum of the two turned arrays exactly when it has one shared turn, and two values then make it the product
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. sumOnlyIff: where only nought doubles to nought, a reading that adds is the same wherever that sum is the same, on the sixteen settings, exactly when a turn of either is the same on every array.
 2. calibrated: with the values of the first two stops it is then the product on every array.
note: That it hears only the sum is a premise. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_one_fixed_question_across_the_two_rings_runs_only_at_the_third_stop_and_a_four_heading_reading_keeps_its_answer_exactly_with_the_shared_turn
import Definitions.Def_APFVoid_AQuestionAcrossTheTwoRingsAndTheWireThatAsksIt

set_option autoImplicit false

namespace Astra.SumOnly316

open APFSib.JointSheets Seeker.Keep233

open Astra.CommonRead316 Astra.DutyTrace316

open Astra.ExchangeMates316.Families (product realPart imagPart)

open Astra.SumCommon316 (sum representative sectionReading)

/-- Same numerical sum on the sixteen actual sign preparations is sufficient.
    No exchange invariance, four-heading range or calibration is assumed. -/
theorem sumOnlyIff {G : Type*} [AddCommGroup G] (R : JointM →+ G)
    (double : ∀ z : G, z+z=0 → z=0) :
    (∀ a b : Setting, sum true (array a) = sum true (array b) → R (array a) = R (array b)) ↔
    ∀ A, R (knockSecond A) = R (knockFirst A) := by
  constructor
  · intro heard
    have equal : ∀ a : Setting,
        sum true (array (move true a)) = sum true (array (move false a)) := by decide
    have diff : ∀ a : Setting,
        array (move true a) - array (move false a) = Cancel316.offerDiff a.1 a.2 := by decide
    have check (u v : Signs) : R (Cancel316.offerDiff u v) = 0 := by
      rw [← diff (u,v),map_sub,heard _ _ (equal _),sub_self]
    exact (Cancel316.twoChecks R double).mp ⟨check _ _,check _ _⟩
  · intro share a b same
    have h := (SumCommon316.mixedIff _ _).mp same
    have z : productReading (array a - array b) = 0 := by
      change product (array a - array b) = 0
      rw [map_sub]; exact sub_eq_zero.mpr h
    obtain ⟨A,eq⟩ := (Cancel316.residualRange _).mpr z
    apply sub_eq_zero.mp
    rw [← map_sub,← eq]
    change R (knockSecond A - knockFirst A) = 0
    rw [map_sub,share,sub_self]

/-- The two calibrated readings fix all integer coordinates once the
    preceding mixed-sum equality test has passed. -/
theorem calibrated (R : JointM →+ GaussianInt)
    (heard : ∀ a b : Setting, sum true (array a) = sum true (array b) → R (array a) = R (array b))
    (start : R (array (cut 0)) = headings 0) (mid : R (array (cut 1)) = headings 1) :
    ∀ A, R A = productReading A := by
  have cancel (z : GaussianInt) (e : z+z=0) : z=0 := by
    have h := congrArg Zsqrtd.re e
    have k := congrArg Zsqrtd.im e
    apply Zsqrtd.ext <;> simp at h k ⊢ <;> omega
  have share := (sumOnlyIff R cancel).mp heard
  let D := R-product
  have kill (B : JointM) (zero : product B = 0) : D B = 0 := by
    obtain ⟨A,e⟩ := (Cancel316.residualRange B).mpr zero
    change R B - product B = 0
    rw [zero,sub_zero,← e]
    change R (knockSecond A - knockFirst A) = 0
    rw [map_sub,share,sub_self]
  have p0 : product (array (cut 0)) = headings 0 := by decide
  have p1 : product (array (cut 1)) = headings 1 := by decide
  have dz (j : Fin 3) (h : R (array (cut j)) = product (array (cut j))) : D (array (cut j)) = 0 :=
    sub_eq_zero.mpr h
  intro A
  let z := product A
  let B := (A+A) - z.im • array (cut 0) + z.re • array (cut 1)
  have zero : product B = 0 := by
    change product ((A+A) - z.im • array (cut 0) + z.re • array (cut 1)) = 0
    rw [map_add,map_sub,map_add,map_zsmul,map_zsmul,p0,p1]
    change z+z - z.im • (⟨0,2⟩ : GaussianInt) + z.re • (⟨-2,0⟩ : GaussianInt) = 0
    apply Zsqrtd.ext
    · change realPart (z+z - z.im • _ + z.re • _) = 0
      simp only [map_add,map_sub,map_zsmul]
      change z.re+z.re-z.im*0+z.re*(-2)=0
      ring
    · change imagPart (z+z - z.im • _ + z.re • _) = 0
      simp only [map_add,map_sub,map_zsmul]
      change z.im+z.im-z.im*2+z.re*0=0
      ring
  have h := kill B zero
  change D ((A+A) - z.im • array (cut 0) + z.re • array (cut 1)) = 0 at h
  simp only [map_add,map_sub,map_zsmul,dz 0 (start.trans p0.symm),dz 1 (mid.trans p1.symm),
    zsmul_zero,sub_zero,add_zero] at h
  exact sub_eq_zero.mp (cancel _ h)

end Astra.SumOnly316
