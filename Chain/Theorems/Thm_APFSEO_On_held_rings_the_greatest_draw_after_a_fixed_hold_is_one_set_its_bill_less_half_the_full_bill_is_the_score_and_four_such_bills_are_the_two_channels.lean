/-
name: APFSEO_On_held_rings_the_greatest_draw_after_a_fixed_hold_is_one_set_its_bill_less_half_the_full_bill_is_the_score_and_four_such_bills_are_the_two_channels
title: On held rings the greatest draw after a fixed hold is one set, its bill less half the full bill is the score, and four such bills are the two channels
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. completed_score, centered_count, probe_values: the score is read from a bill.
 2. calibrate, four_diagonal: the four references score apart, and give the calibrated reading.
note: The reference ring is supplied. An APF SEO side study. It asks for no change of count. The weights are squared sizes, and no chance is read from them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheScoreReadFromABillAndTheFourReferences
import Theorems.Thm_APFSEO_On_two_rings_read_by_sum_and_difference_the_second_rings_quarter_turn_is_a_half_step_of_the_exchange_though_no_hold_taken_twice_exchanges_the_two_phases_themselves
import Definitions.Def_APFSEO_TwoHeldRingsReadByHalfTheirSumAndHalfTheirDifference

set_option autoImplicit false

namespace RingExperiment

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open MobiusStudy TwoRingStudy Complex

/-- No choice of a hold in this test depends on the input state.
    The greatest permitted draw is characterized by the entire menu.
    Its actual bill less half the full bill gives the stated score. -/
theorem completed_score (m : Made) (eps : NNReal) (C : ℕ → NNReal)
    (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g) (hp : 0 < eps) (e : TwoRingStudy.Raw)
    (x : StM m 2) (hx : x.2 = ∅) :
    ∃! S : Finset (Rd 2),
      (∀ R : Finset (Rd 2), CtM m eps C 2 x ⟨2,testWord [toSeat e] R⟩ ↔ R ⊆ S) ∧
      CtM m eps C 2 x ⟨2,testWord [toSeat e] S⟩ ∧
      calibration eps 2 (resource 2 ⟨2,testWord [toSeat e] S⟩) = eps * S.card ∧
      centered eps e (view m x) =
        (calibration eps 2 (resource 2 ⟨2,testWord [toSeat e] S⟩) : ℝ) -
        (calibration eps 2 (resource 2 (whole 2).val) : ℝ) / 2 := by
  obtain ⟨q,_,hq⟩ := every_combination m 2 e
  have eq : view m (q,∅) = e := hq
  have test : Tests [toSeat e] (view m (q,∅)) := by
    rw [eq]
    exact every_reading_has_a_test e
  have h := APFAuditor.Fixed279.completed m eps C hC hp (by decide : 1 ≤ 2)
    [toSeat e] (q,∅) x test hx
  simp only [theScore_eq m eps C hC hp (by decide : 1 ≤ 2),hq] at h
  exact h

theorem centered_count (eps : NNReal) (e p : TwoRingStudy.Raw) :
    centered eps e p = (eps : ℝ) * ((alike e p : ℝ) - 2) := by
  rw [centered,the_score_counts_what_is_read_alike]
  norm_num

theorem probe_values (eps : NNReal) (p : TwoRingStudy.Raw) :
    centered eps same p = (eps : ℝ) * ((phases p 0).re + (phases p 1).re) ∧
    centered eps (cknock same) p = (eps : ℝ) * ((phases p 0).im + (phases p 1).im) ∧
    centered eps TwoRingStudy.opposite p = (eps : ℝ) * ((phases p 0).re - (phases p 1).re) ∧
    centered eps (cknock TwoRingStudy.opposite) p = (eps : ℝ) * ((phases p 0).im - (phases p 1).im) := by
  simp only [centered,score_eq,Fin.sum_univ_two]
  simp [same,TwoRingStudy.opposite,cknock,phases,ph,sub_eq_add_neg]

/-- The same calibration as in the earlier two-ring study now follows from
    the completed comparison of each of the four reference preparations. -/
theorem calibrate (eps : NNReal) (hp : 0 < eps) (o : TwoRingStudy.Raw) :
    channels eps o = readPair o := by
  obtain ⟨a,b,e,f⟩ := probe_values eps o
  have val : centered eps same same = (eps : ℝ) * 2 := by
    rw [(probe_values eps same).1]
    change (eps : ℝ) * ((1 : ℂ).re + (1 : ℂ).re) = (eps : ℝ) * 2
    norm_num
  have denom : (centered eps same same : ℂ) ≠ 0 := by
    have h : 0 < (eps : ℝ) := hp
    have nz : centered eps same same ≠ 0 := by rw [val]; exact (mul_pos h (by norm_num)).ne'
    exact_mod_cast nz
  apply Prod.ext
  · change (⟨_,_⟩ : ℂ) / _ = (phases o 0 + phases o 1) / 2
    apply (div_eq_iff denom).mpr
    rw [a,b,val]
    apply Complex.ext <;> simp <;> ring
  · change (⟨_,_⟩ : ℂ) / _ = (phases o 0 - phases o 1) / 2
    apply (div_eq_iff denom).mpr
    rw [e,f,val]
    apply Complex.ext <;> simp <;> ring

theorem four_diagonal (eps : NNReal) :
    ProbeBound.Separated (fun i j => centered eps (four i) (four j)) ((eps : ℝ) * 2) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [four,centered,score_eq,Fin.sum_univ_two,phases,ph,same,TwoRingStudy.opposite,cknock]

end RingExperiment
