/-
name: APFAuditor_at_one_width_a_question_and_its_rest_have_shares_k_and_one_out_of_k_plus_one_by_repeating_reference_branches_so_shares_come_as_near_to_one_as_asked
title: At one width a question and its rest have shares k and one out of k plus one by repeating reference branches, so shares come as near to one as asked
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 292, checks on the closing theorem and on equal shares, Closet 994fea0da, auditor/292/check, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. menu: for every k, two questions asked together with the shares k/(k+1) and 1/(k+1) on every state.
 2. arbitrary: for every bound above nought some such share is nearer to one than that, and under one.
note: Neither the width nor the floor of one whole eps gives a least share. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFAuditor_AReferenceBranchRepeated
import Theorems.Thm_APFSib_if_numbers_given_to_questions_on_one_family_of_preparations_meet_four_conditions_of_chances_they_are_the_shares_of_whole_bills_and_the_shares_meet_them
import Definitions.Def_APFSib_WhatIsAskedOfNumbersGivenToQuestionsIfTheyAreToBeChances

set_option autoImplicit false

namespace APFAuditor.Near292

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include heps hT in
theorem frac (k r : ℕ) (F : Kept n) :
    share eps T (k+1) 1 (copies n r) F.1 = (r : ℝ) / ((k : ℝ)+1) := by
  have den : paid eps T (reference n 1) F.1 = eps * (outerOf F.1).trace.re := by
    rw [paid_eq eps T hT, reference_num]
    simp
  have ne := (mul_pos heps (outerOf_big F.2)).ne'
  simp only [share, copies, List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, den]
  exact mul_div_mul_right _ _ ne

include heps hT in
theorem menu (k : ℕ) :
    ∃ M : Asked eps T, M.k = 2 ∧ M.N = k+1 ∧ M.L = 1 ∧
      (∀ i : Fin M.k, M.E i = if i.val = 0 then copies n k else copies n 1) ∧
      ∀ F : Kept n, share eps T (k+1) 1 (copies n k) F.1 = (k : ℝ) / ((k : ℝ)+1) ∧
        share eps T (k+1) 1 (copies n 1) F.1 = 1 / ((k : ℝ)+1) := by
  have a : ∀ F : Kept n, ∑ o : Fin 2, share eps T (k+1) 1 (![copies n k, copies n 1] o) F.1 = 1 := by
    intro F
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [frac eps heps T hT, frac eps heps T hT, Nat.cast_one, ← add_div, div_self (by positivity)]
  exact ⟨⟨2, k+1, 1, ![copies n k, copies n 1], by omega, le_rfl, a⟩, rfl,rfl,rfl,by intro i; change Fin 2 at i; fin_cases i <;> rfl,
    fun F => ⟨frac eps heps T hT _ _ F, by rw [frac eps heps T hT, Nat.cast_one]⟩⟩

include heps hT in
theorem arbitrary (δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ F : Kept n, 1 - δ < share eps T (k+1) 1 (copies n k) F.1 ∧
      share eps T (k+1) 1 (copies n k) F.1 < 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / δ)
  have m := (div_lt_iff₀ hδ).mp hk
  refine ⟨k,fun F => ?_⟩
  rw [frac eps heps T hT, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

end APFAuditor.Near292
