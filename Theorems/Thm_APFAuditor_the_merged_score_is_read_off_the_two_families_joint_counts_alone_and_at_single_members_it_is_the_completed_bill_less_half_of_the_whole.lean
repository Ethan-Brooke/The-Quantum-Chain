/-
name: APFAuditor_the_merged_score_is_read_off_the_two_families_joint_counts_alone_and_at_single_members_it_is_the_completed_bill_less_half_of_the_whole
title: The merged score is read off the two families' joint counts alone, and at single members it is the completed bill less half of the whole
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 279, Closet auditor/279-f9bbf497, 22 December 2026, on MSG builder 613 and record 252; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The score of two sets of net counts, half the cost times the sum of their products over the outputs, meets K1 as Paper 5 asks it on any domain
    that has such counts. Where a merge adds the counts it adds on both sides.
 2. At single readings it is the cost times the score of the readings.
 3. On the rebuilt occupant it is Sib's merged score (row 4123), for every two families and whichever tests are run.
 4. At single members it is the bill of the one greatest admitted draw, less half of the whole bill.
note: The Auditor: this establishes the reading, and not a physical eraser of the members. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheScoreOfTwoSetsOfNetCounts
import Theorems.Thm_APFAuditor_with_the_holds_of_a_test_fixed_before_the_preparation_one_greatest_draw_is_admitted_and_its_bill_is_the_score_less_half_of_the_whole
import Theorems.Thm_APFBuilder_the_installed_sentence_on_families_drawn_side_by_side_allows_one_completed_score_of_them_and_it_meets_K1_as_Paper_5_asks_it_on_every_occupant_of_B06
import Definitions.Def_APFBuilder_TheInstalledSentenceSaidOfAScoreOfFamiliesDrawnSideBySideTheWaysOfAReadingAndTheTallyOfAFamily

set_option autoImplicit false

namespace APFAuditor.Direct279

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

variable {n : ℕ} (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

open APFBuilder.K1Families APFAuditor.Paid278

theorem reduced {D : Type*} (c : ℝ) (hc : 0 < c) (v : D → Rd n → ℤ) :
    K1Holds (fun e p => joint c (v e) (v p)) ∧
    ∀ x y z, v z = v x + v y → ∀ q,
    joint c (v z) (v q) = joint c (v x) (v q) + joint c (v y) (v q) ∧
    joint c (v q) (v z) = joint c (v q) (v x) + joint c (v q) (v y) := by
  refine ⟨paid (fun x i => (v x i : ℝ)) (half_pos hc), ?_⟩
  intro x y z h q
  simp [joint,h,add_mul,mul_add,Finset.sum_add_distrib]

theorem single (c : ℝ) (a b : Outs n) :
    joint c (oriented [a]) (oriented [b]) = c * score (phases a) (phases b) := by
  have h : ∀ i : Rd n, (oriented [a] i : ℝ) * (oriented [b] i : ℝ) =
      2 * (if a i = b i then (1:ℝ) else 0) - 1 := fun i => by
    cases ha : a i <;> cases hb : b i <;> norm_num [oriented,ha,hb]
  rw [the_score_counts_what_is_read_alike]
  simp only [joint, h, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, alike, Finset.card_filter, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, mul_one]
  push_cast
  ring

include hC in
theorem tied (heps : 0 < eps) (hn : 1 ≤ n) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e) :
    mergedScore m eps T = (fun E P : List (Bare m n) =>
      joint eps (oriented (E.map (reads m))) (oriented (P.map (reads m)))) := by
  obtain ⟨sg,_,both,_⟩ := K1_on_the_rebuilt_occupant_run_and_merged m eps C hC heps hn T hT
  let s := fun e p : Bare m n => theScore m eps C hC (APFB01.physicalClass _ e.1) (APFB01.physicalClass _ p.1)
  refine (one_score s).unique ⟨sg, fun L M N => (both L M N).1, fun L M N => (both M N L).2⟩ ⟨?_,?_,?_⟩
  · intro e p
    simp only [List.map_singleton]
    rw [single]
    exact (theScore_eq m eps C hC heps hn e.1 p.1).symm
  · intro E F P
    simp [joint,oriented,add_mul,mul_add,Finset.sum_add_distrib]
  · intro E P Q
    simp [joint,oriented,mul_add,Finset.sum_add_distrib]

include hC in
theorem anchored (heps : 0 < eps) (hn : 1 ≤ n) (l : List (Hold n))
    (e p : Bare m n) (t : Tests l (reads m e)) :
    ∃! S : Finset (Rd n),
      (∀ R : Finset (Rd n), CtM m eps C n p.1 ⟨n, testWord l R⟩ ↔ R ⊆ S) ∧
      CtM m eps C n p.1 ⟨n, testWord l S⟩ ∧
      calibration eps n (resource n ⟨n, testWord l S⟩) = eps * S.card ∧
      joint eps (oriented [reads m e]) (oriented [reads m p]) =
      (calibration eps n (resource n ⟨n, testWord l S⟩) : ℝ) -
        (calibration eps n (resource n (whole n).val) : ℝ) / 2 := by
  have h : joint eps (oriented [reads m e]) (oriented [reads m p]) =
      theScore m eps C hC (APFB01.physicalClass _ e.1) (APFB01.physicalClass _ p.1) :=
    (single eps (reads m e) (reads m p)).trans (theScore_eq m eps C hC heps hn e.1 p.1).symm
  rw [h]
  exact Fixed279.completed m eps C hC heps hn l e.1 p.1 t p.2

end APFAuditor.Direct279
