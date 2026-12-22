/-
name: APFAuditor_with_the_holds_of_a_test_fixed_before_the_preparation_one_greatest_draw_is_admitted_and_its_bill_is_the_score_less_half_of_the_whole
title: With the holds of a test fixed before the preparation, one greatest draw is admitted, and its bill is the score, less half of the whole
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 279, Closet auditor/279-f9bbf497, 22 December 2026, on MSG builder 613 and record 252; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the rebuilt occupant, at a preparation with no record kept:
 1. The run that does fixed holds and then draws a set of outputs goes through exactly when all of the set reads marked after the holds.
 2. So for a test fixed beforehand there is just one greatest set that can be drawn. It pays epsilon for each output in it, and the score is
    that bill less half of the occupant's whole bill.
 3. One output can still be tested at the end, for epsilon.
 4. Two families can have the same joint counts, every member made from the seat at no cost and with no record, while one draw runs on the first
    member of the one and not on the first member of the other. So an empty book does not show that a member has been lost (record 154).
note: The Auditor: these are alternatives in a continuation profile; no selector and no run of all of them at once is added. Statement 4 reads a retained member, and never the joint counts. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_merging_as_families_side_by_side_with_no_record_of_which_was_which_and_K1_as_Paper_5_asks_it_on_the_merged_score_run_on_the_rebuilt_occupant
import Theorems.Thm_APFBuilder_the_installed_sentence_on_families_drawn_side_by_side_allows_one_completed_score_of_them_and_it_meets_K1_as_Paper_5_asks_it_on_every_occupant_of_B06
import Definitions.Def_APFSib_AFamilyOfReadingsReadThroughItsOrientedMultiplicityAndTheScoreOfTwoFamiliesMerged
import Definitions.Def_APFBuilder_TheInstalledSentenceSaidOfAScoreOfFamiliesDrawnSideBySideTheWaysOfAReadingAndTheTallyOfAFamily

set_option autoImplicit false

namespace APFAuditor.Fixed279

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

variable {n : ℕ} (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

theorem necessary (l : List (Hold n)) (p : List (Rd n)) (x y : StM m n)
    (h : Executes (stepM m) (after l (drawAll p)) x y) :
    ∀ i ∈ p, doneTo l (readAgainst (m.outs n x.1)) i = true := by
  induction l generalizing x with
  | nil =>
    induction p generalizing x with
    | nil => simp
    | cons i p ih =>
      obtain ⟨z, ⟨hz,hi⟩, rest⟩ := h
      subst z
      intro j hj
      rcases List.mem_cons.mp hj with rfl | h'
      · exact hi
      · exact ih _ rest j h'
  | cons a l ih =>
    obtain ⟨z, ⟨hz,_⟩, rest⟩ := h
    subst z
    have e := ih _ rest
    change ∀ i ∈ p, doneTo l (a.act (readAgainst (m.outs n x.1))) i = true
    change ∀ i ∈ p, doneTo l (readAgainst (m.outs n (m.act n (lift a) x.1))) i = true at e
    rw [m.acts, a_lifted_hold_acts_on_the_readings] at e
    exact e

include hC in
theorem exactMenu (l : List (Hold n)) (x : StM m n) (hx : x.2 = ∅) (S : Finset (Rd n)) :
    CtM m eps C n x ⟨n, testWord l S⟩ ↔ S ⊆ marked (doneTo l (readAgainst (m.outs n x.1))) := by
  constructor
  · rintro ⟨⟨y,h⟩,_⟩ i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, necessary m l S.toList x y h i (Finset.mem_toList.mpr hi)⟩
  · intro sub
    obtain ⟨z, _, h2, h3⟩ := holds_run m l x hx
    obtain ⟨y, hy, _⟩ := drawings_run m S.toList z fun i hi => by
      rw [h2]
      exact (Finset.mem_filter.mp (sub (Finset.mem_toList.mp hi))).2
    refine ⟨⟨y,h3 _ y hy⟩, ?_⟩
    rw [bill, testWord_draws]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ bot_le) (hC n)
    have : S.card ≤ 2 * n := (Finset.card_le_univ S).trans (by simp [mul_comm])
    exact_mod_cast this

include hC in
theorem completed (heps : 0 < eps) (hn : 1 ≤ n) (l : List (Hold n)) (e x : StM m n)
    (t : Tests l (readAgainst (m.outs n e.1))) (hx : x.2 = ∅) :
    ∃! S : Finset (Rd n),
      (∀ R : Finset (Rd n), CtM m eps C n x ⟨n, testWord l R⟩ ↔ R ⊆ S) ∧
      CtM m eps C n x ⟨n, testWord l S⟩ ∧
      (calibration eps n (resource n ⟨n, testWord l S⟩)) = eps * S.card ∧
      theScore m eps C hC (APFB01.physicalClass _ e) (APFB01.physicalClass _ x) =
      (calibration eps n (resource n ⟨n, testWord l S⟩) : ℝ) -
        (calibration eps n (resource n (whole n).val) : ℝ) / 2 := by
  let S := marked (doneTo l (readAgainst (m.outs n x.1)))
  have h := exactMenu m eps C hC l x hx
  have a := (h S).mpr (Finset.Subset.refl S)
  exact ⟨S, ⟨h,a,by rw [bill,testWord_draws],
    the_score_is_the_bill_of_one_completed_run m eps C hC heps hn e x l t⟩,
    fun R hr => Finset.Subset.antisymm ((h R).mp hr.2.1) ((hr.1 S).mp a)⟩

include hC in
theorem probe (i : Rd n) (x : Bare m n) :
    (CtM m eps C n x.1 ⟨n, testWord [] {i}⟩ ↔ reads m x i = true) ∧
    calibration eps n (resource n ⟨n, testWord [] {i}⟩) = eps := by
  constructor
  · rw [exactMenu m eps C hC _ x.1 x.2]
    rw [Finset.singleton_subset_iff, marked, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i,h⟩⟩
  · simp [bill,testWord_draws]

include hC in
theorem separate (i : Rd 1) :
    ∃ a b c d : Bare m 1,
      (∀ x ∈ [a,b,c,d], ∃ (l : List (Hold 1)) (y : StM m 1),
        Executes (stepM m) (after l (Word.nil 1)) (seatM m 1) y ∧ y.2 = ∅ ∧
        drawn (after l (Word.nil 1)) = ∅ ∧ calibration eps 1 (resource 1 ⟨1, after l (Word.nil 1)⟩) = 0 ∧
        APFB01.physicalClass (CtM m eps C 1) y = APFB01.physicalClass (CtM m eps C 1) x.1) ∧
      (∀ j, oriented [reads m a,reads m b] j = oriented [reads m c,reads m d] j) ∧
      CtM m eps C 1 a.1 ⟨1,testWord [] {i}⟩ ∧ ¬ CtM m eps C 1 c.1 ⟨1,testWord [] {i}⟩ := by
  let u : Outs 1 := fun _ => true
  let v : Outs 1 := fun j => decide (j ≠ i)
  have all : ∀ o : Outs 1, ∃ x : Bare m 1, reads m x = o := by
    intro o
    obtain ⟨x,_,hx⟩ := every_combination m 1 o
    exact ⟨⟨(x,∅),rfl⟩,hx⟩
  obtain ⟨a,ha⟩ := all u
  obtain ⟨b,hb⟩ := all (fun j => !(u j))
  obtain ⟨c,hc⟩ := all v
  obtain ⟨d,hd⟩ := all (fun j => !(v j))
  refine ⟨a,b,c,d,fun x _ => every_preparation_is_made_from_the_seat m eps C x.1 x.2,?_,?_,?_⟩
  · intro j
    rw [ha,hb,hc,hd,(the_installed_sentence [] [] u j).2,(the_installed_sentence [] [] v j).2]
  · exact (probe m eps C hC i a).1.mpr (by rw [ha])
  · rw [(probe m eps C hC i c).1,hc]
    simp [v]

end APFAuditor.Fixed279
