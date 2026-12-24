/-
name: APFBuilder_The_members_own_scores_added_up_are_the_older_score_of_the_tree_number_for_number_and_K1s_older_condition_on_families_allows_that_score_and_no_other
title: The members own scores added up are the older score of the tree number for number and K1s older condition on families allows that score and no other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Results of Sib and the builder already on the tree, said again with a family scored by its members own scores added up (record 276, Auditor 316; after Sibs trial of 23 December and builder/673), 23 December 2026. No landed file is changed. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 the_older_reading_is_the_members_added_up, the_score_of_runs_is_the_same, K1s_older_condition_allows_the_added_up_score_and_no_other, said_of_one_or_of_all, only_the_net_counts_tell, the_amount_is_the_half.
note: A familys score is its members own scores added up (record 276, a disclosed reading on the fixed fragment). It is the older score, number for number. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_With_a_family_scored_by_its_members_own_scores_added_up_it_is_told_by_its_net_counts_and_the_first_facts_on_scores_shares_and_the_readout_hold_as_they_did
import Definitions.Def_APFBuilder_AFamilysScoreAsItsMembersOwnScoresAddedUpAndWhatTheEndsSayBuiltOnIt
import Theorems.Thm_APFBuilder_the_installed_sentence_on_families_drawn_side_by_side_allows_one_completed_score_of_them_and_it_meets_K1_as_Paper_5_asks_it_on_every_occupant_of_B06

set_option autoImplicit false

namespace APFBuilder.AddedUp

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments APFBuilder.K1Families

variable {n : ℕ} {Q : Type*}

/-- **The members' scores added up are the older score of the tree, number for number.** The older one is read off a family's net counts. -/
theorem the_older_reading_is_the_members_added_up (eps : ℝ) (L : List (Outs n)) : familyReading eps L = membersBills eps L := by
  induction L with
  | nil => simp [familyReading, oriented, membersBills]
  | cons o L ih =>
    rw [← List.singleton_append, APFSib.K1Experiments.families_side_by_side_add, ih, APFSib.K1Experiments.of_one_it_is_the_bill_less_half_the_whole]
    simp [membersBills]

/-- So the score of closed runs is the same number either way. -/
theorem the_score_of_runs_is_the_same (eps : ℝ) (T : Outs n → List (Hold n)) (E : List (Outs n)) (S : List (List (RMove n))) (P : List (Outs n)) :
    runScore eps T E S P = APFSib.K2OnTheOccupant.runScore eps T E S P :=
  (the_older_reading_is_the_members_added_up eps _).symm

/-- **K1's older condition on a score of families allows one score and no other:** the members' scores added up. -/
theorem K1s_older_condition_allows_the_added_up_score_and_no_other (s : Q → Q → ℝ) (S : List Q → List Q → ℝ) :
    ReadsSideBySide s S ↔ S = sumScore s := by
  have hs : ReadsSideBySide s (sumScore s) := ⟨fun e p => by simp [sumScore], fun L L' M => by simp [sumScore], fun L M M' => by simp [sumScore, List.sum_map_add]⟩
  exact ⟨fun h => (one_score s).unique h hs, fun h => h ▸ hs⟩

/-- So a statement said of the added-up score is the same statement said of every score that the older condition allows. -/
theorem said_of_one_or_of_all (s : Q → Q → ℝ) (K : (List Q → List Q → ℝ) → Prop) : K (sumScore s) ↔ ∀ S, ReadsSideBySide s S → K S :=
  ⟨fun h S hS => (K1s_older_condition_allows_the_added_up_score_and_no_other s S).1 hS ▸ h,
    fun h => h _ ((K1s_older_condition_allows_the_added_up_score_and_no_other s _).2 rfl)⟩

/-- **With the members' scores added up, only the net counts tell.** -/
theorem only_the_net_counts_tell (eps : ℝ) (L L' : List (Outs n)) (h : ∀ i, oriented L i = oriented L' i) : membersBills eps L = membersBills eps L' := by
  rw [← the_older_reading_is_the_members_added_up, ← the_older_reading_is_the_members_added_up, familyReading, familyReading]
  simp only [h]

/-- A member beside its reverse, each less a fixed amount `w`, leaves nothing just when `w` is half the whole bill. -/
theorem the_amount_is_the_half (eps w : ℝ) (o : Outs n) :
    ([o, fun i => !o i].map fun o => eps * ((marked o).card : ℝ) - w).sum = 0 ↔ w = eps * (2 * n) / 2 := by
  have h : ((marked o).card : ℝ) + (marked fun i => !o i).card = 2 * n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Rd n))) (p := fun i => o i = true)
    have c : (Finset.univ : Finset (Rd n)).card = 2 * n := by simp [Rd, mul_comm]
    rw [c] at this
    have e : (marked fun i => !o i) = Finset.univ.filter fun i => ¬ o i = true := by ext i; simp [marked]
    rw [e]; unfold marked; exact_mod_cast this
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have k : eps * ((marked o).card : ℝ) - w + (eps * ((marked fun i => !o i).card : ℝ) - w) = eps * (2 * n) - 2 * w := by rw [← h]; ring
  rw [k]
  constructor <;> intro h' <;> linarith

end APFBuilder.AddedUp
