/-
name: APFSib_With_one_outcome_more_for_what_the_sweep_leaves_out_a_complete_list_of_questions_each_as_one_swept_branch_is_a_complete_list_still
title: With one outcome more for what the sweep leaves out a complete list of questions each as one swept branch is a complete list still
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 What the sweep leaves out is one branch, taken as many times as the reference asks.
 Proved here: number_left_out, size_left_out, they_are_complete.
note: Sib 703 and its follow-up, passed by Auditor 340, 341 and 350. The limits are hers. The list of branches, the tag and its turns are supplied. What is equal is the shares, and not the histories or their cost, and no one device is claimed for every menu. The plain merge is right on the prepared pair and can return twice the whole elsewhere, so a question on every state takes the tag at right angles and the sweep, with a reference m times as large, and a complete measurement takes the outcome left over. The record says which branch for a fixed menu, read at the slot set beforehand. The tag is kept only where the pair has no steps but the two members' own: the full drawing has a way round it. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AQuestionAsOneBranchWithTheTagSweptFirstAndWhatTheSweepLeavesOutAsOneOutcomeMore
import Theorems.Thm_APFSib_Merged_branches_can_return_more_than_the_whole_elsewhere_and_with_the_tag_first_swept_they_return_the_whole_at_most_on_every_state_and_on_the_prepared_pair_what_they_did
import Definitions.Def_APFSib_RunsOfTheTagThatKeepOnlyTheWayItStartsAndTheBranchesSweptAndMergedAsOne

set_option autoImplicit false

namespace APFSib.ItsOwnStates.BranchTag

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open scoped ComplexOrder Kronecker

variable {m n c : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)} {eps : ℝ}

variable (b : Both A F C) (hA : ∃ w ∈ holdsIn A, ract w = Complex.I • 1)

theorem number_left_out {a : Seen A} (s : Sweep a) {over : Own C} (ho : ract over.word = (-1 : ℂ) • 1) (L : ℕ) (Q : List (Seen C)) :
    number (after (leftOut b s over L) Q) = ((L : ℝ) : ℂ) • fun p => (m : ℂ) * number Q p - phases a.reads (ringAt.symm p).1 * partOf a (number Q) (ringAt.symm p).2 := by
  have o : ∀ R : List (Seen C), number (after (List.replicate L over) R) = (-(L : ℂ)) • number R := fun R => by
    rw [number_after, show runNum (words (List.replicate L over)) = (-(L : ℂ)) • 1 by
      rw [runNum, words, List.map_replicate, List.map_replicate, List.sum_replicate, ho, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; congr 1; ring, smul_mulVec, one_mulVec]
  have e : after (leftOut b s over L) Q = after (List.replicate (m * L) nothing) Q ++ after (List.replicate L over) (after (s.runs.map (atTag b)) Q) := by
    rw [← after_thenAll, leftOut, after, List.flatMap_append]; rfl
  rw [e, number_app, number_still, o]
  funext p
  obtain ⟨⟨i, r⟩, rfl⟩ := ringAt.surjective p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
  rw [number_swept b s]; push_cast; ring

theorem size_left_out {a : Seen A} (s : Sweep a) {over : Own C} (ho : ract over.word = (-1 : ℂ) • 1) (L : ℕ) (Q : List (Seen C)) :
    size (number (after (leftOut b s over L) Q)) = (L : ℝ) ^ 2 * ((m : ℝ) ^ 2 * size (number Q) - m * size (partOf a (number Q))) := by
  rw [number_left_out b s ho, size_smul, rest_size]

include hA in
/-- **4. The outcomes add up to the whole, on every state that the pair can test** -/
theorem they_are_complete (he : 0 < eps) (hm : 0 < m) (hn : 0 < n) (cl : InClass F) {T : Tests' F} (M : Measurement eps T) (t : Tags A c) (s : Sweep t.start) (h : ∀ o, (M.E o).length ≤ c)
    {over : Own C} (ho : ract over.word = (-1 : ℂ) • 1) (T' : Tests' C) (G : State C) : ∑ o, shareOf eps T' M.N (m * M.L) (outcomes b t s over M.E h M.N M.L o) G.1 = 1 := by
  obtain ⟨k, hk, fam⟩ := a_family_there (A := A) (C := C) hn cl
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have N0 : (0 : ℝ) < M.N := by exact_mod_cast M.hN
  have L0 : (0 : ℝ) < M.L := by exact_mod_cast M.hL
  have own : ∀ P : List (Seen F), ∑ o, ((M.E o).map fun S => size (number (after S P))).sum = M.N * ((M.L : ℝ) ^ 2 * size (number P)) := fun P => by
    by_cases z : number P = 0
    · rw [Finset.sum_eq_zero fun o _ => nothing_from_nought _ z, z, size_zero]; simp
    · rw [Finset.sum_congr rfl fun o _ => on_one_family (T := T) he M.hN M.hL (M.E o) z, ← Finset.sum_mul, M.all ⟨[P], P, by simp, z⟩, one_mul]
  have each : ∀ Q : List (Seen C), ∑ o, size (number (after (asOne b t s (M.E o) (h o)) Q)) + M.N * size (number (after (leftOut b s over M.L) Q)) = M.N * (((m * M.L : ℕ) : ℝ) ^ 2 * size (number Q)) := fun Q => by
    obtain ⟨P, hP⟩ := fam t.start Q
    have x : (k : ℝ) ^ 2 * ∑ o, size (number (after (asOne b t s (M.E o) (h o)) Q)) = (k : ℝ) ^ 2 * (m * (M.N * ((M.L : ℝ) ^ 2 * size (partOf t.start (number Q))))) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun o _ => size_as_one b hA t s (M.E o) (h o) Q P k hP, ← Finset.mul_sum, own, show size (number P) = (k : ℝ) ^ 2 * size (partOf t.start (number Q)) by rw [hP, size_smul]]
      ring
    rw [mul_left_cancel₀ (by positivity) x, size_left_out b s ho]; push_cast; ring
  have pos : (G.1.map fun Q => eps * (((m * M.L : ℕ) : ℝ) ^ 2 * size (number Q))).sum ≠ 0 := by
    refine ne_of_gt ?_
    have nn : ∀ Q : List (Seen C), 0 ≤ eps * (((m * M.L : ℕ) : ℝ) ^ 2 * size (number Q)) := fun Q => by have := size_nonneg (number Q); positivity
    obtain ⟨Q, hQ, h⟩ := G.2
    refine lt_of_lt_of_le ?_ (List.single_le_sum (l := G.1.map fun Q => eps * (((m * M.L : ℕ) : ℝ) ^ 2 * size (number Q))) (fun x hx => by obtain ⟨Q, _, rfl⟩ := List.mem_map.1 hx; exact nn _) _ (List.mem_map_of_mem hQ))
    have := size_pos h
    push_cast; positivity
  rw [Fin.sum_univ_castSucc]
  simp only [outcomes, Fin.snoc_castSucc, Fin.snoc_last, share_by_size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  rw [← Finset.sum_div, ← add_div, div_eq_one_iff_eq (mul_ne_zero N0.ne' pos)]
  generalize G.1 = l
  induction l with
  | nil => simp
  | cons Q l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, mul_add] at ih ⊢
    have := congrArg (eps * ·) (each Q)
    simp only [mul_add, Finset.mul_sum] at this
    linarith

end APFSib.ItsOwnStates.BranchTag
