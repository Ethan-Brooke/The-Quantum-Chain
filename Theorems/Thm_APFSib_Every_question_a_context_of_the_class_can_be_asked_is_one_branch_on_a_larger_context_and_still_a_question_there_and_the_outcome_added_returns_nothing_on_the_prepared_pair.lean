/-
name: APFSib_Every_question_a_context_of_the_class_can_be_asked_is_one_branch_on_a_larger_context_and_still_a_question_there_and_the_outcome_added_returns_nothing_on_the_prepared_pair
title: Every question a context of the class can be asked is one branch on a larger context and still a question there and the outcome added returns nothing on the prepared pair
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The larger context has the context and a tag for its two members, and is itself in the class. Its reference is as many times as large as the tag has rings.
 Proved here: the_last_returns_nothing, a_half_turn, it_has_every_hold, it_is_in_the_class, every_question_is_one_branch.
note: Sib 703 and its follow-up, passed by Auditor 340, 341 and 350. The limits are hers. The list of branches, the tag and its turns are supplied. What is equal is the shares, and not the histories or their cost, and no one device is claimed for every menu. The plain merge is right on the prepared pair and can return twice the whole elsewhere, so a question on every state takes the tag at right angles and the sweep, with a reference m times as large, and a complete measurement takes the outcome left over. The record says which branch for a fixed menu, read at the slot set beforehand. The tag is kept only where the pair has no steps but the two members' own: the full drawing has a way round it. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ACompleteMeasurementEachOfWhoseOutcomesIsOneBranchAndAContextWithEveryHoldThereIs
import Theorems.Thm_APFSib_With_one_outcome_more_for_what_the_sweep_leaves_out_a_complete_list_of_questions_each_as_one_swept_branch_is_a_complete_list_still
import Definitions.Def_APFSib_AQuestionAsOneBranchWithTheTagSweptFirstAndWhatTheSweepLeavesOutAsOneOutcomeMore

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

/-- the last outcome returns nothing on the prepared pair -/
theorem the_last_returns_nothing (t : Tags A c) (s : Sweep t.start) {over : Own C} (ho : ract over.word = (-1 : ℂ) • 1) (N L L' : ℕ) (T' : Tests' C) (G : List (List (Seen F))) :
    shareOf eps T' N L' (List.replicate N (leftOut b s over L)) (G.map (List.map (beside b hA t.start))) = 0 := by
  have z : ∀ P : List (Seen F), size (number (after (leftOut b s over L) (P.map (beside b hA t.start)))) = 0 := fun P => by
    rw [size_left_out b s ho, part_of_a_pair, size_smul, size_prepared]; ring
  rw [share_by_size]
  simp [Function.comp_def, z]

include b hA in
/-- the half turn of every ring of the pair -/
theorem a_half_turn : ∃ over : Own C, ract over.word = (-1 : ℂ) • 1 := by
  obtain ⟨w, hw, e⟩ := b.knock hA
  obtain ⟨u, hu⟩ := own_of hw
  exact ⟨Own.andThen u u, by rw [andThen_word, hu, e, smul_mul_smul_comm, Complex.I_mul_I, Matrix.one_mul]⟩

theorem it_has_every_hold (m : ℕ) (w : List (RMove m)) : Has (everyHold m) (ract w) := by
  have hold : IsHold (everyHold m) ((everyHold m).run [w]) := by
    obtain ⟨H, hH⟩ := DrawnOccupant.a_word_is_one_hold w
    exact what_rearranges_is_a_hold _ H fun x => hH x
  refine ⟨⟨[w], hold⟩, one_matrix (F := everyHold m) fun x => ?_⟩
  rw [← Own.does]; rfl

theorem it_is_in_the_class (hm : 0 < m) : InClass (everyHold m) := by
  have mem : ∀ w : List (RMove m), ∃ w' ∈ holdsIn (everyHold m), ract w' = ract w := fun w => by
    obtain ⟨u, hu⟩ := it_has_every_hold m w; exact ⟨_, u.word_mem, hu⟩
  refine ⟨?_, fun K hK => goes_with_every_run fun w => ?_⟩
  · obtain ⟨w, hw⟩ := APFSib.StandsFor.some_run_is_the_common_knock hm
    obtain ⟨w', h', e⟩ := mem w; exact ⟨w', h', e.trans hw⟩
  · obtain ⟨w', h', e⟩ := mem w; rw [← e]; exact hK _ h'

/-- **5. So every question that a context of the class can be asked is one branch on a larger context of the class, and still a question there.** Prepare the tag, and it returns the same on every state -/
theorem every_question_is_one_branch (he : 0 < eps) (hn : 0 < n) (cl : InClass F) {T : Tests' F} (q : Question eps T) :
    ∃ (m : ℕ) (C : Context (m * n)) (prepared : List (List (Seen F)) → List (List (Seen C))), Both (everyHold m) F C ∧ InClass C ∧
      ∀ T' : Tests' C, ∃ q' : Question eps T', q'.E.length = 1 ∧ ∀ G : List (List (Seen F)), shareOf eps T' q'.N q'.L q'.E (prepared G) = shareOf eps T q.N q.L q.E G := by
  let m := 2 ^ q.E.length
  have hm : 0 < m := by positivity
  have a := it_is_in_the_class hm
  have b := any_two_are_members (everyHold m) F
  obtain ⟨t, -⟩ := tags_there_are (A := everyHold m) (p := q.E.length) rfl (it_has_every_hold m)
  obtain ⟨s, -⟩ := a_sweep_there_is hm (it_has_every_hold m) t.start
  exact ⟨m, sideBySide (everyHold m) F, List.map (List.map (beside b a.knock t.start)), b, the_class_is_closed hm hn b a cl, fun T' =>
    ⟨oneBranch b a.knock he hm hn cl q t s (Nat.lt_two_pow_self).le T', rfl, fun G => it_returns_the_same b a.knock hm t s q.E _ q.N q.L T T' G⟩⟩

end APFSib.ItsOwnStates.BranchTag
