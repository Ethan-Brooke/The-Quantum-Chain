/-
name: APFSib_Two_contexts_of_the_class_compose_by_the_whole_tensor_product_and_the_shares_multiply_and_K1_and_K5_and_the_closing_theorem_hold_for_the_class
title: Two contexts of the class compose by the whole tensor product and the shares multiply and K1 and K5 and the closing theorem hold for the class
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The three results together, with the class closed under pairs. The shares multiply on a state of each and a question of each.
 Proved here: the_two_compose, shares_multiply, the_three_for_the_class.
note: Sib 700, passed by Auditor 335. It is said of the states that the context can test, those from which a hold of its own leaves every output marked, and of states of one density, with merging and repetition allowed. The clauses on trials under a rule of the book are left out. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_StatesOfBothAndQuestionsTogetherOfTwoContexts
import Theorems.Thm_APFSib_The_closing_theorem_holds_for_every_context_with_the_common_knock_and_in_one_piece_on_the_states_that_it_can_test_with_its_own_runs_and_tests_and_bills
import Theorems.Thm_APFSib_Every_channel_is_approached_by_a_change_made_of_the_own_runs_of_any_context_with_the_common_knock_and_in_one_piece_on_every_state_at_once
import Theorems.Thm_APFSib_The_states_and_questions_of_any_context_with_the_common_knock_and_in_one_piece_have_a_sound_form_in_densities_and_effects
import Theorems.Thm_APFSib_Every_change_of_such_a_context_is_a_channel_in_the_sound_form_and_the_far_end_as_ruled_holds_of_it
import Theorems.Thm_APFSib_K1_holds_on_every_context_on_the_states_that_it_can_test
import Definitions.Def_APFSib_TwoMembersTogetherAndWhatTheClosingTheoremSaysOfAContextOfTheClass
import Definitions.Def_APFSib_QuestionsAndMeasurementsAndChangesMadeOfAContextsOwnRuns
import Definitions.Def_APFSib_TheFragmentOfAContextOfTheClassAndItsSoundForm
import Definitions.Def_APFSib_TheChangesOfTheFragmentOfAContextOfTheClass
import Definitions.Def_APFSib_TheComparisonOfTwoStatesByTheOutputsThatTheyHaveAlikeAndK1OnTheStatesThatAContextCanTest

set_option autoImplicit false

namespace APFSib.ItsOwnStates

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

open scoped ComplexOrder

variable {m n : ℕ} {eps : ℝ}

section two

variable {A : Context m} {B : Context n} {C : Context (m * n)} (b : Both A B C) (a : InClass A) (a' : InClass B)

variable (hm : 0 < m) (hn : 0 < n) (he : 0 < eps) (T : Tests' A) (T' : Tests' B) (Uo : Tests' C)

/-- **the two compose by the whole tensor product** -/
theorem the_two_compose : ∃ R : APFTarget.CompositeRep (together b a a' hm hn he T T' Uo), APFTarget.KTensor R :=
  ⟨{ RA := sound T hm a he, RB := sound T' hn a' he, RAB := sound Uo (Nat.mul_pos hm hn) (the_class_is_closed hm hn b a a') he,
     V := frame m n, isometry := frame_facts.1,
     product_effects := fun q q' => (back_goes _ _ (together_numbers b q.E q'.E)).trans
      ((backOf_both q.N q.L q'.N q'.L (q.E.map words) (q'.E.map words)).trans (frame_facts.2.2 _ _)) }, frame_facts.2.1⟩

include hm hn a' he in
/-- **and on a state of each the share of both is the product of the shares** -/
theorem shares_multiply (q : Question eps T) (q' : Question eps T') (G : State A) (H : State B) :
    shareOf eps Uo (q.N * q'.N) (q.L * q'.L) (eventTogether b q.E q'.E) (stateOfBoth b a G H).1 = shareOf eps T q.N q.L q.E G.1 * shareOf eps T' q'.N q'.L q'.E H.1 := by
  let T₀ := fun g : ℕ => testsOf (DrawnOccupant.such_tests_are_drawn (n := g)).choose
  have t₀ : ∀ (g : ℕ) (o : Outs g), Tests (T₀ g o) o := fun g => they_test (DrawnOccupant.such_tests_are_drawn (n := g)).choose_spec
  rw [share_together b he T T' Uo q q' _ (t₀ (m * n)), share_by_any he (t₀ m) q.hN q.hL, share_by_any he (t₀ n) q'.hN q'.hL]
  have r : (stateOfBoth b a G H).kept.1 = pairsKept G.kept.1 H.kept.1 := pairKept_reads b a G.1 H.1
  rw [r]
  exact APFBuilder.AddedUp.shares_of_each_multiply eps he T₀ t₀ (q.read hm a he (t₀ m)) (q'.read hn a' he (t₀ n)) G.kept H.kept

end two

variable {F : Context n}

/-- **The three, for the class.** K1 on every context at all. K5 and the closing theorem on every context whose own steps can do the common knock and that is one piece. And the class is closed: any
two of it are the members of some context, every context that has them is in the class, and there the two compose by the whole tensor product, with shares that multiply -/
theorem the_three_for_the_class (he : 0 < eps) :
    (∀ {n : ℕ} (F : Context n) (T : Tests' F), K1 eps T) ∧
    (∀ {n : ℕ} (F : Context n), 2 ≤ n → InClass F → ∀ (T : Tests' F) (N L : ℕ), 1 ≤ N → 1 ≤ L → ∀ E : List (List (Own F)), K5 F eps T N L E) ∧
    (∀ {n : ℕ} (F : Context n) (hn : 0 < n) (c : InClass F) (T : Tests' F), Closing F hn c eps he T) ∧
    ∀ {m n : ℕ} (A : Context m) (B : Context n) (hm : 0 < m) (hn : 0 < n) (a : InClass A) (a' : InClass B), (∃ C, Both A B C) ∧
      ∀ (C : Context (m * n)) (b : Both A B C), InClass C ∧ ∀ (T : Tests' A) (T' : Tests' B) (Uo : Tests' C), (∃ R : APFTarget.CompositeRep (together b a a' hm hn he T T' Uo), APFTarget.KTensor R) ∧
        ∀ (q : Question eps T) (q' : Question eps T') (G : State A) (H : State B),
          shareOf eps Uo (q.N * q'.N) (q.L * q'.L) (eventTogether b q.E q'.E) (stateOfBoth b a G H).1 = shareOf eps T q.N q.L q.E G.1 * shareOf eps T' q'.N q'.L q'.E H.1 :=
  ⟨fun _ T => K1_on_every_context he T, fun _ hn c T N L hN hL E => K5_for_the_class he hn c T N L hN hL E, fun _ hn c T => the_closing_theorem_for_the_class hn c he T,
    fun A B hm hn a a' => ⟨⟨_, any_two_are_members A B⟩, fun _ b => ⟨the_class_is_closed hm hn b a a', fun T T' Uo => ⟨the_two_compose b a a' hm hn he T T' Uo, fun q q' G H => shares_multiply b a a' hm hn he T T' Uo q q' G H⟩⟩⟩⟩

end APFSib.ItsOwnStates
