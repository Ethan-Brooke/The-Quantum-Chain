/-
name: APFSib_StatesOfBothAndQuestionsTogetherOfTwoContexts
title: States of both and questions together of two contexts
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: stateOfBoth, questionTogether, together. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TwoMembersTogetherAndWhatTheClosingTheoremSaysOfAContextOfTheClass
import Definitions.Def_APFSib_QuestionsAndMeasurementsAndChangesMadeOfAContextsOwnRuns
import Definitions.Def_APFSib_TheFragmentOfAContextOfTheClassAndItsSoundForm
import Definitions.Def_APFSib_TheChangesOfTheFragmentOfAContextOfTheClass
import Definitions.Def_APFSib_TheComparisonOfTwoStatesByTheOutputsThatTheyHaveAlikeAndK1OnTheStatesThatAContextCanTest
import Theorems.Thm_APFSib_The_closing_theorem_holds_for_every_context_with_the_common_knock_and_in_one_piece_on_the_states_that_it_can_test_with_its_own_runs_and_tests_and_bills
import Theorems.Thm_APFSib_Every_channel_is_approached_by_a_change_made_of_the_own_runs_of_any_context_with_the_common_knock_and_in_one_piece_on_every_state_at_once
import Theorems.Thm_APFSib_The_states_and_questions_of_any_context_with_the_common_knock_and_in_one_piece_have_a_sound_form_in_densities_and_effects
import Theorems.Thm_APFSib_Every_change_of_such_a_context_is_a_channel_in_the_sound_form_and_the_far_end_as_ruled_holds_of_it
import Theorems.Thm_APFSib_K1_holds_on_every_context_on_the_states_that_it_can_test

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

/-- a state of each is a state of the pair -/
noncomputable def stateOfBoth (G : State A) (H : State B) : State C := ⟨pairKept b a G.1 H.1, by
  obtain ⟨P, hP, h⟩ := (a_state_of_each_is_a_state_of_both G.kept H.kept).1
  rw [show pairsKept G.kept.1 H.kept.1 = (pairKept b a G.1 H.1).map (List.map Seen.reads) from (pairKept_reads b a _ _).symm] at hP
  obtain ⟨P', hP', rfl⟩ := List.mem_map.1 hP
  exact ⟨P', hP', h⟩⟩

variable (hm : 0 < m) (hn : 0 < n) (he : 0 < eps) (T : Tests' A) (T' : Tests' B) (Uo : Tests' C)

/-- a question of each is a question of the pair -/
noncomputable def questionTogether (q : Question eps T) (q' : Question eps T') : Question eps Uo :=
  ⟨q.N * q'.N, q.L * q'.L, eventTogether b q.E q'.E, Nat.mul_pos q.hN q'.hN, Nat.mul_pos q.hL q'.hL, fun G => by
    let T₀ := fun g : ℕ => testsOf (DrawnOccupant.such_tests_are_drawn (n := g)).choose
    have t₀ : ∀ (g : ℕ) (o : Outs g), Tests (T₀ g o) o := fun g => they_test (DrawnOccupant.such_tests_are_drawn (n := g)).choose_spec
    rw [share_together b he T T' Uo q q' G (t₀ (m * n))]
    exact (APFBuilder.AddedUp.questionOfBoth eps he T₀ t₀ (q.read hm a he (t₀ m)) (q'.read hn a' he (t₀ n))).most G.kept⟩

/-- the two members, each with its own fragment, and the context that has them -/
noncomputable def together : APFTarget.Composite where
  A := fragment T hm a he
  B := fragment T' hn a' he
  AB := fragment Uo (Nat.mul_pos hm hn) (the_class_is_closed hm hn b a a') he
  pairSt G H := stateOfBoth b a G H
  pairEf q q' := questionTogether b a a' hm hn he T T' Uo q q'

end two

variable {F : Context n}

end APFSib.ItsOwnStates
