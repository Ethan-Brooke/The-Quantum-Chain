/-
name: APFSib_ChancesGivenToQuestionsAndTheTwoRulesAskedOfThemAndAnswersSettledBeforehand
title: Chances given to questions and the two rules asked of them and answers settled beforehand
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: part, effOf, shareOn, Chances, bothAsked, agreeBy, Settled. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_every_finite_measurement_whose_entries_have_rational_parts_is_asked_exactly_by_the_fragment
import Definitions.Def_APFSib_AQuestionOfTwoAnswersPutToOneMemberAndPairsOfStatesKeptApartAndTwoPairsMergedAsOneFamily
import Theorems.Thm_APFSib_A_Bell_CHSH_comparison_of_whole_bill_shares_where_two_members_of_one_context_score_fourteen_fifths_and_no_list_of_answers_settled_beforehand_has_the_four_agreements

set_option autoImplicit false

namespace APFSib.ItsOwnStates.OneSentence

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

open APFSib.ItsOwnStates.BranchTag APFSib.ItsOwnStates.Bell

variable {m n : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)} {eps : ℝ}

/-- one of the questions asked together, by itself -/
noncomputable def part (he : 0 < eps) {T : Tests' F} (M : Measurement eps T) (o : Fin M.k) : Question eps T := ⟨M.N, M.L, M.E o, M.hN, M.hL, fun G => by
  rw [← M.all G]
  exact Finset.single_le_sum (f := fun o => shareOf eps T M.N M.L (M.E o) G.1) (fun o _ => by rw [share_is he T M.hN M.hL]; exact trace_of_two_positive (rho_pos _) (backOf_pos _ _ _)) (Finset.mem_univ o)⟩

/-- what a question asks, as a matrix -/
noncomputable def effOf {T : Tests' F} (q : Question eps T) : Matrix (Fin n) (Fin n) ℂ := backOf q.N q.L (q.E.map words)

/-- its share on a state -/
noncomputable def shareOn {T : Tests' F} (G : State F) (q : Question eps T) : ℝ := shareOf eps T q.N q.L q.E G.1

/-- **What is asked of chances,** on one state: those of questions asked together sum to one, and questions with equal shares have equal ones -/
structure Chances {T : Tests' F} (he : 0 < eps) (G : State F) (chance : Question eps T → ℝ) : Prop where
  one_answer : ∀ M : Measurement eps T, ∑ o, chance (part he M o) = 1
  equal_shares : ∀ q q' : Question eps T, shareOn G q = shareOn G q' → chance q = chance q'

section pair

variable (b : Both A F C) (hm : 0 < m) (hn : 0 < n) (a : InClass A) (c : InClass F) (he : 0 < eps) {T : Tests' A} {T' : Tests' F} (Uo : Tests' C)

/-- one answer of each member, as one question of the pair -/
noncomputable def bothAsked (s : TwoAnswers eps T) (s' : TwoAnswers eps T') (o o' : Bool) : Question eps Uo := questionTogether b a c hm hn he T T' Uo (s.ask he o) (s'.ask he o')

/-- the agreement, in chances -/
noncomputable def agreeBy (chance : Question eps Uo → ℝ) (s : TwoAnswers eps T) (s' : TwoAnswers eps T') : ℝ :=
  chance (bothAsked b hm hn a c he Uo s s' true true) + chance (bothAsked b hm hn a c he Uo s s' false false) - chance (bothAsked b hm hn a c he Uo s s' true false) - chance (bothAsked b hm hn a c he Uo s s' false true)

/-- **a list of answers settled beforehand:** each line has a weight, and an answer of its own for each question of each member -/
structure Settled (chance : Question eps Uo → ℝ) (s₀ s₁ : TwoAnswers eps T) (s₀' s₁' : TwoAnswers eps T') (ι : Type) [Fintype ι] where
  w : ι → ℝ
  first : Bool → ι → Bool
  second : Bool → ι → Bool
  weighed : ∀ i, 0 ≤ w i
  one : ∑ i, w i = 1
  gives : ∀ k l o o', chance (bothAsked b hm hn a c he Uo (if k then s₁ else s₀) (if l then s₁' else s₀') o o') = ∑ i, if first k i = o ∧ second l i = o' then w i else 0

end pair

end APFSib.ItsOwnStates.OneSentence
