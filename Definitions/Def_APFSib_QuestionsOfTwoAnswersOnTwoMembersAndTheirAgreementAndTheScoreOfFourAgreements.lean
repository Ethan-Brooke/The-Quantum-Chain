/-
name: APFSib_QuestionsOfTwoAnswersOnTwoMembersAndTheirAgreementAndTheScoreOfFourAgreements
title: Questions of two answers on two members and their agreement and the score of four agreements
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: TwoAnswers, TwoAnswers.runs, joint, agree, bell, TwoAnswers.eff, TwoAnswers.lean. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ACompleteMeasurementEachOfWhoseOutcomesIsOneBranchAndAContextWithEveryHoldThereIs
import Theorems.Thm_APFSib_Every_question_a_context_of_the_class_can_be_asked_is_one_branch_on_a_larger_context_and_still_a_question_there_and_the_outcome_added_returns_nothing_on_the_prepared_pair

set_option autoImplicit false

namespace APFSib.ItsOwnStates.Bell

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

open APFSib.ItsOwnStates.BranchTag

variable {m n : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)} {eps : ℝ}

/-- **A question of two answers:** the runs of each answer, and the reference. On every state the two shares add up to one -/
structure TwoAnswers {n : ℕ} {F : Context n} (eps : ℝ) (T : Tests' F) where
  N : ℕ
  L : ℕ
  yes : List (List (Own F))
  no : List (List (Own F))
  hN : 1 ≤ N
  hL : 1 ≤ L
  all : ∀ G : State F, shareOf eps T N L yes G.1 + shareOf eps T N L no G.1 = 1

/-- the runs of an answer -/
def TwoAnswers.runs {T : Tests' F} (s : TwoAnswers eps T) (o : Bool) : List (List (Own F)) := if o then s.yes else s.no

/-- the share of one answer of each, asked together -/
noncomputable def joint (b : Both A F C) {T : Tests' A} {T' : Tests' F} (Uo : Tests' C) (s : TwoAnswers eps T) (s' : TwoAnswers eps T') (o o' : Bool) (G : List (List (Seen C))) : ℝ :=
  shareOf eps Uo (s.N * s'.N) (s.L * s'.L) (eventTogether b (s.runs o) (s'.runs o')) G

/-- **the agreement:** the share of the answers that are alike, less the share of those that are not -/
noncomputable def agree (b : Both A F C) {T : Tests' A} {T' : Tests' F} (Uo : Tests' C) (s : TwoAnswers eps T) (s' : TwoAnswers eps T') (G : List (List (Seen C))) : ℝ :=
  joint b Uo s s' true true G + joint b Uo s s' false false G - joint b Uo s s' true false G - joint b Uo s s' false true G

/-- **the score:** three agreements added, less the fourth -/
noncomputable def bell (b : Both A F C) {T : Tests' A} {T' : Tests' F} (Uo : Tests' C) (s₀ s₁ : TwoAnswers eps T) (s₀' s₁' : TwoAnswers eps T') (G : List (List (Seen C))) : ℝ :=
  agree b Uo s₀ s₀' G + agree b Uo s₀ s₁' G + agree b Uo s₁ s₀' G - agree b Uo s₁ s₁' G

noncomputable def TwoAnswers.eff {T : Tests' F} (s : TwoAnswers eps T) (o : Bool) : Matrix (Fin n) (Fin n) ℂ := backOf s.N s.L ((s.runs o).map words)

/-- how a question leans: its yes, less its no -/
noncomputable def TwoAnswers.lean {T : Tests' F} (s : TwoAnswers eps T) : Matrix (Fin n) (Fin n) ℂ := s.eff true - s.eff false

end APFSib.ItsOwnStates.Bell
