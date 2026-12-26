/-
name: APFSib_AQuestionOfTwoAnswersPutToOneMemberAndPairsOfStatesKeptApartAndTwoPairsMergedAsOneFamily
title: A question of two answers put to one member and pairs of states kept apart and two pairs merged as one family
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: TwoAnswers.ask, pairsApart, slant, turnedOver, twoPairs. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_QuestionsOfTwoAnswersOnTwoMembersAndTheirAgreementAndTheScoreOfFourAgreements
import Theorems.Thm_APFSib_On_every_state_the_pair_can_test_no_score_of_four_agreements_is_more_than_twice_the_root_of_two_and_what_one_member_is_asked_makes_no_difference_to_the_shares_of_the_other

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

/-- each answer by itself is a question -/
noncomputable def TwoAnswers.ask (he : 0 < eps) {T : Tests' F} (s : TwoAnswers eps T) (o : Bool) : Question eps T := ⟨s.N, s.L, s.runs o, s.hN, s.hL, fun G => by
  have := s.all G; have := share_pos he s true G; have := share_pos he s false G
  simp only [TwoAnswers.runs, if_true, Bool.false_eq_true, if_false] at *
  cases o <;> simp <;> linarith⟩

/-- families kept apart, each lot of them a state of the one member beside a state of the other -/
noncomputable def pairsApart (b : Both A F C) (a : InClass A) (l : List (State A × State F)) : List (List (Seen C)) := l.flatMap fun p => (stateOfBoth b a p.1 p.2).1

/-- the way a question leans: `a` parts along the rings and `b` across them, in `c` -/
noncomputable def slant (a b c : ℕ) (over : Bool) : Matrix (Fin 2) (Fin 2) ℂ := ((c : ℂ)⁻¹) • !![(a : ℂ), (if over then -1 else 1) * (b : ℂ); (if over then -1 else 1) * (b : ℂ), -(a : ℂ)]

/-- a state in which the second ring stands turned half over against the first -/
def turnedOver : Outs 2 := fun p => decide (p.1 = 0)

/-- **1. Two pairs of states, merged as one family.** Both members have every ring marked, or both have the second ring turned half over -/
noncomputable def twoPairs {A F : Context 2} {C : Context (2 * 2)} (b : Both A F C) (a : InClass A) (x x' : Seen A) (y y' : Seen F) : List (Seen C) := [pairState b a x y, pairState b a x' y']

end APFSib.ItsOwnStates.Bell
