/-
name: APFSib_TrialsAndTheWeightOfEachAnswerAndWhatIsAskedOfTheWeightsAtTheCloseAndAtTheNextQuestion
title: Trials and the weight of each answer and what is asked of the weights at the close and at the next question
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Together, Arises, closes, Pos, Close, Alike, Next, One, Weight, Even, IsHowOften, mat, theShare. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ChancesGivenToQuestionsAndTheTwoRulesAskedOfThemAndAnswersSettledBeforehand
import Theorems.Thm_APFSib_If_chances_of_questions_asked_together_sum_to_one_and_equal_shares_have_equal_chances_then_the_chances_are_the_shares_and_neither_of_the_two_rules_is_enough_alone
import Theorems.Thm_APFSib_The_drawn_example_and_the_sixteen_are_in_the_class_and_two_of_the_sixteen_side_by_side_are_in_it_though_they_cannot_test_every_state

set_option autoImplicit false

namespace APFSib.ItsOwnStates.WhatItHasToBe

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

open APFSib.ItsOwnStates.BranchTag APFSib.ItsOwnStates.Bell APFSib.ItsOwnStates.OneSentence

variable {n : ℕ} {F : Context n} {eps : ℝ} {T : Tests' F}

/-- **questions asked together, one branch for each answer:** on every family their bills add to `N` times the bill of `L` times nothing -/
def Together (eps : ℝ) (T : Tests' F) (N L : ℕ) {κ : Type} [Fintype κ] (E : κ → List (Own F)) : Prop :=
  1 ≤ N ∧ 1 ≤ L ∧ ∀ P : List (Seen F), ∑ j, own eps T (E j) P = N * own eps T (List.replicate L nothing) P

/-- **what a trial leaves:** for each answer the states at the close of its launches. It began from one family, not nought, and asked questions together -/
def Arises (eps : ℝ) (T : Tests' F) {ι : Type} [Fintype ι] (a : ι → List (Seen F)) : Prop :=
  ∃ (P : List (Seen F)) (N L : ℕ) (M : ι → List (Own F)), number P ≠ 0 ∧ Together eps T N L M ∧ ∀ o, a o = after (M o) P

/-- the readings that stand at the close, each as many times as it stands there, in no order -/
def closes (P : List (Seen F)) : Multiset (Outs n) := (P.map Seen.reads : Multiset (Outs n))

/-- none is less than nought -/
def Pos (eps : ℝ) (T : Tests' F) (φ : (ι : Type) → (ι → List (Seen F)) → ι → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (a : ι → List (Seen F)), Arises eps T a → ∀ o, 0 ≤ φ ι a o

/-- **The close:** it goes by the readings at the close, whatever the answers are called -/
def Close (eps : ℝ) (T : Tests' F) (φ : (ι : Type) → (ι → List (Seen F)) → ι → ℝ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (e : ι ≃ κ) (a : ι → List (Seen F)) (a' : κ → List (Seen F)), Arises eps T a → Arises eps T a' → (∀ o, closes (a o) = closes (a' (e o))) → ∀ o, φ ι a o = φ κ a' (e o)

/-- the close, inside one trial: two answers that close on the same readings count alike -/
def Alike (eps : ℝ) (T : Tests' F) (φ : (ι : Type) → (ι → List (Seen F)) → ι → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (a : ι → List (Seen F)), Arises eps T a → ∀ o o', closes (a o) = closes (a o') → φ ι a o = φ ι a o'

/-- **The next:** what is asked next does not change it. What is asked next may go by the answer that came -/
def Next (eps : ℝ) (T : Tests' F) (φ : (ι : Type) → (ι → List (Seen F)) → ι → ℝ) : Prop :=
  ∀ (ι : Type) (κ : ι → Type) [Fintype ι] [∀ o, Fintype (κ o)] (a : ι → List (Seen F)) (E : ∀ o, κ o → List (Own F)) (N L : ℕ), Arises eps T a → (∀ o, Together eps T N L (E o)) →
    ∀ o, φ ι a o = ∑ j, φ (Σ o, κ o) (fun p => after (E p.1 p.2) (a p.1)) ⟨o, j⟩

/-- at each launch one answer comes, so they add to one -/
def One (eps : ℝ) (T : Tests' F) (φ : (ι : Type) → (ι → List (Seen F)) → ι → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (a : ι → List (Seen F)), Arises eps T a → ∑ o, φ ι a o = 1

/-- **A weight** for the answers of every trial -/
structure Weight (eps : ℝ) (T : Tests' F) (φ : (ι : Type) → (ι → List (Seen F)) → ι → ℝ) : Prop where
  pos : Pos eps T φ
  close : Close eps T φ
  next : Next eps T φ

/-- what the proof uses of a weight, but for the last step -/
structure Even (eps : ℝ) (T : Tests' F) (φ : (ι : Type) → (ι → List (Seen F)) → ι → ℝ) : Prop where
  pos : Pos eps T φ
  alike : Alike eps T φ
  next : Next eps T φ

/-- **A how often** is a weight that adds to one -/
structure IsHowOften (eps : ℝ) (T : Tests' F) (φ : (ι : Type) → (ι → List (Seen F)) → ι → ℝ) : Prop extends Weight eps T φ where
  one : One eps T φ

/-- the matrix of merged runs -/
noncomputable def mat (S : List (Own F)) : Matrix (Fin n) (Fin n) ℂ := runNum (words S)

/-- an answer's share of the whole bills of the trial -/
noncomputable def theShare (ι : Type) (a : ι → List (Seen F)) (o : ι) : ℝ := size (number (a o)) / ∑ᶠ o, size (number (a o))

end APFSib.ItsOwnStates.WhatItHasToBe
