/-
name: APFSib_ARunThatTurnsEachRingAsOneLikesAndTheComparisonInSuchWeightsAndAPartThatTheReadingsDoNotShow
title: A run that turns each ring as one likes and the comparison in such weights and a part that the readings do not show
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: turnTo, turned, comes, alikeLess, withAPartUnseen, so. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TrialsAndTheWeightOfEachAnswerAndWhatIsAskedOfTheWeightsAtTheCloseAndAtTheNextQuestion
import Theorems.Thm_APFSib_The_shares_of_whole_bills_are_none_less_than_nought_and_go_by_the_readings_at_the_close_and_are_not_changed_by_what_is_asked_next_and_in_each_trial_add_to_one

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

section turning

variable (each : ∀ r, Has F (D r))

/-- a run of the context's own that turns each ring as far as the reading says -/
noncomputable def turnTo (o : Outs n) : Own F := (a_run_that_turns each o).choose

/-- the runs that turn to the readings of a family, merged -/
noncomputable def turned (Q : List (Seen F)) : List (Own F) := Q.map fun x => turnTo each x.reads

end turning

variable {φ : (ι : Type) → (ι → List (Seen F)) → ι → ℝ}

section bell

variable {m : ℕ} {A : Context m} {C : Context (m * n)} (b : Both A F C) {TA : Tests' A} {Uo : Tests' C}

/-- how often two members give these two answers, asked together after one family -/
noncomputable def comes (φ : (ι : Type) → (ι → List (Seen C)) → ι → ℝ) (P : List (Seen C)) (s : TwoAnswers eps TA) (s' : TwoAnswers eps T) (o : Bool × Bool) : ℝ :=
  ∑ j : Fin (eventTogether b (s.runs o.1) (s'.runs o.2)).length, φ (Σ o : Bool × Bool, Fin (eventTogether b (s.runs o.1) (s'.runs o.2)).length) (fun p => after ((eventTogether b (s.runs p.1.1) (s'.runs p.1.2)).get p.2) P) ⟨o, j⟩

/-- how often alike, less how often not -/
noncomputable def alikeLess (φ : (ι : Type) → (ι → List (Seen C)) → ι → ℝ) (P : List (Seen C)) (s : TwoAnswers eps TA) (s' : TwoAnswers eps T) : ℝ :=
  comes b φ P s s' (true, true) + comes b φ P s s' (false, false) - comes b φ P s s' (true, false) - comes b φ P s s' (false, true)

end bell

/-- two rings, every hold there is, and one thing more that no reading shows and no run changes -/
def withAPartUnseen : Context 2 where
  X := Outs 2 × Bool
  reads := Prod.fst
  every := fun o => ⟨(o, true), rfl⟩
  Step := List (RMove 2)
  does w x := (doneTo (holdsOf w) x.1, x.2)

/-- the launches where the unseen part is so -/
def so (P : List (Seen withAPartUnseen)) : List (Seen withAPartUnseen) := P.filter fun x => x.1.2

end APFSib.ItsOwnStates.WhatItHasToBe
