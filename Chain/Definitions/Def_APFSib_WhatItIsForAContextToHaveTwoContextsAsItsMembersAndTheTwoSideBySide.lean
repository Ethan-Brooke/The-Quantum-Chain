/-
name: APFSib_WhatItIsForAContextToHaveTwoContextsAsItsMembersAndTheTwoSideBySide
title: What it is for a context to have two contexts as its members and the two side by side
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: AtFirst, AtSecond, Both, sideBySide. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheStatesThatAContextCanTestAndFamiliesKeptApartOfThemAndTheirDensitiesAndWhatIsAskedOfAContext
import Definitions.Def_APFSib_OneRunOfTheContextsOwnAfterAnother
import Definitions.Def_APFSib_TestsAndScoresAndSharesOnTheStatesThatAContextCanTestAndWhatItIsToMatchOnStatesOfOneDensity
import Theorems.Thm_APFSib_A_state_is_tested_when_a_hold_of_the_contexts_own_leaves_every_output_marked_and_that_goes_by_the_reading_alone
import Theorems.Thm_APFSib_What_one_run_of_the_contexts_own_reads_and_then_another_is_what_the_two_one_after_the_other_read
import Theorems.Thm_APFSib_A_context_with_the_common_knock_is_one_piece_exactly_when_it_meets_every_state_and_every_question_of_the_drawn_example_on_the_states_that_it_can_test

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

open APFSib.Lines (pairs_settle runNum_seconds runNum_firsts)

variable {k m n : ℕ}

/-- a run of `C` that does to the first member what `u` does, and lets the second be; and one for the second -/
def AtFirst {A : Context m} {C : Context (m * n)} (u : Own A) (Uo : Own C) : Prop :=
  ∀ (x : A.X) (b : Outs n) (z : C.X), C.reads z = across (A.reads x) b → C.reads (C.run Uo.steps z) = across (A.reads (A.run u.steps x)) b

def AtSecond {B : Context n} {C : Context (m * n)} (v : Own B) (V : Own C) : Prop :=
  ∀ (a : Outs m) (y : B.X) (z : C.X), C.reads z = across a (B.reads y) → C.reads (C.run V.steps z) = across a (B.reads (B.run v.steps y))

/-- **C has A and B as its members:** what either can do by itself it can do there, with the other let be -/
structure Both (A : Context m) (B : Context n) (C : Context (m * n)) : Prop where
  first : ∀ u : Own A, ∃ Uo : Own C, AtFirst (n := n) u Uo
  second : ∀ v : Own B, ∃ V : Own C, AtSecond (m := m) v V

/-- the two side by side, with their own runs for steps and nothing else -/
noncomputable def sideBySide (A : Context m) (B : Context n) : Context (m * n) where
  X := Outs (m * n)
  reads := id
  every := fun o => ⟨o, rfl⟩
  Step := Own A ⊕ Own B
  does s o := doneTo (holdsOf (s.elim (fun u => firstRun n u.word) fun v => secondRun m v.word)) o

end APFSib.ItsOwnStates
