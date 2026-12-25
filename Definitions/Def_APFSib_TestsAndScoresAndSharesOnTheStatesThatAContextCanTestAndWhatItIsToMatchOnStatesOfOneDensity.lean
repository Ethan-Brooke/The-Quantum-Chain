/-
name: APFSib_TestsAndScoresAndSharesOnTheStatesThatAContextCanTestAndWhatItIsToMatchOnStatesOfOneDensity
title: Tests and scores and shares on the states that a context can test and what it is to match on states of one density
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Seen.go, Tests', after, score, own, shareOf, made, Tests'.lists, Matches. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheStatesThatAContextCanTestAndFamiliesKeptApartOfThemAndTheirDensitiesAndWhatIsAskedOfAContext
import Definitions.Def_APFSib_OneRunOfTheContextsOwnAfterAnother
import Definitions.Def_APFSib_RunsAndTestsThatAreAContextsOwnItsSharesAndDensitiesAndWhatItIsForItsEventsToMatchTheDrawnExamples
import Theorems.Thm_APFSib_A_state_is_tested_when_a_hold_of_the_contexts_own_leaves_every_output_marked_and_that_goes_by_the_reading_alone
import Theorems.Thm_APFSib_What_one_run_of_the_contexts_own_reads_and_then_another_is_what_the_two_one_after_the_other_read
import Theorems.Thm_APFSib_The_drawn_example_stands_for_every_context_of_as_many_rings_that_has_the_common_knock_and_tests_of_its_own_and_is_one_piece_and_no_context_does_more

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

variable {n : ℕ} (F : Context n)

variable {F}

def Seen.go (u : Own F) (x : Seen F) : Seen F := ⟨F.run u.steps x.1, goes_on u x.2⟩

variable (F) in
/-- a test of its own for each state that it can test -/
structure Tests' where
  test : Outs n → Own F
  marks : ∀ x : Seen F, (Seen.go (test x.reads) x).reads = fun _ => true

def after (S : List (Own F)) (P : List (Seen F)) : List (Seen F) := S.flatMap fun u => P.map (Seen.go u)

noncomputable def score (eps : ℝ) (T : Tests' F) (E : List (Seen F)) (S : List (Own F)) (P : List (Seen F)) : ℝ :=
  (E.flatMap fun e => S.flatMap fun u => P.map fun x => net eps (Seen.go (T.test e.reads) (Seen.go u x))).sum

noncomputable def own (eps : ℝ) (T : Tests' F) (S : List (Own F)) (P : List (Seen F)) : ℝ := score eps T (after S P) S P

noncomputable def shareOf (eps : ℝ) (T : Tests' F) (N L : ℕ) (E : List (List (Own F))) (G : List (List (Seen F))) : ℝ :=
  (E.map fun S => (G.map fun P => own eps T S P).sum).sum / (N * (G.map fun P => own eps T (List.replicate L nothing) P).sum)

def made (E : List (List (Own F))) (G : List (List (Seen F))) : List (List (Seen F)) := G.flatMap fun P => E.map fun S => after S P

/-- the tests as lists of holds, filled in where the context can test nothing. No bill of the context's reaches what is filled in -/
noncomputable def Tests'.lists (T : Tests' F) : Outs n → List (Hold n) := by
  classical
  exact fun o => if ∃ x : Seen F, x.reads = o then holdsOf (T.test o).word else testsOf (DrawnOccupant.such_tests_are_drawn (n := n)).choose o

/-- **An event of the context and one of the drawn example match** when, on states of one density, they return one share, whatever each charges and however each tests, and leave one density -/
structure Matches (E : List (List (Own F))) (N L : ℕ) (E' : Lines.Ev n) (N' L' : ℕ) : Prop where
  shares : ∀ (eps eps' : ℝ), 0 < eps → 0 < eps' → ∀ (T : Tests' F) (T' : Outs n → DataRun n), MarksAll T' → ∀ (G : State F) (G' : Lines.KeptApart n),
    densityOf G.1 = Lines.densityOf G'.1 → shareOf eps T N L E G.1 = Lines.shareOf eps' T' N' L' E' G'.1
  leaves : ∀ (G : State F) (G' : Lines.KeptApart n), densityOf G.1 = Lines.densityOf G'.1 → densityOf (made E G.1) = Lines.densityOf (Lines.made E' G'.1)

end APFSib.ItsOwnStates
