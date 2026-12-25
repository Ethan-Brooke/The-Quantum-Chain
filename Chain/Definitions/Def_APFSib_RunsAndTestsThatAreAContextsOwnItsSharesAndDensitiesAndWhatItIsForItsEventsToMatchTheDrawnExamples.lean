/-
name: APFSib_RunsAndTestsThatAreAContextsOwnItsSharesAndDensitiesAndWhatItIsForItsEventsToMatchTheDrawnExamples
title: Runs and tests that are a contexts own its shares and densities and what it is for its events to match the drawn examples
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Own, OwnTests, after, net, score, own, nothing, shareOf, made, readsOf, densityOf, Own.word, words, OwnTests.lists, Some', Matches, InClass. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatIsAskedOfTheHoldsOfAContextAndWhatItIsForAThingToRestInIt
import Definitions.Def_APFSib_ThingsInWholeNumbersThatCanBeAddedAndTurnedAQuarterAndWhatItIsToBeAtRightAngles
import Definitions.Def_APFSib_TheEndsThatAContextHasSaidOfItsOwnHoldsAndOfWhatRestsInIt
import Theorems.Thm_APFSib_In_any_context_whose_own_steps_can_do_the_common_knock_the_score_is_a_bill_of_a_closed_run_and_families_are_told_alike_exactly_when_they_come_to_one_vector
import Theorems.Thm_APFSib_Some_whole_number_of_times_over_a_merge_of_runs_is_a_merge_of_the_contexts_own_holds_exactly_when_it_goes_with_everything_that_rests_in_the_context
import Theorems.Thm_APFSib_Every_context_whose_own_steps_can_do_the_common_knock_has_its_ends_whatever_it_is_made_of_and_however_few_its_holds

set_option autoImplicit false

namespace APFSib.StandsFor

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

open scoped ComplexOrder

variable {n : ℕ} (F : Context n)

/-- a run of the context's own: steps of its own that are a hold of it -/
structure Own where
  steps : List F.Step
  hold : IsHold F (F.run steps)

/-- a test of its own for each reading: a run of its own after which every output stands marked -/
structure OwnTests where
  test : Outs n → Own F
  marks : ∀ x, F.reads (F.run (test (F.reads x)).steps x) = fun _ => true

variable {F}

/-- runs merged, done to a family of the context's states -/
def after (S : List (Own F)) (P : List F.X) : List F.X := S.flatMap fun u => P.map (F.run u.steps)

/-- the bill for drawing what stands marked, `eps` for each output, less half of the full bill -/
noncomputable def net (eps : ℝ) (x : F.X) : ℝ := eps * (Finset.univ.filter fun i => F.reads x i = true).card - eps * (2 * n) / 2

/-- the score of a test family `E` on a family `P` with the runs `S` between -/
noncomputable def score (eps : ℝ) (T : OwnTests F) (E : List F.X) (S : List (Own F)) (P : List F.X) : ℝ :=
  (E.flatMap fun e => S.flatMap fun u => P.map fun x => net eps (F.run (T.test (F.reads e)).steps (F.run u.steps x))).sum

/-- what a branch returns: the family it makes, tested by itself -/
noncomputable def own (eps : ℝ) (T : OwnTests F) (S : List (Own F)) (P : List F.X) : ℝ := score eps T (after S P) S P

/-- doing nothing -/
def nothing : Own F := ⟨[], ⟨fun P P' => by rw [show F.run [] = id from rfl, List.map_id, List.map_id], fun _ _ e => e⟩⟩

/-- the share of whole bills that an event returns on families kept apart, against `N` references of `L` times nothing -/
noncomputable def shareOf (eps : ℝ) (T : OwnTests F) (N L : ℕ) (E : List (List (Own F))) (G : List (List F.X)) : ℝ :=
  (E.map fun S => (G.map fun P => own eps T S P).sum).sum / (N * (G.map fun P => own eps T (List.replicate L nothing) P).sum)

/-- the families an event's branches make of families kept apart -/
def made (E : List (List (Own F))) (G : List (List F.X)) : List (List F.X) := G.flatMap fun P => E.map fun S => after S P

/-- what families kept apart read -/
def readsOf (G : List (List F.X)) : List (List (Outs n)) := G.map (List.map F.reads)

/-- a state's density -/
noncomputable def densityOf (G : List (List F.X)) : Matrix (Fin n) (Fin n) ℂ := rho (readsOf G)

noncomputable def Own.word (u : Own F) : List (RMove n) := (every_hold_is_among_them F u.steps u.hold).choose

/-- the words of runs merged -/
noncomputable def words (S : List (Own F)) : List (List (RMove n)) := S.map Own.word

/-- its tests, as lists of holds -/
noncomputable def OwnTests.lists (T : OwnTests F) : Outs n → List (Hold n) := fun o => holdsOf (T.test o).word

/-- not all of its families come to nought -/
def Some' (G : List (List F.X)) : Prop := ∃ P ∈ readsOf G, famNum P ≠ 0

/-- **An event of the context and one of the drawn example match** when, on states that read alike, they return one share, whatever each charges and however each tests, and leave one density -/
structure Matches (E : List (List (Own F))) (N L : ℕ) (E' : Lines.Ev n) (N' L' : ℕ) : Prop where
  shares : ∀ (eps eps' : ℝ), 0 < eps → 0 < eps' → ∀ (T : OwnTests F) (T' : Outs n → DataRun n), MarksAll T' → ∀ (G : List (List F.X)) (G' : List (Lines.Fam n)),
    readsOf G = G'.map (List.map data) → Some' G → shareOf eps T N L E G = Lines.shareOf eps' T' N' L' E' G'
  leaves : ∀ (G : List (List F.X)) (G' : List (Lines.Fam n)), readsOf G = G'.map (List.map data) → densityOf (made E G) = Lines.densityOf (Lines.made E' G')

/-- **What is asked of a context,** of what its own steps do: they can do the common knock, they can test each reading, and they leave nothing at rest but the numbers -/
structure InClass (F : Context n) : Prop where
  knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1
  tests : Nonempty (OwnTests F)
  onePiece : OnePiece (holdsIn F)

end APFSib.StandsFor
