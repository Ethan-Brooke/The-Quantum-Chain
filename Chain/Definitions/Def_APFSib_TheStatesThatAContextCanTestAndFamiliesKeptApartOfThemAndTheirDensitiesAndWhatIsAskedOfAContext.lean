/-
name: APFSib_TheStatesThatAContextCanTestAndFamiliesKeptApartOfThemAndTheirDensitiesAndWhatIsAskedOfAContext
title: The states that a context can test and families kept apart of them and their densities and what is asked of a context
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Tested, Seen, Seen.reads, standing, net, number, readsOf, densityOf, State, State.kept, InClass. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_RunsAndTestsThatAreAContextsOwnItsSharesAndDensitiesAndWhatItIsForItsEventsToMatchTheDrawnExamples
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

/-- some run of its own leaves every output marked -/
def Tested (x : F.X) : Prop := ∃ u : Own F, F.reads (F.run u.steps x) = fun _ => true

abbrev Seen : Type := {x : F.X // Tested F x}

variable {F}

def Seen.reads (x : Seen F) : Outs n := F.reads x.1

/-- the outputs that stand marked -/
def standing (x : Seen F) : Finset (Rd n) := Finset.univ.filter fun i => x.reads i = true

/-- the bill for drawing what stands marked, less half of the full bill -/
noncomputable def net (eps : ℝ) (x : Seen F) : ℝ := eps * (standing x).card - eps * (2 * n) / 2

noncomputable def number (P : List (Seen F)) : Fin n → ℂ := famNum (P.map Seen.reads)

def readsOf (G : List (List (Seen F))) : List (List (Outs n)) := G.map (List.map Seen.reads)

noncomputable def densityOf (G : List (List (Seen F))) : Matrix (Fin n) (Fin n) ℂ := rho (readsOf G)

variable (F) in
/-- a state: families kept apart, not all of them nought -/
abbrev State : Type := {G : List (List (Seen F)) // ∃ P ∈ G, number P ≠ 0}

def State.kept (G : State F) : Kept n := ⟨readsOf G.1, by obtain ⟨P, hP, h⟩ := G.2; exact ⟨_, List.mem_map_of_mem hP, h⟩⟩

variable (F) in
/-- **What is asked of a context:** its own steps can do the common knock, and nothing rests in it but the numbers -/
structure InClass : Prop where
  knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1
  onePiece : OnePiece (holdsIn F)

end APFSib.ItsOwnStates
