/-
name: APFBuilder_TheRawStatesOfTheOccupantWithTheirFormsAndWhatAFamilyOfThemIsToTheCompletedScores
title: The raw states of the occupant with their forms and what a family of them is to the completed scores
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, K2 with its carrier said (Closet builder/671), 23 December 2026, after Seeker 374 and 375. Research, carried under record 196.
status: definitions only.
statement: in words.
 Defined here: ToldAlike, Carrier, carried, Raw, ringsOf, rawForm, rawReading, rawScore, combined. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_K2_to_K5_and_the_closing_theorem_are_proved_on_the_rebuilt_occupant_with_the_rule_for_what_follows_a_kept_record_left_open_and_the_five_on_the_tree_are_had_from_them
import Theorems.Thm_APFSib_At_any_numbers_at_all_the_two_ended_score_is_the_only_reading_real_linear_at_both_ends_and_between_them_that_is_the_bill_of_every_family_of_runs
import Theorems.Thm_APFSeeker_Two_inputs_agree_in_every_comparison_with_themselves_after_every_represented_run_exactly_when_they_differ_by_one_common_unit_number
import Theorems.Thm_APFSib_merging_as_families_side_by_side_with_no_record_of_which_was_which_and_K1_as_Paper_5_asks_it_on_the_merged_score_run_on_the_rebuilt_occupant
import Definitions.Def_APFBuilder_TheFormsTheStatesOfAContextDrawAsItsObjects
import Theorems.Thm_APFBuilder_Drawn_in_marks_with_a_side_left_open_beside_each_reading_two_states_with_no_record_kept_are_one_object_by_B01_exactly_when_the_algebra_makes_their_forms_one

set_option autoImplicit false

namespace APFBuilder.RawCarrier

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K1FromTheTable APFBuilder.K1Closed APFBuilder.StatesAsForms APFBuilder.AnyRule LawsOfForm Matrix

variable {n : ℕ}

/-- Two families are told alike when every completed score of them is alike: against every family of tests, after every family of runs. -/
def ToldAlike (e : ℝ) (T : Outs n → List (Hold n)) (P P' : List (Outs n)) : Prop :=
  ∀ (E : List (Outs n)) (S : List (List (RMove n))), runScore e T E S P = runScore e T E S P'

/-- **The carrier:** what a prepared family is to the completed scores, and nothing more. -/
def Carrier (e : ℝ) (T : Outs n → List (Hold n)) := Quot (ToldAlike e T)

/-- what a family puts on the carrier -/
def carried (e : ℝ) (T : Outs n → List (Hold n)) (P : List (Outs n)) : Carrier e T := Quot.mk _ P

/-- a raw state of the occupant: no record is kept -/
abbrev Raw (m : Made) (n : ℕ) := {x : StM m n // x.2 = ∅}

/-- the rings of a raw state -/
def ringsOf (m : Made) (n : ℕ) (x : Raw m n) : Outs (n + 1) := m.outs n x.1.1

/-- **The raw form** a raw state draws: record 270's object -/
def rawForm (m : Made) (n : ℕ) (x : Raw m n) : OfTheForms.Object (ringsOf m n) := OfTheForms.drawn _ x

/-- how a raw state reads against ring 0 -/
def rawReading (m : Made) (n : ℕ) (x : Raw m n) : Outs n := readAgainst (ringsOf m n x)

variable (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- K1's score of one raw state tested by another: the bill of the completed run, less half of the whole bill -/
noncomputable def rawScore (e : ℝ) (T : Outs n → List (Hold n)) (m : Made) (y x : Raw m n) : ℝ := runScore e T [rawReading m n y] [[]] [rawReading m n x]

/-- a combination of raw states, and the same combination of the numbers of their forms -/
noncomputable def combined (m : Made) (n : ℕ) : (Raw m n →₀ ℝ) →ₗ[ℝ] (Fin n → ℂ) := Finsupp.linearCombination ℝ fun x => phases (rawReading m n x)

end APFBuilder.RawCarrier
