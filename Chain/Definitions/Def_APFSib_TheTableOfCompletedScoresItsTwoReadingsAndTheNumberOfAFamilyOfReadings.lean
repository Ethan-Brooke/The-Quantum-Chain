/-
name: APFSib_TheTableOfCompletedScoresItsTwoReadingsAndTheNumberOfAFamilyOfReadings
title: The table of completed scores, its two readings, and the number of a family of readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (K1 packet, file 7, commit 1398fe017), 21 December 2026, 23:00 Pacific; on the author's word to her,
 22:55: "we have the table, that note is old, go find it and correct the note"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. table: the completed scores of tests with preparations. byTests, byPreparations: formal combinations of one side, read by the
    other. famNum: the number of a family of readings drawn side by side.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_a_familys_tally_is_the_one_reading_of_its_ways_under_which_a_member_reads_as_its_own_ways_and_families_drawn_side_by_side_add_so_19_November_09_43_follows
import Theorems.Thm_APFSib_K1_on_records_of_tallies_K1s_table_on_records_with_the_occupants_knock_gives_the_hermitian_product_of_tallies_numbers_without_the_raw_forms_matrices
import Definitions.Def_APFSib_AContextOfHeldRingsWhatARecordAllowsAFamilyThatIsEverythingAndWhatK1AsksOfAScore
import Theorems.Thm_APFSib_in_a_context_of_held_rings_all_it_tells_apart_is_read_off_its_rings_against_one_of_them_and_an_occupant_of_B06_there_has_K1s_typed_form_on_its_own_records

set_option autoImplicit false

namespace APFSib.K1FromTheTable

open APFPaper5.K1 APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K1OnRecordsOfTallies APFOccupant.AnyRings

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K1Finish APFBuilder.K1OnHeldRings

open APFSib.MobiusOccupant.ContextHoldReach

variable {n : ℕ}

/-- The table of completed scores, `tests × preparations`, each entry a real number. Nothing else is given. -/
noncomputable def table (c : ℝ) (r : Fin n) (v w : List (RMove n)) : ℝ := c * wordScore r v w

/-- Formal real combinations of preparations, read by every test in the table. -/
noncomputable def byTests (c : ℝ) (r : Fin n) : (List (RMove n) →₀ ℝ) →ₗ[ℝ] (List (RMove n) → ℝ) :=
  Finsupp.linearCombination ℝ fun w v => table c r v w

/-- Formal real combinations of tests, read by every preparation in the table. -/
noncomputable def byPreparations (c : ℝ) (r : Fin n) : (List (RMove n) →₀ ℝ) →ₗ[ℝ] (List (RMove n) → ℝ) :=
  Finsupp.linearCombination ℝ fun v w => table c r v w

/-- The number of a family of readings drawn side by side: the sum of its members' numbers. -/
noncomputable def famNum (f : List (Outs n)) : Fin n → ℂ := (f.map phases).sum

end APFSib.K1FromTheTable
