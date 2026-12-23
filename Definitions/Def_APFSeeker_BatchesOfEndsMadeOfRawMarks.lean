/-
name: APFSeeker_BatchesOfEndsMadeOfRawMarks
title: Batches of ends made of raw marks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 373 (Closet seeker/373), 23 December 2026, 14:33. The part that quotes the tree is left out and the module quoted is used in its place. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: RawBatch, readRaw, readList. With their reference counts.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_HeldRingsMadeOfMarksTheOriginalMemoryAsTwoOfThemAndWhatItIsForWiresToRunAHold
import Theorems.Thm_APFBuilder_whatever_the_held_rings_are_made_of_what_can_follow_is_read_off_their_outputs_and_the_records_kept_and_the_common_knock_leaves_the_object_as_it_is
import Theorems.Thm_APFSeeker_The_reference_members_of_370_are_the_idle_runs_of_a_K2_question_between_the_ends_that_match_once_in_the_same_order_so_the_question_keeps_their_count_already
import Theorems.Thm_APFSib_whatever_the_held_rings_of_two_rebuilt_occupants_are_made_of_at_each_number_of_rings_their_objects_are_the_same_set_of_continuation_profiles

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw373

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g)

/-- Every entry uses actual held marks. The positive reference count is kept. -/
abbrev RawBatch (n : ℕ) := List (ofMarks.X n) × {l : ℕ // 0 < l}

def readRaw (x : ofMarks.X n) : Outs n := readAgainst (ofMarks.outs n x)

def readList (p : RawBatch n) : Batch n := (p.1.map readRaw, p.2)

end Seeker.Raw373
