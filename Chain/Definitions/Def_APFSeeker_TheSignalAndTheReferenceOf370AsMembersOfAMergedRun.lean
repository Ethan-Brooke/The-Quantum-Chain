/-
name: APFSeeker_TheSignalAndTheReferenceOf370AsMembersOfAMergedRun
title: The signal and the reference of 370 as members of a merged run
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 372 (Closet seeker/372), 23 December 2026, 14:15. The two files that quote the tree are left out and the modules quoted are used in their place. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: signal, reference, price. And the raw price of a list of members.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoCasesWithOneListOfComparisons
import Definitions.Def_APFSib_ManyReadingsHeldSideBySideOnRingsOfTheirOwnAndTheOneRunThatDoesThemAll
import Definitions.Def_APFVoid_TheEndOfEachMemberReadByItsPlaceInTheFinishedOutput
import Definitions.Def_APFVoid_TheMergedRunOfManyMembersItsMeasuredBillAndAPairInEitherOrder
import Theorems.Thm_APFSeeker_One_ordered_list_of_twenty_eight_comparisons_gives_a_quarter_or_a_third_by_where_the_signal_ends_and_the_reference_begins_so_no_function_of_the_bare_list_gives_it
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_every_merged_score_is_one_run_with_one_bill_when_the_members_are_held_side_by_side_on_rings_of_their_own
import Theorems.Thm_APFVoid_in_Sibs_one_run_each_members_whole_end_is_recovered_from_its_place_in_the_finished_output_and_the_order_of_the_members_changes_one_paid_answer
import Theorems.Thm_APFVoid_in_Sibs_one_run_an_opposite_pair_adds_nothing_to_the_measured_bill_and_like_members_add_and_a_paid_reread_tells_the_two_orders_of_a_pair_apart

set_option autoImplicit false

noncomputable section

namespace Seeker.Find372

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread

variable {n : ℕ} (m : Made) (δ : NNReal) (C : ℕ → NNReal)

variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g)

variable (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

def signal (w : List (RMove n)) (p e : Batch n) := membersOf T e.1 [w] p.1

def reference (j : Rd n) (p e : Batch n) :=
  membersOf T (List.replicate e.2.val (oneMatch j)) [[]] (List.replicate p.2.val (high n))

def price (L : Members n) : ℝ :=
  (calibration δ (width L) (resource (width L) ⟨_,merged L⟩) : ℝ)

include hC hT

end Seeker.Find372
