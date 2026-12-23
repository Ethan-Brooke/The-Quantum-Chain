/-
name: APFSeeker_In_a_merged_run_made_from_the_seat_the_reference_of_370_costs_its_raw_price_and_the_measured_signal_over_that_price_is_the_comparison
title: In a merged run made from the seat the reference of 370 costs its raw price, and the measured signal over that price is the comparison
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 372 (Closet seeker/372), 23 December 2026, 14:15. The two files that quote the tree are left out and the modules quoted are used in their place. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. amount, established, total: the bill and the measured value.
 2. fromSeatPaid: the run from the seat, and a paid reread of each drawn address.
 3. rawReference, comparison: the two parts of 370.
note: P11 stays counted. The rebuilt context is meant, with its reference ring. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheSignalAndTheReferenceOf370AsMembersOfAMergedRun
import Theorems.Thm_APFSeeker_One_ordered_list_of_twenty_eight_comparisons_gives_a_quarter_or_a_third_by_where_the_signal_ends_and_the_reference_begins_so_no_function_of_the_bare_list_gives_it
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_every_merged_score_is_one_run_with_one_bill_when_the_members_are_held_side_by_side_on_rings_of_their_own
import Theorems.Thm_APFVoid_in_Sibs_one_run_each_members_whole_end_is_recovered_from_its_place_in_the_finished_output_and_the_order_of_the_members_changes_one_paid_answer
import Theorems.Thm_APFVoid_in_Sibs_one_run_an_opposite_pair_adds_nothing_to_the_measured_bill_and_like_members_add_and_a_paid_reread_tells_the_two_orders_of_a_pair_apart
import Definitions.Def_APFSeeker_TwoCasesWithOneListOfComparisons
import Definitions.Def_APFSib_ManyReadingsHeldSideBySideOnRingsOfTheirOwnAndTheOneRunThatDoesThemAll
import Definitions.Def_APFVoid_TheEndOfEachMemberReadByItsPlaceInTheFinishedOutput
import Definitions.Def_APFVoid_TheMergedRunOfManyMembersItsMeasuredBillAndAPairInEitherOrder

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

theorem amount (L : Members n) :
    price δ L = measured δ L + (δ : ℝ) * width L := by
  rw [price,wholeBill,measuredValue]
  generalize (marked (finish L)).card = r
  rw [width,rings_eq]
  push_cast
  ring

theorem established (E P : List (Outs n)) (w : List (RMove n)) :
    measured δ (membersOf T E [w] P) = runScore (δ : ℝ) T E [w] P := by
  rw [measuredValue,marked_finish,runScore,family_by_marks,← membersOf_ends,List.length_map,List.map_map]
  rfl

include hC in
theorem fromSeatPaid (L : Members n) :
    CtM m δ C (width L) (seatM m (width L)) ⟨_,merged L⟩ ∧
    (∀ i : Rd (width L), CtM m δ C (width L) (seatM m (width L))
      ⟨_,(merged L).append (.single (.draw i))⟩ ↔ finish L i = true) ∧
    Astra.OriginalMergeScope.blocks n L.length (finish L) =
      L.map (fun b => doneTo b.1 b.2) := by
  have card : (marked (finish L)).card ≤ 2 * width L := by
    simpa [Rd,mul_comm] using Finset.card_le_univ (marked (finish L))
  have fits : δ * (marked (finish L)).card ≤ C (width L) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card) (show 0 ≤ δ from bot_le)) (hC _)
  obtain ⟨y,go,_,_⟩ := completed m L
  refine ⟨⟨⟨y,go⟩,?_⟩, reread m δ C L fits,?_⟩
  · rwa [wholeBill]
  · rw [← the_members_run_side_by_side, Astra.OriginalMergeScope.recover]

include hC hT

theorem total (E P : List (Outs n)) (w : List (RMove n)) :
    runScore (δ : ℝ) T E [w] P = readings m δ C P E w := by
  -- Direct marked counts. Sib's ends_read goes through score, which unfolds to twoEnded.
  have z : familyReading (δ : ℝ) ([] : List (Outs n)) = 0 := by simp [familyReading, oriented]
  have one : ∀ e, familyReading (δ : ℝ) (P.map fun p => doneTo (holdsOf w ++ T e) p) =
      (P.map fun p => paidMax m δ C p w e - (δ : ℝ) * n).sum := by
    intro e
    induction P with
    | nil => simpa using z
    | cons p P ih =>
      rw [List.map_cons, ← List.singleton_append, families_side_by_side_add, ih,
        List.map_cons, List.sum_cons, of_one_it_is_the_bill_less_half_the_whole,
        doneTo_append, what_reads_marked_at_the_end _ _ _ (hT e), paid_eq m δ C hC, calibration_eq]
      ring
  unfold runScore readings
  induction E with
  | nil => simpa [endsOf] using z
  | cons e E ih =>
    have split : endsOf T (e :: E) [w] P =
        (P.map fun p => doneTo (holdsOf w ++ T e) p) ++ endsOf T E [w] P := by simp [endsOf]
    rw [split, families_side_by_side_add, one, ih]
    rfl

theorem rawReference (j : Rd n) (p e : Batch n) :
    price δ (reference T j p e) = referenceBill m δ C j p e := by
  rw [amount,reference,established,total m δ C hC T hT,width,rings_eq,membersOf_length,
    meter m δ C hC]
  simp [readings, List.map_replicate, List.sum_replicate, nsmul_eq_mul, tap m δ C hC]
  ring

theorem comparison (j : Rd n) (w : List (RMove n)) (p e : Batch n) :
    measured δ (signal T w p e) / price δ (reference T j p e) = compareAt m δ C j w p e := by
  rw [signal,established,total m δ C hC T hT,rawReference m δ C hC T hT,compareAt]

end Seeker.Find372
