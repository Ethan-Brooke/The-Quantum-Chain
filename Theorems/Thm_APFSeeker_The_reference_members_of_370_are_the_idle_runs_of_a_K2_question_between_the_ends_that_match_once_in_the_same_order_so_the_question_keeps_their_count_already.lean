/-
name: APFSeeker_The_reference_members_of_370_are_the_idle_runs_of_a_K2_question_between_the_ends_that_match_once_in_the_same_order_so_the_question_keeps_their_count_already
title: The reference members of 370 are the idle runs of a K2 question between the ends that match once, in the same order, so the question keeps their count already
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 372 (Closet seeker/372), 23 December 2026, 14:15. The two files that quote the tree are left out and the modules quoted are used in their place. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. sameReference: the two lists are one.
 2. questionBill: the unit times the count.
note: P11 stays counted. It does not turn the share of K2, or the last denominator of K5, into the test of 370. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_One_merged_run_that_holds_signal_and_reference_side_by_side_gives_the_comparison_from_its_width_its_bill_and_the_reference_count_that_the_question_keeps
import Definitions.Def_APFSeeker_SignalAndReferenceInOneRunAndTheNumberReadOfIt
import Definitions.Def_APFSib_AQuestionsOwnReferenceWhatIsPaidAndReturnedAgainstItAndItsEffect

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

private theorem copies {α β : Type} (k l : ℕ) (x : α) (f : α → List β) (b : β)
    (h : f x = List.replicate k b) :
    (List.replicate l x).flatMap f = List.replicate (k * l) b := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ,List.flatMap_cons,h,ih,Nat.mul_succ,Nat.add_comm,List.replicate_add]

/-- Exactly the K2 reference list, between 370's one-agreement endpoints.
    The members including their preparations and test holds coincide, in order. -/
theorem sameReference (T : Outs n → List (Hold n)) (j : Rd n) (p e : Batch n) :
    reference T j p e =
      membersOf T [oneMatch j] (APFSib.K2FixedClose.reference n (p.2.val * e.2.val)) [high n] := by
  unfold reference membersOf APFSib.K2FixedClose.reference
  rw [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  trans List.replicate (p.2.val * e.2.val) (T (oneMatch j),high n)
  · apply copies
    simp [List.map_replicate,holdsOf]
  · symm
    simpa only [Nat.one_mul] using
      (copies 1 (p.2.val * e.2.val) ([] : List (RMove n))
        (fun w => [high n].map fun p => (holdsOf w ++ T (oneMatch j),p))
        (T (oneMatch j), high n) rfl)

include m hC in
theorem questionBill (j : Rd n) (p e : Batch n) :
    price δ (membersOf ordinary [oneMatch j]
      (APFSib.K2FixedClose.reference n (p.2.val * e.2.val)) [high n]) =
      (δ : ℝ) * (↑(p.2.val * e.2.val) : ℝ) := by
  rw [← sameReference,rawReference m δ C hC ordinary every_reading_has_a_test,
    meter m δ C hC,Nat.cast_mul,mul_assoc]

end Seeker.Find372
