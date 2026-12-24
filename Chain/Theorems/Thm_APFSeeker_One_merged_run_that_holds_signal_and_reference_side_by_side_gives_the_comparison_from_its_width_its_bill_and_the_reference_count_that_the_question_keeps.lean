/-
name: APFSeeker_One_merged_run_that_holds_signal_and_reference_side_by_side_gives_the_comparison_from_its_width_its_bill_and_the_reference_count_that_the_question_keeps
title: One merged run that holds signal and reference side by side gives the comparison from its width, its bill and the reference count that the question keeps
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 372 (Closet seeker/372), 23 December 2026, 14:15. The two files that quote the tree are left out and the modules quoted are used in their place. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. widths, one: the count of the reference is all that is added.
 2. paid, witness: one word and one bill, with a quarter at a count of eight and a third at nine.
note: P11 stays counted. The bare word cannot say which question was asked. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_SignalAndReferenceInOneRunAndTheNumberReadOfIt
import Theorems.Thm_APFSeeker_The_numbers_had_from_original_launches_are_the_completed_scores_of_370_and_once_signal_and_reference_are_joined_the_two_cases_have_the_same_instructions_in_one_order
import Definitions.Def_APFSeeker_TheUsualTestsAndTheComparisonFromTheTwoRooms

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

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371

open APFOne (gTwo cap)

variable {n : ℕ} (m : Made) (δ : NNReal) (C : ℕ → NNReal)

variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g)

theorem widths (j : Rd n) (w : List (RMove n)) (p e : Batch n) :
    width (group j w p e) =
      width (signal ordinary w p e) + (p.2.val * e.2.val) * n := by
  unfold group reference
  simp only [width,rings_eq,List.length_append,membersOf_length,List.length_replicate,
    List.length_cons,List.length_nil]
  ring

include m hC

theorem one (j : Rd n) (w : List (RMove n)) (p e : Batch n) :
    decode δ n (p.2.val * e.2.val) (width (group j w p e)) (price δ (group j w p e)) =
      compareAt m δ C j w p e := by
  have unit : price δ (reference ordinary j p e) = (δ : ℝ) * (↑(p.2.val * e.2.val) : ℝ) := by
    rw [rawReference m δ C hC ordinary every_reading_has_a_test,meter m δ C hC,Nat.cast_mul,mul_assoc]
  rw [decode,widths,← comparison m δ C hC ordinary every_reading_has_a_test]
  unfold group
  rw [joined,unit,amount δ (signal ordinary w p e)]
  push_cast
  ring

theorem paid (B : NNReal) (ok : 5 ≤ cap B gTwo) (j : Rd n) (w : List (RMove n))
    (p e : Batch n) :
    let L := group j w p e
    CtM m δ C (width L) (seatM m (width L)) ⟨_,merged L⟩ ∧
    (∀ i : Rd (width L), CtM m δ C (width L) (seatM m (width L))
      ⟨_,(merged L).append (.single (.draw i))⟩ ↔ finish L i = true) ∧
    decode δ n (p.2.val * e.2.val) (width L) (price δ L) = scoreOf (pulse B) δ j w p e := by
  intro L
  have f := fromSeatPaid m δ C hC L
  exact ⟨f.1,f.2.1,(one m δ C hC j w p e).trans
    (agrees (pulse B) δ m C hC (fun x y => (detected B ok x y).1) j w p e).2.2.2.symm⟩

/-- Equal contexts, equal full words and one bill. Vary only r. -/
theorem witness (B : NNReal) (ok : 5 ≤ cap B gTwo) (hd : 0 < δ) :
    let L := group axis [] pA eA
    L = group axis [] pB eB ∧ width L = 24 ∧ price δ L = 18 * (δ:ℝ) ∧
    decode δ 2 8 (width L) (price δ L) = 1/4 ∧
    decode δ 2 9 (width L) (price δ L) = 1/3 := by
  intro L
  obtain ⟨a,b,_,_,_,_⟩ := casesPaid m δ C hC B ok hd
  have ⟨_,_,c,d⟩ := twoScores (pulse B) (fun x y => (detected B ok x y).1) δ hd
  refine ⟨sameInstructions ordinary,rfl,?_,?_,?_⟩
  · unfold L group
    rw [joined,a,b]
    ring
  · exact (paid m δ C hC B ok axis [] pA eA).2.2.trans c
  · exact (paid m δ C hC B ok axis [] pB eB).2.2.trans d

end Seeker.Find372
