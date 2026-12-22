/-
name: APFAuditor_the_linked_runs_bill_less_half_the_whole_bill_over_its_copies_and_its_reference_is_the_newer_loops_table_entry
title: The linked run's bill less half the whole bill, over its copies and its reference, is the newer loop's table entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 288, Closet 77380bd96, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. costScore: a family's completed score is its bill less half of its whole bill.
 2. fromWhole: the run of row 4251 is allowed; and its bill, less half of the cost of the whole reading at that width, over the copies, the reference
    and epsilon, is exactly the entry of the newer loop in the table of completed scores.
note: The Auditor: no bound on the joint cost of separate experiments is inferred. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_prepare_run_an_old_loop_take_the_free_way_to_a_newer_one_test_in_place_and_draw_is_one_allowed_run_with_the_newer_loops_own_bill
import Theorems.Thm_APFBuilder_K3s_loops_are_made_of_full_runs_from_the_seat_on_the_same_rings_each_at_no_more_than_the_whole_bill_and_so_is_the_later_test_that_sees_a_turn
import Definitions.Def_APFAuditor_TheClosingTestDoneInPlaceAndTheWholeRunFromTheSeatByWayOfAnOlderLoop

set_option autoImplicit false

namespace APFAuditor.Trial288

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant Filter

open APFSib.OneContextMadeFiner

variable {n : ℕ} (S : ℕ → List (List (RMove n))) (T : Outs n → List (Hold n)) (hT : ∀ q, Tests (T q) q)
    (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hT in
theorem costScore (A : List (List (RMove n))) (o p : Outs n) :
    runScore (e : ℝ) T [o] A [p] =
      (e : ℝ) * (((A.map fun w => (marked (doneTo (holdsOf w ++ T o) p)).card).sum : ℕ) : ℝ) -
      (e : ℝ) * (2 * ((A.length * n : ℕ) : ℝ)) / 2 := by
  rw [APFBuilder.LoopRuns622.a_familys_score_is_a_sum_of_full_runs e T hT]
  induction A with
  | nil => simp
  | cons w A ih =>
    rw [List.map_cons, List.sum_cons, ih, APFAuditor.Fixed284.entry_eq,
      runScore, show endsOf T [o] [w] [p] = [doneTo (holdsOf w ++ T o) p] by simp [endsOf],
      of_one_it_is_the_bill_less_half_the_whole, List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    ring

include hC hT in
theorem fromWhole (he : 0 < e) (pos : ∀ i, 1 ≤ (S i).length)
    (o p : Outs n) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) (L : ℕ) :
    let g := rings n (size S k)
    let W := testWord (route S T o p hi hj) (kept_at S T o p j k)
    CtM m e C g (seatM m g) ⟨g,W⟩ ∧
    ((calibration e g (resource g ⟨g,W⟩) : ℝ) -
      (calibration e g (resource g (whole g).val) : ℝ)/2) /
      ((times' S j k : ℝ) * ((e : ℝ) * L)) =
      APFSib.K3OnTheOccupant.table n (turnOf L (S j)) o p := by
  intro g W
  have r := complete S T m e C hC o p hi hj
  have h : 0 < (e : ℝ) := by exact_mod_cast he
  have c : (times' S j k : ℝ) ≠ 0 := by
    have hc : 0 < times' S j k := times_pos S pos hj
    positivity
  refine ⟨r.2.1, ?_⟩
  unfold W g
  rw [r.2.2.2.1, r.2.2.2.2, the_table_is_read_off_completed_scores _ h T hT,
      costScore T hT e]
  conv_rhs => rw [← mul_div_mul_left _ _ c]
  generalize ((S j).map fun w => (marked (doneTo (holdsOf w ++ T o) p)).card).sum = z
  push_cast
  congr 1
  ring

end APFAuditor.Trial288
