/-
name: APFAuditor_prepare_run_an_old_loop_take_the_free_way_to_a_newer_one_test_in_place_and_draw_is_one_allowed_run_with_the_newer_loops_own_bill
title: Prepare, run an old loop, take the free way to a newer one, test in place and draw is one allowed run, with the newer loop's own bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 288, Closet 77380bd96, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For any two loops already held in one context of Sib's tower (rows 4229 to 4237), from the seat.
 1. testInPlace, endReading: the closing test done in place after the loop reads as the whole test of the newer loop.
 2. complete: the whole word is one run and is allowed. It draws just what then reads marked, and every other output is read unmarked. What it keeps is
    what the newer loop's own completed test keeps, and its bill and the whole bill are that test's, copy for copy.
note: The Auditor: the way is run before any drawing, with an empty book. The growth in width is an inclusion of contexts, and never a step of a run. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheClosingTestDoneInPlaceAndTheWholeRunFromTheSeatByWayOfAnOlderLoop
import Theorems.Thm_APFSib_any_loops_are_one_context_made_finer_and_every_turn_of_a_ring_is_had_by_one_context_made_finer_whose_loops_turn_that_ring_alone
import Definitions.Def_APFSib_WhatItIsForLoopsTakenOneAfterAnotherToBeOneContextMadeFiner

set_option autoImplicit false

namespace APFAuditor.Trial288

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant Filter

open APFSib.OneContextMadeFiner

variable {n : ℕ} (S : ℕ → List (List (RMove n))) (T : Outs n → List (Hold n))

private theorem zipTest (l : List (Hold n)) (p : Outs n) (W : List (List (RMove n))) :
    List.zipWith (fun (_ : List (RMove n)) q => doneTo l q) W (W.map fun w => doneTo (holdsOf w) p) =
    W.map fun w => doneTo (holdsOf w ++ l) p := by
  induction W with
  | nil => rfl
  | cons w W ih => rw [List.map_cons, List.zipWith_cons_cons, ih, List.map_cons, doneTo_append]

theorem testInPlace (o p : Outs n) {j k : ℕ} (hj : j ≤ k) :
    doneTo (ask S T o hj) (doneTo (holdsOf (stage S j k)) (many p (size S k))) =
    doneTo (tested S T o j k) (many p (size S k)) := by
  apply members_tell_all
  rw [ask, heldIn_members, stage_does S hj, on_one_preparation, zipTest,
    tested, dif_pos hj, on_one_preparation]

theorem endReading (o p : Outs n) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    doneTo (route S T o p hi hj) (fun _ => true) =
      doneTo (tested S T o j k) (many p (size S k)) := by
  rw [route, doneTo_append, doneTo_append, doneTo_append]
  change doneTo _ (doneTo _ (doneTo _ ((fromSeat (many p (size S k))).act (fun _ => true)))) = _
  rw [every_reading_is_reached_from_the_seat, the_way_leads_there, testInPlace]

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC in
theorem complete (o p : Outs n) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    let g := rings n (size S k)
    let l := route S T o p hi hj
    let D := kept_at S T o p j k
    (∃ z y : StM m g, z.2 = ∅ ∧ Executes (stepM m) (after l (Word.nil g)) (seatM m g) z ∧
      Executes (stepM m) (testWord l D) (seatM m g) y ∧ y.2 = D ∧
      ∀ a, a ∉ D → readAgainst (m.outs g y.1) a = false) ∧
    CtM m e C g (seatM m g) ⟨g, testWord l D⟩ ∧
    resource g ⟨g, testWord l D⟩ = resource g (test_at S T o p j k) ∧
    calibration e g (resource g ⟨g, testWord l D⟩) =
      (times' S j k : NNReal) * (e * (((S j).map fun w => (marked (doneTo (holdsOf w ++ T o) p)).card).sum : ℕ)) ∧
    calibration e g (resource g (whole g).val) =
      (times' S j k : NNReal) * (e * (2 * ((S j).length * n) : ℕ)) := by
  intro g l D
  have ex := the_completed_run m e C hC l (seatM m g) rfl
  have eq : marked (doneTo l (readAgainst (m.outs g (seatM m g).1))) = D := by
    rw [show readAgainst (m.outs g (seatM m g).1) = fun _ => true from funext (seatM_reads m g)]
    unfold l
    rw [endReading]
    rfl
  dsimp only at ex
  rw [eq] at ex
  have keys : resource g ⟨g, testWord l D⟩ = resource g (test_at S T o p j k) := by
    unfold resource
    rw [kept_is_drawn, kept_is_drawn, test_at, testWord_draws, testWord_draws]
  refine ⟨ex.1, ex.2.1, keys, ?_⟩
  rw [keys]
  exact the_bill_is_the_same_for_each_copy S T e o p hj

end APFAuditor.Trial288
