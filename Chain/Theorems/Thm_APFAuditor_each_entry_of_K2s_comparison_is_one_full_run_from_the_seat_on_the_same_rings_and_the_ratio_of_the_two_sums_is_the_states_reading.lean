/-
name: APFAuditor_each_entry_of_K2s_comparison_is_one_full_run_from_the_seat_on_the_same_rings_and_the_ratio_of_the_two_sums_is_the_states_reading
title: Each entry of K2's comparison is one full run from the seat, on the same rings, and the ratio of the two sums is the state's reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 284, Closet auditor branch commit a9cab23da, 22 December 2026, in answer to Sib 661 and MSG builder 618; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the rebuilt occupant:
 1. entire: for every test q, run w and preparation p, one word from the seat prepares p, does w, turns to q, and draws what then reads marked. It
    runs; its book is empty until it draws, and then holds just what was drawn; nothing more reads marked; it is inside the capacity; and it pays
    epsilon for each output drawn.
 2. entry_eq: its bill, less half of the whole bill, is the completed score of q, w and p.
 3. compareBills: for a merged preparation P and a family S, against a fixed reference of L runs that do nothing, the sum of these entries for the
    reference with S, over the sum for the reference with itself, is what the question returns (row 4157), and is the state's reading of its
    effect. The second sum is above nought.
note: The Auditor: every entry uses the same n, the same occupant and the same price, so no larger context is needed. The trials are fresh complete launches, and they are not said to fit one whole bill together. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheFullWordOfOneEntryFromTheSeatWhatItDrawsWhatItPaysAndTheTableOfAFamily
import Theorems.Thm_APFBuilder_K2_on_the_rebuilt_occupant_with_effects_read_of_one_run_at_a_time_so_what_is_returned_is_of_the_classes_and_made_of_completed_bills
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_every_merged_score_is_one_run_with_one_bill_when_the_members_are_held_side_by_side_on_rings_of_their_own
import Definitions.Def_APFBuilder_TheBillOfOneCompletedRunFromOneReadingThroughARunToTheTestOfAnother
import Definitions.Def_APFSib_ManyReadingsHeldSideBySideOnRingsOfTheirOwnAndTheOneRunThatDoesThemAll

set_option autoImplicit false

namespace APFAuditor.Fixed284

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

variable {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal)
  (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
  (T : Outs n → List (Hold n)) (hT : ∀ q, Tests (T q) q)

include hC in
theorem entire (q : Outs n) (w : List (RMove n)) (p : Outs n) :
    let l := moves T q w p
    let D := selected T q w p
    (∃ z y : StM m n, z.2 = ∅ ∧ Executes (stepM m) (after l (Word.nil n)) (seatM m n) z ∧
       Executes (stepM m) (testWord l D) (seatM m n) y ∧ y.2 = D ∧
       ∀ o, o ∉ D → readAgainst (m.outs n y.1) o = false) ∧
    CtM m e C n (seatM m n) ⟨n, testWord l D⟩ ∧
    calibration e n (resource n ⟨n,testWord l D⟩) = e * D.card := by
  have a := the_completed_run m e C hC (moves T q w p) (seatM m n) rfl
  rw [show readAgainst (m.outs n (seatM m n).1) = fun _ => true from funext (seatM_reads m n)] at a
  exact a

theorem entry_eq (q : Outs n) (w : List (RMove n)) (p : Outs n) :
    entry e T q w p = runScore (e : ℝ) T [q] [w] [p] := by
  have eq : doneTo (moves T q w p) (fun _ => true) = doneTo (holdsOf w ++ T q) p := by
    change doneTo (holdsOf w ++ T q) ((fromSeat p).act fun _ => true) = _
    rw [every_reading_is_reached_from_the_seat]
  rw [entry,selected,eq,bill,testWord_draws,the_whole_reading_costs_two_epsilon_a_ring,
      runScore,show endsOf T [q] [w] [p] = [doneTo (holdsOf w ++ T q) p] by simp [endsOf],
      of_one_it_is_the_bill_less_half_the_whole]
  push_cast
  ring

include hT in
theorem compareBills (he : 0 < e) (L : ℕ) (hL : 1 ≤ L) (P : Prep n) (S : List (List (RMove n))) :
    let R := reference n L
    0 < table e T P.1 (R ++ R) ∧
    table e T P.1 (R ++ S) / table e T P.1 (R ++ R) = shareAt (e : ℝ) T L P.1 S ∧
    shareAt (e : ℝ) T L P.1 S = stateOf P (effectAt L S) := by
  intro R
  have t : ∀ A, table e T P.1 A = runScore (e : ℝ) T P.1 A P.1 := by
    intro A
    rw [APFBuilder.K2OneRun.a_familys_score_is_its_members_sum _ T hT]
    simp only [table, entry_eq]
  have a := a_question_is_the_states_reading (e : ℝ) (by exact_mod_cast he) T hT L hL P S
  rw [t,t]
  exact ⟨a.1,rfl,a.2⟩

end APFAuditor.Fixed284
