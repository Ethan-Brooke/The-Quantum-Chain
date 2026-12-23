/-
name: APFSib_the_signed_count_of_a_ring_is_the_signed_comparison_of_Paper_10_and_the_count_now_with_the_count_after_a_knock_is_its_first_jet
title: The signed count of a ring is the signed comparison of Paper 10, and the count now with the count after a knock is its first jet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, literature review 3, Closet 16d429704, 22 December 2026, on the author's word to him of 11:40, "Let's do a lot review here to ground ourselves properly";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Paper 10's own typed comparison, first jet and quarter turn (row 362), read on one held ring.
 1. the_signed_count_is_Paper_10s_comparison: of how many first outputs are unmarked with how many are marked.
 2. what_the_comparison_leaves_out_is_the_common_part: one marked beside one unmarked changes nothing; and it is nought exactly when as many are marked
    as not.
 3. Paper_10s_first_jet_of_a_ring: the first jet of the count as the ring is turned is the count now and the count after one knock.
 4. a_knock_is_Paper_10s_quarter_turn_run_backward.
note: The rate is a rate in the angle. No clock is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_HowManyFirstOutputsAreUnmarkedHowManyAreMarkedAndTheSignedCountAsTheRingIsTurned
import Theorems.Thm_APFSib_one_rings_signed_count_and_its_rate_of_change_settle_its_number_loops_turn_it_through_the_circle_to_any_fineness_and_a_later_test_sees_every_such_turn
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper10.FirstJetGeometry APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie

open APFPaper1.RecordOccupant APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords

open APFSib.K1OnNRings APFSib.K2Readout APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence

open APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments

open APFSib.K1FromTheTable APFSib.K2OnTallies Matrix APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **1. The signed count is Paper 10's signed comparison,** of the unmarked with the marked. -/
theorem the_signed_count_is_Paper_10s_comparison (r : Fin n) (P : List (Outs n)) :
    signedCount r P = signedComparison ((unmarked r P : ℝ), (marked r P : ℝ)) := by
  induction P with
  | nil => simp [signedCount, unmarked, marked, signedComparison]
  | cons p P ih =>
      simp only [signedCount, unmarked, marked, signedComparison, LinearMap.sub_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
      rw [ih]; cases h : p (r, false) <;> simp [signOf, h] <;> ring

/-- **2. What it leaves out is the common part, and nothing else.** One marked drawn beside one unmarked changes nothing; and
the comparison is nought exactly when as many are marked as not. -/
theorem what_the_comparison_leaves_out_is_the_common_part (r : Fin n) :
    (∀ (P : List (Outs n)) (p q : Outs n), p (r, false) = false → q (r, false) = true →
      signedCount r (p :: q :: P) = signedCount r P) ∧
    ∀ P : List (Outs n), signedCount r P = 0 ↔ unmarked r P = marked r P := by
  refine ⟨fun P p q hp hq => ?_, fun P => ?_⟩
  · simp [signedCount, signOf, hp, hq]
  · rw [the_signed_count_is_Paper_10s_comparison]
    simp only [signedComparison, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply, sub_eq_zero]
    exact Nat.cast_inj

/-- **3. Paper 10's first jet of that curve** is the count now and the count after one knock. -/
theorem Paper_10s_first_jet_of_a_ring (r : Fin n) (P : List (Outs n)) :
    firstJet (turning r P) = (signedCount r P, signedCount r (P.map cknock)) := by
  obtain ⟨-, d, z⟩ := (the_first_jet_of_a_ring r).1 P
  exact Prod.ext z d.deriv

/-- **4. One knock is Paper 10's quarter turn run backward.** -/
theorem a_knock_is_Paper_10s_quarter_turn_run_backward (r : Fin n) (P : List (Outs n)) :
    quarterTurn (firstJet (turning r (P.map cknock))) = firstJet (turning r P) := by
  have two : signedCount r ((P.map cknock).map cknock) = - signedCount r P := by
    rw [signed_count_is_shown, signed_count_is_shown, famNum_knocked, famNum_knocked]
    simp [shown]; ring
  rw [Paper_10s_first_jet_of_a_ring, Paper_10s_first_jet_of_a_ring, two]
  simp [quarterTurn]

end APFSib.K3OnTheOccupant
