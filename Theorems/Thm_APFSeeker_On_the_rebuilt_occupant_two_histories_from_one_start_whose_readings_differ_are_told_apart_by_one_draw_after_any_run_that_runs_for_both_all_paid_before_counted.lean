/-
name: APFSeeker_On_the_rebuilt_occupant_two_histories_from_one_start_whose_readings_differ_are_told_apart_by_one_draw_after_any_run_that_runs_for_both_all_paid_before_counted
title: On the rebuilt occupant two histories from one start whose readings differ are told apart by one draw after any run that runs for both, all paid before counted
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 fits, continuation, afterAny.
note: P11 is not claimed derived and stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_On_the_rebuilt_occupant_no_fixed_run_of_holds_and_draws_that_runs_for_two_states_can_bring_different_relative_readings_to_the_same

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw376

open Seeker.Raw375

open Seeker.Raw374

open APFB01 (physicalClass PhysicalState)

open Astra.OriginalMergeScope (blocks)

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

include hC in
theorem fits {a b : ℕ} (w : Word Fr a b) :
    calibration δ a (resource a ⟨b,w⟩) ≤ C a := by
  rw [APFSib.HeldRingWorld.bill]
  have card : (drawn w).card ≤ 2*a := by
    simpa [mul_comm] using (Finset.card_le_univ (drawn w))
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card) zero_le).trans (hC a)

include hC in
theorem continuation {m : Made} {a b : ℕ} (w : Word Fr a b) {x : StM m a} {y : StM m b}
    (run : Executes (stepM m) w x y) (i : Rd b) :
    CtM m δ C a x ⟨b,w.append (.single (.draw i))⟩ ↔ visible m y i = true := by
  constructor
  · rintro ⟨⟨z,h⟩,_⟩
    obtain ⟨v,p,_,⟨_,e⟩,_⟩ := (executes_append _ _ _ _ _).mp h
    rw [uniqueEnd _ p run] at e
    exact e
  · intro hit
    exact ⟨⟨_,(executes_append _ _ _ _ _).mpr ⟨y,run,_,⟨rfl,hit⟩,rfl⟩⟩,fits δ C hC _⟩

include hC in
theorem afterAny {m : Made} {a b k : ℕ} (u v : Word Fr a b) (w : Word Fr b k)
    {base : StM m a} {x y : StM m b} {s t : StM m k}
    (a1 : Executes (stepM m) u base x) (a2 : Executes (stepM m) v base y)
    (p : Executes (stepM m) w x s) (q : Executes (stepM m) w y t)
    (diff : visible m x ≠ visible m y) :
    ∃ i : Rd k, ¬ (CtM m δ C a base ⟨_,(u.append w).append (.single (.draw i))⟩ ↔
                    CtM m δ C a base ⟨_,(v.append w).append (.single (.draw i))⟩) := by
  have ne : visible m s ≠ visible m t := fun h => diff ((fixed w p q).mp h)
  obtain ⟨i,e⟩ := Function.ne_iff.mp ne
  have r := (executes_append _ u w base s).mpr ⟨x,a1,p⟩
  have l := (executes_append _ v w base t).mpr ⟨y,a2,q⟩
  refine ⟨i,?_⟩
  rw [continuation δ C hC _ r,continuation δ C hC _ l]
  exact fun h => e (Bool.eq_iff_iff.mpr h)

end Seeker.Raw376
