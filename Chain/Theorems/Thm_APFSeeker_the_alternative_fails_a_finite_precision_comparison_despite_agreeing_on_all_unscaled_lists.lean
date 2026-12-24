/-
name: APFSeeker_the_alternative_fails_a_finite_precision_comparison_despite_agreeing_on_all_unscaled_lists
title: The alternative fails a finite precision comparison despite agreeing on all unscaled lists
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: The alternative that preserves all ordinary family readings fails at some positive tolerance. A failed tolerance has a finite comparison meaning.
note: Bears on P11, which stays counted. Rebuilt listed rings. Each offered comparison uses its own launch with its whole charge.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_completed_prices_force_the_ordered_reading_on_every_matrix_without_an_endpoint_law
import Theorems.Thm_APFSeeker_the_alternative_has_precisely_the_original_set_of_scores_but_changes_the_assignment_to_a_pair

set_option autoImplicit false

namespace Seeker.Bill370
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

variable {n : ℕ}

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)
variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)
include hC hd

theorem separated (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ)
    (hne : r ≠ twoEnded x y (ract w)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p e : Batch n, dist x (point m δ C j p) < ε →
      dist y (point m δ C j e) < ε → ε ≤ |r - compareAt m δ C j w p e| := by
  have h : ¬ approaches m δ C j w x y r :=
    fun h => hne ((chain m δ C hC hd j w x y r).mp h)
  rw [tolerance] at h
  push Not at h
  exact h

theorem alternative (j : Rd 2) :
    ∃ x y : Fin 2 → ℂ, star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧
      ¬ approaches m δ C j [] x y (rival x y 1) := by
  obtain ⟨x,y,hx,hy,h,_⟩ := on_units
  exact ⟨x,y,hx,hy,fun z => h ((chain m δ C hC hd j [] x y _).mp z)⟩

end Seeker.Bill370
