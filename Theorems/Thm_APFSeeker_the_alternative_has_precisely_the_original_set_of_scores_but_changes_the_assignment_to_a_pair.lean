/-
name: APFSeeker_the_alternative_has_precisely_the_original_set_of_scores_but_changes_the_assignment_to_a_pair
title: The alternative has precisely the original set of scores, but changes the assignment to a pair
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 369, 23 December 2026, P11. Master 891c06447d0d, BASIS 71, and Seeker 367. Closet seeker/369, message 369; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: The set of scores agrees. The discrepancy at the two given normalized vectors occurs when the family of two empty words is moved to the two ends.
note: Bears on P11, which stays counted. Rebuilt held rings. Each billed comparison uses its own launch with the preparation included.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_one_duplicate_identity_family_at_both_ends_is_exactly_the_extension_test_under_continuity
import Theorems.Thm_APFSeeker_an_alternative_agrees_on_all_paid_families_and_all_states_and_keeps_the_ring_word_contexts
import Theorems.Thm_APFSeeker_the_alternative_fails_on_two_unit_vectors_and_does_not_respect_joint_doubling

set_option autoImplicit false

namespace Seeker.Bill369
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

/-- A large enough rescaling moves every nonzero coordinate outside the gap. -/
theorem clear_scale (x : Fin n → ℂ) : ∃ a : ℝ, 0 < a ∧ gap (a • x) = 0 := by
  let f : Fin n → ℝ := fun i => (Complex.normSq (x i))⁻¹
  have hf (i : Fin n) : 0 ≤ f i := inv_nonneg.mpr (Complex.normSq_nonneg _)
  let a := 1 + ∑ i, f i
  have ha : 1 ≤ a := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hf i)
  refine ⟨a, by linarith, ?_⟩
  apply Finset.sum_eq_zero
  intro i hi
  have hs : Complex.normSq ((a • x) i) = a * a * Complex.normSq (x i) := by
    simp [Complex.normSq_apply]
    ring
  rw [hs]
  rcases (Complex.normSq_nonneg (x i)).eq_or_lt with h|h
  · simp [← h]
  have he : (Complex.normSq (x i))⁻¹ ≤ a * a := by
    have b : f i ≤ ∑ k, f k := Finset.single_le_sum (fun k _ => hf k) hi
    change f i ≤ a * a
    have c : f i ≤ a := b.trans (le_add_of_nonneg_left zero_le_one)
    exact c.trans (le_mul_of_one_le_left (by linarith) ha)
  have hh : 1 ≤ a * a * Complex.normSq (x i) := (inv_le_iff_one_le_mul₀ h).mp he
  exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

/-- Even as a set of linear functionals these are exactly the old scores. -/
theorem same_range (n : ℕ) :
    Set.range (fun p : (Fin n → ℂ) × (Fin n → ℂ) => rival p.1 p.2) = scores n := by
  ext f
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    refine ⟨(factor x y • x, y), ?_⟩
    ext A
    simp [rival,twoEnded,mulVec_smul,dotProduct_smul]
  · rintro ⟨⟨x,y⟩,rfl⟩
    obtain ⟨a,ha,hg⟩ := clear_scale x
    refine ⟨(a • x, a⁻¹ • y), ?_⟩
    ext A
    simp [rival,factor,hg,twoEnded,mulVec_smul,dotProduct_smul,smul_dotProduct]
    field_simp

theorem fails_transfer :
    let T := runNum (n := 2) [[],[]]
    ∃ x y : Fin 2 → ℂ, star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧
      rival x y (T * ract [] * T) ≠ rival (T *ᵥ x) (Tᴴ *ᵥ y) (ract []) := by
  obtain ⟨x,y,hx,hy,_,no⟩ := on_units
  exact ⟨x,y,hx,hy,fun h => no ((transport_twice rival [] x y).mp h)⟩

end Seeker.Bill369
