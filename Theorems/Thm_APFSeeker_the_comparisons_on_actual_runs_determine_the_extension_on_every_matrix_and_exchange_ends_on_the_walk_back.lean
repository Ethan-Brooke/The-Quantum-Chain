/-
name: APFSeeker_the_comparisons_on_actual_runs_determine_the_extension_on_every_matrix_and_exchange_ends_on_the_walk_back
title: The comparisons on actual runs determine the extension on every matrix, and exchange ends on the walk back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 367, 23 December 2026, Ethan's P11 assignment. Master 76b141c58995, BASIS 71. Closet seeker/367-p11-bills-20261223, message 367; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: The same finite preparation and observation panel over run words fixes the entire trilinear expression. Word reversal exchanges the two independently prepared ends.
note: Bears on P11, which stays counted. Rebuilt held-ring world. No assumption of a physical selector of the greatest draw.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_independent_comparisons_determine_the_full_real_linear_extension_and_self_comparisons_lose_the_common_phase

set_option autoImplicit false

namespace Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

/-- Finite words themselves span the matrix algebra over the reals. -/
theorem run_span (n : ℕ) : Submodule.span ℝ (Set.range (ract (n := n))) = ⊤ := by
  let M : Submonoid (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := Set.range ract
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
        exact ⟨u ++ v, ract_app u v⟩ }
  have h : Submonoid.closure (Set.range (D (n := n)) ∪ Set.range (P (n := n))) ≤ M := by
    apply Submonoid.closure_le.mpr
    rintro _ (⟨k,rfl⟩ | ⟨σ,rfl⟩)
    · exact ⟨[RMove.knock k], by simp [ract, rmat]⟩
    · exact ⟨[RMove.exch σ], by simp [ract, rmat]⟩
  have s : (Gen n).toSubmodule ≤ Submodule.span ℝ (Set.range (ract (n := n))) := by
    unfold Gen
    rw [Algebra.adjoin_eq_span]
    exact Submodule.span_mono h
  rw [the_ring_words_generate_every_complex_map] at s
  exact top_unique s

/-- A competitor linear in the run map and bilinear in the two independently selectable
ends agrees everywhere once it pays the table on the panel for actual run words. -/
theorem unique_all (δ : NNReal) (hd : 0 < δ) (j : Rd n)
    (A : (Fin n → ℂ) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ)
    (ha : ∀ M, ∃ B : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℝ, ∀ x y, B x y = A x y M)
    (h : ∀ (w : List (RMove n)) k l,
      (δ : ℝ) * A (phases (panel j k)) (phases (panel j l)) (ract w) =
        cash δ w (panel j l) (panel j k) - (δ : ℝ) * n) :
    ∀ x y, A x y = twoEnded x y := by
  intro x y
  apply LinearMap.ext_on (run_span n)
  rintro _ ⟨w,rfl⟩
  obtain ⟨B, _, b, unique⟩ := extension δ hd j w
  obtain ⟨L, l⟩ := ha (ract w)
  rw [← l, unique L (by intro k i; rw [l]; exact h w k i), b]

/-- The reverse word is tested with preparation and comparison exchanged. -/
theorem reversal (δ : NNReal) (hd : 0 < δ) (j : Rd n)
    (w : List (RMove n)) (p e : Outs n) :
    cash δ (rwalkBack w) p e = cash δ w e p := by
  have h := ordered δ hd j (rwalkBack w) p e
  rw [← the_adjoint_of_a_runs_matrix_is_its_walk_back, twoEnded_adjoint,
      ← ordered δ hd j w e p] at h
  exact sub_left_inj.mp h

end Seeker.Bill367
