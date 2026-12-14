/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K2_over_the_gaussian_rationals_effects_too_every_reading_of_a_gaussian_rational_effect_at_a_gaussian_rational_number_is_rational_and_runs_are_told_apart_there
title: K2 over the Gaussian rationals, effects too: every reading of a Gaussian rational effect at a Gaussian rational
 number is rational, and runs are told apart there
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 08:27: "proceed", to Sib's report of 08:23 (MSG sib 402), which named this as
 the step not yet done: the effects restricted to Gaussian rational maps by the same density argument. Used: this
 packet's first theorem file (Gaussian rationals' closure; the Gaussian rational numbers dense; states continuous;
 runs told apart at Gaussian rational numbers).
status: PROVED (standard axioms). No definitions.
statement: in words. A Gaussian rational effect is a map every entry of which is a Gaussian rational.
 1. The conjugate of a Gaussian rational is one, and the real part of one is rational.
 2. The Gaussian rational maps are dense among all maps, and a state's reading changes continuously with the map.
 3. Every state's reading of a Gaussian rational effect at a Gaussian rational number is a rational number.
 4. Two runs are told apart by completed contexts with Gaussian rational numbers and Gaussian rational effects
    exactly when they differ by more than a common phase.
 5. (K2 over the Gaussian rationals, effects too.) Statements 3 and 4 together.
note: What it shows. With the first file, K2's readout reads nothing that needs a number outside the Gaussian
 rationals: its algebra over the rationals is the Gaussian rational maps, its states and effects may be taken
 Gaussian rational, and then every reading is a rational number, a ratio, as a finite family's counts give. It
 does not show: that record 165 leaves the count (K2's ends of record are stated on the raw form over the complex
 numbers); that the occupant reads only ratios (blind to a common scale is not ruled). No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K2_over_the_gaussian_rationals_rational_combinations_of_runs_are_exactly_the_gaussian_rational_maps_and_K2s_readout_ends_hold_read_on_gaussian_rational_numbers

set_option autoImplicit false

namespace APFSib.K2OverGaussRat

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K2Readout Matrix Complex

variable {n : ℕ}

/-- 1. The conjugate of a Gaussian rational is one. -/
theorem IsGaussRat.star {z : ℂ} (hz : IsGaussRat z) : IsGaussRat (star z) := by
  obtain ⟨a, b, rfl⟩ := hz
  refine ⟨a, -b, ?_⟩
  apply Complex.ext <;> simp

/-- 1. The real part of a Gaussian rational is rational. -/
theorem IsGaussRat.re_rat {z : ℂ} (hz : IsGaussRat z) : ∃ r : ℚ, z.re = r := by
  obtain ⟨a, b, rfl⟩ := hz
  exact ⟨a, by simp⟩

theorem gq_isGaussRat (q : ℚ × ℚ) : IsGaussRat (gq q) := ⟨q.1, q.2, rfl⟩

/-- 2. The Gaussian rational maps are dense among all maps. -/
theorem the_gaussian_rational_maps_are_dense :
    DenseRange (fun Q : Fin n → Fin n → ℚ × ℚ => (Matrix.of fun a b => gq (Q a b) : Matrix (Fin n) (Fin n) ℂ)) :=
  DenseRange.piMap fun _ => DenseRange.piMap fun _ => gq_denseRange

/-- 2. A state's reading changes continuously with the map. -/
theorem continuous_state_in_the_effect (y : Fin n → ℂ) :
    Continuous fun E : Matrix (Fin n) (Fin n) ℂ => state y E := by
  have e : (fun E : Matrix (Fin n) (Fin n) ℂ => state y E) =
      fun E => (∑ i, star (y i) * ∑ j, E i j * y j).re := by
    funext E; simp [state, twoEnded, dotProduct, mulVec]
  rw [e]
  fun_prop

/-- 3. Every state's reading of a Gaussian rational effect at a Gaussian rational number is rational. -/
theorem every_reading_of_a_gaussian_rational_effect_at_a_gaussian_rational_number_is_rational
    (q : Fin n → ℚ × ℚ) (Q : Fin n → Fin n → ℚ × ℚ) :
    ∃ r : ℚ, state (gvec q) (Matrix.of fun a b => gq (Q a b)) = r := by
  have h : IsGaussRat (∑ i, star (gvec q i) * ∑ j, (Matrix.of fun a b => gq (Q a b)) i j * gvec q j) :=
    isGaussRat_sum _ _ fun i _ => (gq_isGaussRat (q i)).star.mul
      (isGaussRat_sum _ _ fun j _ => (gq_isGaussRat (Q i j)).mul (gq_isGaussRat (q j)))
  obtain ⟨r, hr⟩ := h.re_rat
  refine ⟨r, ?_⟩
  rw [← hr]
  simp [state, twoEnded, dotProduct, mulVec, gvec]

/-- 4. Two runs are told apart by completed contexts with Gaussian rational numbers and Gaussian rational effects
exactly when they differ by more than a common phase. -/
theorem two_runs_told_apart_at_gaussian_rational_numbers_and_effects (hn : 0 < n) (w w' : List (RMove n)) :
    (∀ (q : Fin n → ℚ × ℚ) (Q : Fin n → Fin n → ℚ × ℚ),
      state (ract w *ᵥ gvec q) (Matrix.of fun a b => gq (Q a b)) =
        state (ract w' *ᵥ gvec q) (Matrix.of fun a b => gq (Q a b))) ↔
      ∃ c : ℂ, star c * c = 1 ∧ ract w = c • ract w' := by
  rw [← two_runs_told_apart_at_gaussian_rational_numbers hn]
  refine ⟨fun h q E => ?_, fun h q Q => h q _⟩
  exact the_gaussian_rational_maps_are_dense.induction_on
    (p := fun E => state (ract w *ᵥ gvec q) E = state (ract w' *ᵥ gvec q) E) E
    (isClosed_eq (continuous_state_in_the_effect _) (continuous_state_in_the_effect _)) (fun Q => h q Q)

/-- 5. **K2 over the Gaussian rationals, effects too.** -/
theorem the_K2_readout_over_the_gaussian_rationals_effects_too (hn : 0 < n) :
    (∀ (q : Fin n → ℚ × ℚ) (Q : Fin n → Fin n → ℚ × ℚ),
      ∃ r : ℚ, state (gvec q) (Matrix.of fun a b => gq (Q a b)) = r) ∧
    (∀ w w' : List (RMove n),
      (∀ (q : Fin n → ℚ × ℚ) (Q : Fin n → Fin n → ℚ × ℚ),
        state (ract w *ᵥ gvec q) (Matrix.of fun a b => gq (Q a b)) =
          state (ract w' *ᵥ gvec q) (Matrix.of fun a b => gq (Q a b))) ↔
        ∃ c : ℂ, star c * c = 1 ∧ ract w = c • ract w') :=
  ⟨every_reading_of_a_gaussian_rational_effect_at_a_gaussian_rational_number_is_rational,
    two_runs_told_apart_at_gaussian_rational_numbers_and_effects hn⟩

end APFSib.K2OverGaussRat
