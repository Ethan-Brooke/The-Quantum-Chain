/-
APF Foundation Ledger — theorem node (Sib, K2 readout pass 5, 2026-12-10; not gated, not reviewed)
name: APFSib_K2_clause_11_on_n_rings_states_determine_the_order_an_effect_every_state_reads_between_nought_and_its_size_lies_between_nought_and_the_unit_and_measurements_are_sound
title: K2's clause 11 on n rings: states determine the order; an effect every state reads between nought and its size lies between nought and the unit; and measurements are sound
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-10 21:13 ("Proceed"). Paper 5 Supplement v7.33, clause 11 in its two forms
 (lines 956 to 959; 2701 to 2713, "Effect and measurement soundness"), on the occupant. Built on K2 readout
 passes 1 to 4.
status: PROVED (standard axioms). On the place's number on n held rings, with the positive matrices in
 Mathlib's sense (PosSemidef) as the order.
statement: (0) The form of a self-adjoint matrix at any number is real. (1) States determine the order: a
 matrix is positive exactly when it is self-adjoint and every state reads it as at least nought. (2) A
 self-adjoint effect that every state reads between nought and its reading of the unit lies between nought and
 the unit. (3) Self-adjoint effects summing to the unit, each read as at least nought by every state, each lie
 between nought and the unit; the upper bound need not be asked. (4) Every state reads the unit as at least
 nought.
note: Clause 11's hypothesis in the general file (that states determine the order) is here a theorem on the
 occupant: item (1). Nothing here says a weight is a probability. Not shown: clause 10.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K2_clause_9_on_n_rings_the_unit_is_the_certain_effect_every_state_at_a_number_of_size_one_reads_it_as_one_and_it_is_the_only_self_adjoint_effect_read_as_every_states_size
import Mathlib.LinearAlgebra.Matrix.PosDef

set_option autoImplicit false

namespace APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread Matrix Complex
open scoped ComplexOrder

variable {n : ℕ}

/-- The form of a self-adjoint matrix at any number is real. -/
theorem the_form_of_a_self_adjoint_matrix_is_real (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᴴ = A)
    (y : Fin n → ℂ) : (star y ⬝ᵥ (A *ᵥ y)).im = 0 := by
  have h : star (star y ⬝ᵥ (A *ᵥ y)) = star y ⬝ᵥ (A *ᵥ y) := by
    conv_rhs => rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, hA]
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

/-- **1. States determine the order.** A matrix is positive exactly when it is self-adjoint and every state
reads it as at least nought. -/
theorem states_determine_the_order (A : Matrix (Fin n) (Fin n) ℂ) :
    A.PosSemidef ↔ Aᴴ = A ∧ ∀ y, 0 ≤ state y A := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hA, h⟩
    exact ⟨hA, fun y => (Complex.nonneg_iff.mp (h y)).1⟩
  · rintro ⟨hA, h⟩
    refine ⟨hA, fun y => Complex.nonneg_iff.mpr ⟨h y, ?_⟩⟩
    rw [the_form_of_a_self_adjoint_matrix_is_real A hA y]

/-- **2. Effect soundness.** A self-adjoint effect that every state reads between nought and the state's
reading of the unit lies between nought and the unit. -/
theorem effect_soundness (E : Matrix (Fin n) (Fin n) ℂ) (hE : Eᴴ = E)
    (h : ∀ y, 0 ≤ state y E ∧ state y E ≤ state y 1) : E.PosSemidef ∧ (1 - E).PosSemidef := by
  refine ⟨(states_determine_the_order E).mpr ⟨hE, fun y => (h y).1⟩,
    (states_determine_the_order _).mpr ⟨by rw [conjTranspose_sub, hE, conjTranspose_one], fun y => ?_⟩⟩
  rw [map_sub]
  linarith [(h y).2]

/-- **3. Measurement soundness.** Self-adjoint effects that sum to the unit, each read by every state as at
least nought, each lie between nought and the unit: the upper bound need not be asked. -/
theorem measurement_soundness {ι : Type*} [DecidableEq ι] (s : Finset ι) (E : ι → Matrix (Fin n) (Fin n) ℂ)
    (hE : ∀ k ∈ s, (E k)ᴴ = E k) (hsum : ∑ k ∈ s, E k = 1) (hpos : ∀ k ∈ s, ∀ y, 0 ≤ state y (E k)) :
    ∀ k ∈ s, (E k).PosSemidef ∧ (1 - E k).PosSemidef := by
  intro k hk
  have hrest : 1 - E k = ∑ j ∈ s.erase k, E j := by
    rw [← hsum, ← Finset.add_sum_erase s E hk, add_sub_cancel_left]
  refine ⟨(states_determine_the_order _).mpr ⟨hE k hk, hpos k hk⟩,
    (states_determine_the_order _).mpr ⟨?_, fun y => ?_⟩⟩
  · rw [hrest, conjTranspose_sum]
    exact Finset.sum_congr rfl fun j hj => hE j (Finset.mem_of_mem_erase hj)
  · rw [hrest, map_sum]
    exact Finset.sum_nonneg fun j hj => hpos j (Finset.mem_of_mem_erase hj) y

/-- **4.** Every state reads a positive matrix as at least nought, and the unit as at least nought. -/
theorem every_state_reads_the_unit_as_at_least_nought (y : Fin n → ℂ) : 0 ≤ state y 1 :=
  ((states_determine_the_order 1).mp PosSemidef.one).2 y

end APFSib.K2Readout
