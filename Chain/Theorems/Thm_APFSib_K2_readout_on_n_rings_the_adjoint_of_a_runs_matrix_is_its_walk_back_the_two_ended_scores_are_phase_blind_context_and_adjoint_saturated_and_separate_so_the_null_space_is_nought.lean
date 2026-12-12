/-
APF Foundation Ledger — theorem node (Sib, K2 readout pass 1, 2026-12-10; not gated, not reviewed)
name: APFSib_K2_readout_on_n_rings_the_adjoint_of_a_runs_matrix_is_its_walk_back_the_two_ended_scores_are_phase_blind_context_and_adjoint_saturated_and_separate_so_the_null_space_is_nought
title: K2's readout on n rings: the adjoint of a run's matrix is its walk back; the two-ended scores are blind to the common knock, context and adjoint saturated, and separate, so the readout null space is nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-10 19:31 ("Yes") and 19:42 ("Proceed"): start the K2 readout end, plan
 step 3. Built on the master (master-ledger f064b8af): ract, rmat, D, P, Gen and
 the_ring_words_generate_every_complex_map (the knocks and exchanges on n held rings generate every complex map).
status: candidate, K2 readout pass 1. Imports the master, this packet's definition and single Mathlib modules.
statement: On the place's number on n rings, with the runs of ring knocks and ring exchanges as matrices:
 (1) the conjugate transpose of a run's matrix is the matrix of its walk back (clause 6's adjoint is walking
 back); (2) a two-ended score is unchanged by the common knock on both numbers; (3) the scores are context
 saturated and (4) adjoint saturated, in the sense of the Supplement's context-orbit annihilator lemma;
 (5) a matrix every score reads as nought is nought, so the score null space, and with it the closed readout
 quotient's kernel, is nought; (6) the state at the first ring reads the unit as one; (7) a state reads
 X-star X as at least nought; (8) a state is blind to the common knock; (9) the readout algebra the runs
 generate is every complex map (the master's theorem, restated).
note: Read under the author's ruling of 2026-12-10 21:24 and 21:26 ("The carrier is the raw form of the
 occupant"; "Yes"): K2's readout algebra is read on the raw form; the two-ended scores are readings of the raw
 form, not records; records (record 153) are its phase-blind shadow, states read through effects (the clause 7,
 9 and 10 files). With (3) to (5), the closed readout quotient (Sib's main-only ReadoutQuotient, theorem 1, once landed)
 has kernel nought on the occupant: the readout algebra is the full complex matrix algebra on the ring
 number, read faithfully, with the adjoint carried by walking back. Not shown: that the occupant's records
 (record 153) are read by these real-linear scores, which is a reading; clauses 7, 9 and 10 (completed-record
 totality, discard, physical realization); the order clause 11 beyond positivity of states. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber
import Theorems.Thm_APFOccupant_on_the_chains_own_contexts_of_n_held_rings_knocking_one_ring_and_exchanging_rings_act_on_the_places_number_as_matrices_that_generate_every_complex_map
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread Matrix Complex
open scoped ComplexOrder

variable {n : ℕ}

theorem ract_append (w w' : List (RMove n)) : ract (w ++ w') = ract w * ract w' := by
  induction w with
  | nil => simp [ract]
  | cons m w ih => simp [ract, ih, Matrix.mul_assoc]

theorem ract_rundo (m : RMove n) : ract (rundo m) = (rmat m)ᴴ := by
  cases m with
  | knock k =>
    simp only [rundo, ract, rmat, D, Matrix.mul_one, diagonal_mul_diagonal, diagonal_conjTranspose]
    congr 1
    funext j
    by_cases h : j = k
    · subst h; simp
    · simp [Function.update_of_ne h]
  | exch σ =>
    simp only [rundo, ract, rmat, Matrix.mul_one]
    ext a b
    simp only [P, conjTranspose_apply, of_apply]
    by_cases h : a = σ b
    · subst h; simp
    · have h' : ¬ b = σ.symm a := by
        intro hb; apply h; rw [hb]; simp
      simp [h, h']

/-- **1.** The adjoint of a run's matrix is the matrix of its walk back. -/
theorem the_adjoint_of_a_runs_matrix_is_its_walk_back (w : List (RMove n)) :
    (ract w)ᴴ = ract (rwalkBack w) := by
  induction w with
  | nil => simp [ract, rwalkBack]
  | cons m w ih => simp [ract, rwalkBack, ract_append, conjTranspose_mul, ih, ract_rundo]

/-- **2.** A two-ended score is unchanged by the common knock on both of its numbers. -/
theorem twoEnded_phase_blind (x y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    twoEnded (I • x) (I • y) M = twoEnded x y M := by
  simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, mulVec_smul, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  have : I * (star I * (star y ⬝ᵥ (M *ᵥ x))) = star y ⬝ᵥ (M *ᵥ x) := by
    rw [← mul_assoc, Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [this]

theorem twoEnded_context (x y : Fin n → ℂ) (L X R : Matrix (Fin n) (Fin n) ℂ) :
    twoEnded x y (L * X * R) = twoEnded (R *ᵥ x) (Lᴴ *ᵥ y) X := by
  simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
  rw [star_mulVec, conjTranspose_conjTranspose, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]

theorem twoEnded_adjoint (x y : Fin n → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    twoEnded x y Xᴴ = twoEnded y x X := by
  simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
  have h : star y ⬝ᵥ (Xᴴ *ᵥ x) = star (star x ⬝ᵥ (X *ᵥ y)) := by
    rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  rw [h]; simp

/-- **3.** The scores are context saturated: a score read through any contexts is a score. -/
theorem the_scores_are_context_saturated :
    ∀ σ ∈ scores n, ∀ L R : Matrix (Fin n) (Fin n) ℂ,
      ∃ τ ∈ Submodule.span ℝ (scores n), ∀ X, τ X = σ (L * X * R) := by
  rintro σ ⟨⟨x, y⟩, rfl⟩ L R
  exact ⟨twoEnded (R *ᵥ x) (Lᴴ *ᵥ y), Submodule.subset_span ⟨(R *ᵥ x, Lᴴ *ᵥ y), rfl⟩,
    fun X => (twoEnded_context x y L X R).symm⟩

/-- **4.** The scores are adjoint saturated: a score read through the adjoint is a score. -/
theorem the_scores_are_adjoint_saturated :
    ∀ σ ∈ scores n, ∃ τ ∈ Submodule.span ℝ (scores n), ∀ X, τ X = σ (star X) := by
  rintro σ ⟨⟨x, y⟩, rfl⟩
  exact ⟨twoEnded y x, Submodule.subset_span ⟨(y, x), rfl⟩,
    fun X => (twoEnded_adjoint x y X).symm⟩

theorem twoEnded_single (i j : Fin n) (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    twoEnded (Pi.single j 1) (Pi.single i c) X = (star c * X i j).re := by
  simp [twoEnded]

/-- **5.** The scores separate: a matrix every score reads as nought is nought. -/
theorem the_score_null_space_is_nought (X : Matrix (Fin n) (Fin n) ℂ) :
    (∀ σ ∈ scores n, σ X = 0) ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    have h1 := h _ ⟨(Pi.single j 1, Pi.single i 1), rfl⟩
    have h2 := h _ ⟨(Pi.single j 1, Pi.single i I), rfl⟩
    simp only at h1 h2
    rw [twoEnded_single] at h1 h2
    apply Complex.ext
    · simpa using h1
    · simpa using h2
  · rintro rfl σ _; exact map_zero σ

/-- **6.** The state at a number of size one reads the unit as one; at the first ring alone, for one. -/
theorem the_state_at_the_first_ring_reads_the_unit_as_one (hn : 0 < n) :
    state (Pi.single ⟨0, hn⟩ (1 : ℂ)) 1 = 1 := by
  simp [state, twoEnded]

/-- **7.** A state is positive: it reads `Xᴴ X` as at least nought. -/
theorem a_state_is_positive (x : Fin n → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ state x (Xᴴ * X) := by
  simp only [state, twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  have := dotProduct_star_self_nonneg (X *ᵥ x)
  exact (Complex.nonneg_iff.mp this).1

/-- **8.** A state is blind to the common knock. -/
theorem a_state_is_phase_blind (x : Fin n → ℂ) : state (I • x) = state x := by
  ext M; exact twoEnded_phase_blind x x M

/-- **9.** The readout algebra: every complex map on the place's number is in the real algebra the runs'
matrices generate (the master's theorem, restated here so that the end imports it). -/
theorem the_readout_algebra_is_every_complex_map : Gen n = ⊤ :=
  the_ring_words_generate_every_complex_map

end APFSib.K2Readout
