/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_far_ends_item_vi_at_the_ends_of_record_each_run_acts_on_the_occupants_densities_by_one_kraus_operator_and_the_K5_ends_relay_only_up_to_the_scale_two
title: The far end's item (vi) at the ends of record: each run acts on the occupant's densities by one Kraus
 operator, so the fragment with its runs meets items (i) to (iv) and (vi); and the K5 end's relay meets item
 (vi)'s form only up to the scale two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 19:48 Pacific: "y", to this seat's question of 19:47: "Should I start on
 item (vi)?" Item (vi) of the far end as typed (28 November). Sib 550's packet: the occupant's fragment on n
 rings and its sound form. Clause 7's end on n rings: a run's matrix is unitary. The K5 end of record (row 2277):
 the world's moves of a way act on its rank-one matrix by conjugation by the relay's matrix and by i.
status: PROVED (standard axioms). On the occupant's fragment on n rings, with its runs as its processes; and, for
 the K5 end, on its own carrier of two headings, which is not that fragment's.
statement: (1) The density of a number of size one is a density matrix. (2) The trace of a number's density
 against a matrix is the matrix's form at the number. (3) A run carries a number's density to its conjugate by
 the run's matrix. (4) The occupant's fragment on n rings, with its runs as its processes, has a representation
 meeting items (i) to (iv) and (vi). The proof takes each state's density to be its number's, each effect its
 own matrix, and each run's one Kraus operator to be its matrix. (5) The K5 end's relay matrix has
 conjugate transpose times itself equal to two times the unit, its map doubles every trace, and the turn by i is
 unitary. So the relay's forced map is a Kraus operator whose square sums to two, not one.
note: Not shown: KProcess, that every Kraus family summing to one is a process (the runs give only conjugations
 by their own matrices); that a run is the physical process the far end
 means; item (v). That the K5 end's two headings are the n-ring fragment's rings is not claimed. Nothing here says
 a weight is a probability. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheOccupantsRunsAsTheProcessesOfItsFragmentOnNRingsAndTheDensityOfANumber
import Theorems.Thm_APFSib_the_far_end_at_the_ends_of_record_the_occupants_fragment_on_n_rings_has_the_far_ends_sound_form_by_clause_11_and_trace_duality_and_its_effects_and_measurements_are_saturated
import Theorems.Thm_APFSib_the_K5_end_restated_on_two_whole_gaussian_numbers_per_heading_so_the_turn_rules_four_part_number_is_not_reached

set_option autoImplicit false

namespace APFSib.TheFarEndAtTheEnds

open APFTarget APFSib.K2Readout APFOccupant.RingWordsSpread Matrix Complex

variable {n : ℕ}

/-- **2.** The trace of a number's density against a matrix is the matrix's form at the number. -/
theorem the_trace_of_a_numbers_density_against_a_matrix_is_its_form (x : Fin n → ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : tr (densityOf x * M) = star x ⬝ᵥ (M *ᵥ x) := by
  simp only [tr, densityOf, mul_apply, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- **1.** The density of a number of size one is a density matrix. -/
theorem the_density_of_a_number_of_size_one_is_a_density (s : OccSt n) : Density (densityOf s.1) := by
  refine ⟨APFSib.TraceDualityThm.the_matrix_of_a_vector_against_its_conjugate_is_positive s.1, ?_⟩
  have h : tr (densityOf s.1) = star s.1 ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ s.1) := by
    rw [← the_trace_of_a_numbers_density_against_a_matrix_is_its_form, Matrix.mul_one]
  rw [h]
  apply Complex.ext
  · exact s.2
  · exact the_form_of_a_self_adjoint_matrix_is_real 1 conjTranspose_one s.1

/-- **3.** A run carries a number's density to its conjugate by the run's matrix. -/
theorem a_run_carries_a_numbers_density_to_its_conjugate (W : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    densityOf (W *ᵥ x) = W * densityOf x * Wᴴ := by
  ext a b
  simp only [densityOf, mulVec, dotProduct, mul_apply, conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- **4. Items (i) to (iv) and (vi) on the occupant's fragment with its runs.** The representation takes each
state's density to be its number's (statement 1), each effect to be its own matrix, and each run to act through
the one Kraus operator of its matrix (statement 3). -/
theorem the_occupants_fragment_with_its_runs_meets_items_i_to_iv_and_vi :
    ∃ R : SoundRep (occupantFragment n), ProcessRep R (occupantProcesses n) := by
  refine ⟨⟨n, fun s => densityOf s.1, fun x => x.1, an_effect_of_the_occupant_is_a_positive_contraction,
    the_density_of_a_number_of_size_one_is_a_density, fun m => m.2.2, fun s x => ?_⟩, fun w => ?_⟩
  · show state s.1 x.1 = (tr (densityOf s.1 * x.1)).re
    rw [the_trace_of_a_numbers_density_against_a_matrix_is_its_form]
    rfl
  · have hct : ct (ract w) = (ract w)ᴴ := by
      ext i j
      rfl
    refine ⟨1, fun _ => ract w, ?_, fun s => ?_⟩
    · simp only [Fin.sum_univ_one]
      rw [hct]
      exact ract_unitary w
    · simp only [Fin.sum_univ_one]
      rw [hct]
      exact a_run_carries_a_numbers_density_to_its_conjugate (ract w) s.1

/-- **5. The K5 end's relay meets item (vi)'s form only up to the scale two.** The relay's matrix has conjugate
transpose times itself equal to two times the unit; its forced map doubles every trace; and the turn by i is
unitary. -/
theorem the_K5_ends_relay_is_a_kraus_operator_whose_square_sums_to_two :
    APFSib.Place.relayMᴴ * APFSib.Place.relayM = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ, tr (APFOne.Choi.conjL APFSib.Place.relayM X) = 2 * tr X) ∧
      (I • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  have hR : APFSib.Place.relayMᴴ * APFSib.Place.relayM = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [APFSib.Place.relayM, mul_apply, conjTranspose_apply, Fin.sum_univ_two] <;> ring_nf
  refine ⟨hR, fun X => ?_, ?_⟩
  · show tr (APFSib.Place.relayM * X * APFSib.Place.relayMᴴ) = 2 * tr X
    have hc : tr (APFSib.Place.relayM * X * APFSib.Place.relayMᴴ) =
        tr (APFSib.Place.relayMᴴ * APFSib.Place.relayM * X) := by
      have e : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, tr M = Matrix.trace M := fun _ => rfl
      rw [e, e, Matrix.trace_mul_cycle]
    rw [hc, hR, smul_mul_assoc, Matrix.one_mul]
    simp only [tr, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  · rw [conjTranspose_smul, smul_mul_smul_comm, conjTranspose_one, Matrix.one_mul]
    simp

end APFSib.TheFarEndAtTheEnds
