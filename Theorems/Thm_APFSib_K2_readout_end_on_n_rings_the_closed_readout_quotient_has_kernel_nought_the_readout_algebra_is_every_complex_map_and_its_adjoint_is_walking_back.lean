/-
APF Foundation Ledger — theorem node (Sib, K2 readout pass 2, 2026-12-10; not gated, not reviewed)
name: APFSib_K2_readout_end_on_n_rings_the_closed_readout_quotient_has_kernel_nought_the_readout_algebra_is_every_complex_map_and_its_adjoint_is_walking_back
title: K2's readout end on n rings: the closed readout quotient has kernel nought, the readout algebra is every complex map, and its adjoint is walking back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-10 20:23 ("Yes"), to join K2 readout pass 1 to the closed readout quotient.
 Built on the master (ract, Gen, the_ring_words_generate_every_complex_map), Sib's readout quotient (in master
 form, The-Quantum-Closet 3b14511, theorem 1, Paper 5 Supplement v7.33 lines 792 to 893), and pass 1.
status: PROVED (standard axioms). On the place's number on n held rings, n at least one.
statement: With the two-ended scores as K2's scores: the Supplement's context-orbit annihilator applies; the
 ideal it gives, of the matrices every score reads as nought, is two-sided, adjoint stable, does not hold the
 unit, and is nought. The real algebra the runs' matrices generate is every complex map, and on it the adjoint
 of each run is its walk back. So the closed readout quotient on the carrier, the raw form, is the readout algebra itself.
note: Read under the author's ruling of 2026-12-10 21:24 and 21:26 ("The carrier is the raw form of the
 occupant"; "Yes"): K2's readout algebra is read on the raw form; the two-ended scores are readings of the raw
 form, not records; records (record 153) are its phase-blind shadow, states read through effects (the clause 7,
 9 and 10 files). Clauses 4, 5 and 6 of K2 in substance, at one place, on the chain's own moves; clause 8 (separation);
 positivity and the unit for 11 and 12 are in pass 1. Not shown: that the occupant's records (record 153) are
 read by these real-linear scores, a reading; clauses 7, 9 and 10. Imports a file not yet on the master (the
 readout quotient), which lands first.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K2_readout_on_n_rings_the_adjoint_of_a_runs_matrix_is_its_walk_back_the_two_ended_scores_are_phase_blind_context_and_adjoint_saturated_and_separate_so_the_null_space_is_nought
import Theorems.Thm_APFSib_the_closed_readout_quotient_a_score_null_space_kept_by_contexts_and_adjoints_is_an_adjoint_stable_two_sided_ideal_and_the_quotient_by_one_carries_the_adjoint_and_every_score

set_option autoImplicit false

namespace APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread Matrix

variable {n : ℕ}

/-- **The K2 readout end on n rings.** -/
theorem the_K2_readout_end_on_n_rings (hn : 0 < n) :
    ∃ N : Ideal (Matrix (Fin n) (Fin n) ℂ),
      N.IsTwoSided ∧ (∀ x, x ∈ N ↔ ∀ σ ∈ scores n, σ x = 0) ∧ (∀ x ∈ N, star x ∈ N) ∧
      (1 : Matrix (Fin n) (Fin n) ℂ) ∉ N ∧ N = ⊥ ∧
      Gen n = ⊤ ∧ ∀ w : List (RMove n), star (ract w) = ract (rwalkBack w) := by
  obtain ⟨N, h2, hmem, hstar, hone⟩ :=
    APFSib.ReadoutQuotient.the_score_null_space_of_a_context_and_adjoint_saturated_family_is_an_adjoint_stable_two_sided_ideal
      (scores n) the_scores_are_context_saturated the_scores_are_adjoint_saturated
  refine ⟨N, h2, hmem, hstar, hone ⟨state (Pi.single ⟨0, hn⟩ 1), ⟨(_, _), rfl⟩,
    the_state_at_the_first_ring_reads_the_unit_as_one hn⟩, ?_, the_readout_algebra_is_every_complex_map,
    the_adjoint_of_a_runs_matrix_is_its_walk_back⟩
  ext x
  rw [hmem, the_score_null_space_is_nought, Ideal.mem_bot]

end APFSib.K2Readout
