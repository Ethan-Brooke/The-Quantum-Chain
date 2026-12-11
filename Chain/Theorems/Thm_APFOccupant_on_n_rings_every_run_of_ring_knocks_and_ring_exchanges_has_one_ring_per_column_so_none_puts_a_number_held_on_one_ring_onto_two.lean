/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_on_n_rings_every_run_of_ring_knocks_and_ring_exchanges_has_one_ring_per_column_so_none_puts_a_number_held_on_one_ring_onto_two
title: On n rings, every run of ring knocks and ring exchanges has one ring per column, so none puts a number held on
 one ring onto two
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 19:09 Pacific: "proceed" (MSG sib 293: a second seat on
 side pass 15). Builder 231 asked whether any move of pass 15 mixes rings; this row answers it. Imported: side pass 15
 (D, P; carried beside this row) and side pass 13's T (row 563).
status: PROVED (standard axioms).
statement: in words. 1. Every run of side pass 15's moves (knock one ring; exchange the rings) has at most one nonzero
 entry in each column of its matrix. 2. So no run puts a number held on one ring alone onto two rings. 3. With two
 rings, side pass 15's heading turn (exchange, then ring 0 knocked twice) is side pass 13's T.
note: What it says. The caution of row 568 (statements 4 and 5) holds for any number of rings: the occupant's ring
 knocks and ring exchanges never superpose its rings. Side pass 15's "every complex map" is the real algebra of the
 runs' combinations, not a move. A step that puts one ring's number onto two (as a beam splitter does) is not among
 these moves; whatever K3 needs of that kind must come from elsewhere. Statement 3 ties passes 13 and 15 together.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_RunsOfRingKnocksAndRingExchangesOnNRingsTheirMatrixAndOneRingPerColumn
import Theorems.Thm_APFOccupant_on_the_chains_own_contexts_of_n_held_rings_knocking_one_ring_and_exchanging_rings_act_on_the_places_number_as_matrices_that_generate_every_complex_map
import Definitions.Def_APFOccupant_OnTwoRingsThePlacesNumberReadInTheComplexNumbersTheMatricesOfKnockingRing0KnockingRing1AndTurningTheHeadingsAndTheRealAlgebraTheyGenerate

set_option autoImplicit false

namespace APFOccupant.RingWordsSpread

open APFOccupant.RingWords Matrix

variable {n : ℕ}

theorem one_has_one_ring_per_column : OneRingPerColumn (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro j a b ha hb
  rw [Matrix.one_apply] at ha hb
  split_ifs at ha hb with h1 h2
  · exact h1.trans h2.symm
  all_goals simp_all

theorem knocking_keeps_one_ring_per_column (k : Fin n) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : OneRingPerColumn M) : OneRingPerColumn (D k * M) := by
  intro j a b ha hb
  simp only [D, diagonal_mul] at ha hb
  exact hM j a b (right_ne_zero_of_mul ha) (right_ne_zero_of_mul hb)

theorem exchanging_keeps_one_ring_per_column (σ : Equiv.Perm (Fin n)) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : OneRingPerColumn M) : OneRingPerColumn (P σ * M) := by
  have e : ∀ a j, (P σ * M) a j = M (σ a) j := by
    intro a j
    simp only [P, Matrix.mul_apply, of_apply]
    rw [Finset.sum_eq_single (σ a)]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  intro j a b ha hb
  rw [e] at ha hb
  exact σ.injective (hM j _ _ ha hb)

/-- **1.** Every run of ring knocks and ring exchanges has one ring per column. -/
theorem every_ring_words_matrix_has_one_ring_per_column (w : List (RMove n)) :
    OneRingPerColumn (ract w) := by
  induction w with
  | nil => exact one_has_one_ring_per_column
  | cons m w ih =>
    cases m with
    | knock k => exact knocking_keeps_one_ring_per_column k ih
    | exch σ => exact exchanging_keeps_one_ring_per_column σ ih

/-- **2.** So no run of them puts a number held on one ring alone onto two rings. -/
theorem no_ring_word_spreads_one_ring_over_two (w : List (RMove n)) (j : Fin n) (z : ℂ) (a b : Fin n)
    (ha : (ract w *ᵥ Pi.single j z) a ≠ 0) (hb : (ract w *ᵥ Pi.single j z) b ≠ 0) : a = b := by
  simp only [mulVec_single] at ha hb
  exact every_ring_words_matrix_has_one_ring_per_column w j a b (left_ne_zero_of_mul ha)
    (left_ne_zero_of_mul hb)

/-- **3.** With two rings, side pass 15's heading turn is side pass 13's `T`. -/
theorem the_heading_turn_of_pass_15_is_pass_13s :
    D (0 : Fin 2) * D 0 * P (Equiv.swap 0 1) = APFOccupant.Readout.T := by
  rw [the_heading_turn_is_exchange_then_ring_0_knocked_twice]; rfl

end APFOccupant.RingWordsSpread
