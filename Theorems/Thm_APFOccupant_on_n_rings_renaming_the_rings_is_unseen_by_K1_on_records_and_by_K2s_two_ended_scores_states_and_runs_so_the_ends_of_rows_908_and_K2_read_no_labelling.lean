/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_on_n_rings_renaming_the_rings_is_unseen_by_K1_on_records_and_by_K2s_two_ended_scores_states_and_runs_so_the_ends_of_rows_908_and_K2_read_no_labelling
title: On n rings, renaming the rings is unseen by K1 on records and by K2's two-ended scores, states and runs, so
 the ends of row 908 and of K2 read no labelling
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-12 12:47 Pacific: "908and the ends first, lets get more eyes on it". That
 answered this seat's question of 12:46: record N now, or first cover K1 on records on n rings (row 908) and K2's
 ends. Drawn on: K1 on records on n rings (rows 907 and 908); K2's readout on n rings (two-ended scores, states,
 runs of ring knocks and ring exchanges, walking back); pass 629 (row 420 on n rings).
status: PROVED as stated. Nothing is derived from the inputs beyond what is stated.
statement: on n rings, rename the rings by a permutation sigma. A number is renamed by reading its rings in the new
 order; a matrix by reading its rows and columns in the new order; an output keeps its mark and has its ring
 renamed.
 1. Renaming a number moves the coordinate each output reads by renaming the output's ring.
 2. K1's table on records, read on two renamed numbers, is the table with its marks renamed, read on the numbers.
 3. Row 908's two conditions (no record has two outputs; each output has k records) hold for the renamed marks
    exactly when they hold for the marks.
 4. Renaming the numbers and the matrix together keeps every two-ended score, and every state's reading.
 5. So K1's table on records reads c times the score with the marks renamed exactly when it does with the marks.
 6. Renaming keeps products, the unit, the adjoint and the common knock.
 7. Renaming a run's matrix gives the matrix of a run: a knock of ring k becomes a knock of the ring renamed from
    k, and an exchange becomes the exchange conjugated by the renaming.
 8. So for every run there is a run whose score on renamed numbers is the first run's score: K2's ends on n
    rings, which are said of two-ended scores, states and runs, read no renaming.
note: With pass 629 this covers the ends on n rings in the tree: the one-tally and one-number ends, the counts,
 K1's end, K1 on records, and K2's readout ends. Which ring is numbered first is unread by all of them.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K1_on_records_on_n_rings_K1s_table_on_records_reads_the_score_exactly_when_no_record_has_two_outputs_and_each_has_equally_many_and_never_reads_the_knock

set_option autoImplicit false

namespace APFOccupant.RenamingUnseenByRecordsAndReadout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K2Readout APFSib.K1OnRecords Matrix Complex

variable {n : ℕ}

/-- 1. Renaming a number moves each output's coordinate by renaming the output's ring. -/
theorem renaming_a_number_moves_each_outputs_coordinate_by_renaming_its_ring (σ : Equiv.Perm (Fin n))
    (z : Fin n → ℂ) :
    outCoord (z ∘ σ) = outCoord z ∘ Equiv.prodCongr σ (Equiv.refl Bool) := by
  funext o
  rfl

/-- 2. K1's table on records, read on renamed numbers, is the table with its marks renamed. -/
theorem K1s_table_on_records_on_renamed_numbers_is_the_table_with_its_marks_renamed (σ : Equiv.Perm (Fin n))
    {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin n × Bool → W → Bool) (e p : Fin n → ℂ) :
    recordForm w mark (e ∘ σ) (p ∘ σ) =
      recordForm w (fun o => mark ((Equiv.prodCongr σ (Equiv.refl Bool)).symm o)) e p := by
  set E := Equiv.prodCongr σ (Equiv.refl Bool)
  unfold recordForm APFPaper5.K1.tableForm
  rw [renaming_a_number_moves_each_outputs_coordinate_by_renaming_its_ring,
    renaming_a_number_moves_each_outputs_coordinate_by_renaming_its_ring]
  symm
  rw [← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp E]
  simp [APFPaper5.K1.atomTable]
  rfl

/-- 3. Row 908's two conditions hold for the renamed marks exactly when they hold for the marks. -/
theorem row_908s_conditions_hold_for_the_renamed_marks_exactly_when_they_hold_for_the_marks
    (σ : Equiv.Perm (Fin n)) {W : Type*} [Fintype W] (mark : Fin n × Bool → W → Bool) (k : ℕ) :
    ((∀ a, ∀ o o', o ≠ o' → mark ((Equiv.prodCongr σ (Equiv.refl Bool)).symm o) a = true →
        mark ((Equiv.prodCongr σ (Equiv.refl Bool)).symm o') a = true → False) ↔
      (∀ a, ∀ o o', o ≠ o' → mark o a = true → mark o' a = true → False)) ∧
    ((∀ o, (Finset.univ.filter fun a => mark ((Equiv.prodCongr σ (Equiv.refl Bool)).symm o) a = true).card = k) ↔
      (∀ o, (Finset.univ.filter fun a => mark o a = true).card = k)) := by
  set E := Equiv.prodCongr σ (Equiv.refl Bool)
  refine ⟨⟨fun h a o o' hne h1 h2 => h a (E o) (E o') (E.injective.ne hne) (by simpa using h1)
      (by simpa using h2), fun h a o o' hne h1 h2 => h a (E.symm o) (E.symm o') (E.symm.injective.ne hne) h1 h2⟩,
    ⟨fun h o => by simpa using h (E o), fun h o => h (E.symm o)⟩⟩

/-- 4. Renaming the numbers and the matrix together keeps every two-ended score and every state's reading. -/
theorem renaming_keeps_every_two_ended_score_and_every_states_reading (σ : Equiv.Perm (Fin n))
    (x y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    twoEnded (x ∘ σ) (y ∘ σ) (M.submatrix σ σ) = twoEnded x y M ∧
      state (x ∘ σ) (M.submatrix σ σ) = state x M := by
  have h : ∀ y' : Fin n → ℂ, twoEnded (x ∘ σ) (y' ∘ σ) (M.submatrix σ σ) = twoEnded x y' M := by
    intro y'
    show (star (y' ∘ σ) ⬝ᵥ (M.submatrix σ σ *ᵥ (x ∘ σ))).re = (star y' ⬝ᵥ (M *ᵥ x)).re
    rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    congr 1
    simp only [dotProduct, Pi.star_apply, Function.comp_apply]
    exact Equiv.sum_comp σ (fun i => star (y' i) * (M *ᵥ x) i)
  exact ⟨h y, h x⟩

/-- 5. K1's table on records reads c times the score with the marks renamed exactly when it does with the
marks. -/
theorem K1s_table_on_records_reads_the_score_with_the_marks_renamed_exactly_when_with_the_marks
    (σ : Equiv.Perm (Fin n)) {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin n × Bool → W → Bool) (c : ℝ) :
    (∀ e p : Fin n → ℂ,
        recordForm w (fun o => mark ((Equiv.prodCongr σ (Equiv.refl Bool)).symm o)) e p = c * twoEnded p e 1) ↔
      (∀ e p : Fin n → ℂ, recordForm w mark e p = c * twoEnded p e 1) := by
  have hs : ∀ (τ : Equiv.Perm (Fin n)) (e p : Fin n → ℂ), twoEnded (p ∘ τ) (e ∘ τ) 1 = twoEnded p e 1 := by
    intro τ e p
    have := (renaming_keeps_every_two_ended_score_and_every_states_reading τ p e 1).1
    rwa [submatrix_one_equiv] at this
  constructor
  · intro h e p
    have h1 := h (e ∘ σ.symm) (p ∘ σ.symm)
    rw [← K1s_table_on_records_on_renamed_numbers_is_the_table_with_its_marks_renamed, hs] at h1
    simpa [Function.comp_def] using h1
  · intro h e p
    rw [← K1s_table_on_records_on_renamed_numbers_is_the_table_with_its_marks_renamed, h, hs]

/-- 6. Renaming keeps products, the unit, the adjoint and the common knock. -/
theorem renaming_keeps_products_the_unit_the_adjoint_and_the_common_knock (σ : Equiv.Perm (Fin n))
    (M N : Matrix (Fin n) (Fin n) ℂ) :
    (M * N).submatrix σ σ = M.submatrix σ σ * N.submatrix σ σ ∧
      (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ σ = 1 ∧
      Mᴴ.submatrix σ σ = (M.submatrix σ σ)ᴴ ∧
      (I • (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix σ σ = I • 1 := by
  refine ⟨(submatrix_mul_equiv M N σ σ σ).symm, submatrix_one_equiv σ, (conjTranspose_submatrix M σ σ).symm, ?_⟩
  ext a b
  simp [Matrix.one_apply]

/-- 7. Renaming a run's matrix gives the matrix of a run. -/
theorem renaming_a_runs_matrix_gives_the_matrix_of_a_run (σ : Equiv.Perm (Fin n)) (w : List (RMove n)) :
    ∃ w' : List (RMove n), ract w' = (ract w).submatrix σ σ := by
  have hm : ∀ m : RMove n, ∃ m' : RMove n, rmat m' = (rmat m).submatrix σ σ := by
    intro m
    cases m with
    | knock k =>
      refine ⟨RMove.knock (σ.symm k), ?_⟩
      ext a b
      simp [rmat, D, diagonal_apply, Function.update_apply, Equiv.eq_symm_apply]
    | exch τ =>
      refine ⟨RMove.exch ((σ.trans τ).trans σ.symm), ?_⟩
      ext a b
      simp only [rmat, P, submatrix_apply, of_apply, Equiv.trans_apply]
      congr 1
      exact propext ⟨fun h => by rw [h]; simp, fun h => by rw [← h]; simp⟩
  induction w with
  | nil => exact ⟨[], by simp [ract]⟩
  | cons m w ih =>
    obtain ⟨w', hw'⟩ := ih
    obtain ⟨m', hm'⟩ := hm m
    exact ⟨m' :: w', by rw [ract, ract, hm', hw', submatrix_mul_equiv (rmat m) (ract w) σ σ σ]⟩

/-- 8. For every run there is a run whose score on renamed numbers is the first run's score. -/
theorem every_runs_scores_and_states_are_read_alike_after_a_renaming (σ : Equiv.Perm (Fin n))
    (w : List (RMove n)) :
    ∃ w' : List (RMove n), ∀ x y : Fin n → ℂ,
      twoEnded (x ∘ σ) (y ∘ σ) (ract w') = twoEnded x y (ract w) ∧
        state (x ∘ σ) (ract w') = state x (ract w) := by
  obtain ⟨w', hw'⟩ := renaming_a_runs_matrix_gives_the_matrix_of_a_run σ w
  exact ⟨w', fun x y => by rw [hw']; exact renaming_keeps_every_two_ended_score_and_every_states_reading σ x y _⟩

end APFOccupant.RenamingUnseenByRecordsAndReadout
