/-
name: APFSib_matrices_in_blocks_add_their_traces_multiply_block_by_block_and_are_positive_where_each_block_is
title: Matrices in blocks add their traces, multiply block by block, and are positive where each block is
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one occupant and every finite protocol on its contexts, Closet 4c8c72e70, 23 December 2026, on the author's words to him of 09:58 and 10:05; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 tr_blocks, mul_blocks, one_blocks, sub_blocks, pos_blocks: for finitely many square matrices of any sizes, read as one in blocks. pos_zero, pos_one: nought and one are positive.
note:  Arithmetic of matrices. Nothing of an occupant is said. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_FinitelyManyFragmentsAsOneAndTheirMatricesInBlocks
import Theorems.Thm_APFSib_a_part_of_a_sound_fragment_is_sound_and_so_are_its_processes_and_its_composites_on_the_same_matrices
import Definitions.Def_APFSib_APartOfAFragmentAndTheMatricesItTakesFromTheWhole

set_option autoImplicit false

namespace APFSib.ManyContexts

open APFTarget Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {F : ι → Fragment} (R : ∀ i, SoundRep (F i))

theorem tr_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : tr M = M.trace := rfl

theorem tr_blocks (D : ∀ i, Matrix (Fin (R i).n) (Fin (R i).n) ℂ) : tr (blocks R D) = ∑ i, tr (D i) := by
  rw [tr_eq, blocks, trace, ← (Fintype.equivFin (Idx R)).sum_comp]
  simp only [diag_apply, submatrix_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by rw [blockDiagonal'_apply_eq]

theorem mul_blocks (D E : ∀ i, Matrix (Fin (R i).n) (Fin (R i).n) ℂ) :
    blocks R D * blocks R E = blocks R fun i => D i * E i := by
  unfold blocks; rw [submatrix_mul_equiv, ← blockDiagonal'_mul]

theorem one_blocks : blocks R (fun _ => 1) = 1 := by
  unfold blocks
  rw [show (fun i => (1 : Matrix (Fin (R i).n) (Fin (R i).n) ℂ)) = 1 from rfl, blockDiagonal'_one, submatrix_one_equiv]

theorem sub_blocks (D E : ∀ i, Matrix (Fin (R i).n) (Fin (R i).n) ℂ) :
    blocks R D - blocks R E = blocks R fun i => D i - E i := by
  unfold blocks; rw [show (fun i => D i - E i) = D - E from rfl, blockDiagonal'_sub]; rfl

theorem pos_blocks (D : ∀ i, Matrix (Fin (R i).n) (Fin (R i).n) ℂ) (h : ∀ i, Pos (D i)) : Pos (blocks R D) := by
  constructor
  · intro a b
    obtain ⟨⟨i, a⟩, rfl⟩ := (Fintype.equivFin (Idx R)).surjective a
    obtain ⟨⟨j, b⟩, rfl⟩ := (Fintype.equivFin (Idx R)).surjective b
    simp only [blocks, submatrix_apply, Equiv.symm_apply_apply]
    by_cases e : i = j
    · subst e; rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]; exact (h i).1 a b
    · rw [blockDiagonal'_apply_ne _ _ _ e, blockDiagonal'_apply_ne _ _ _ (Ne.symm e), star_zero]
  · intro v
    have k : (∑ a, ∑ b, star (v a) * blocks R D a b * v b) = ∑ i, ∑ a, ∑ b,
        star (v (Fintype.equivFin (Idx R) ⟨i, a⟩)) * D i a b * v (Fintype.equivFin (Idx R) ⟨i, b⟩) := by
      rw [← (Fintype.equivFin (Idx R)).sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      rw [← (Fintype.equivFin (Idx R)).sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun b _ => ?_
        simp only [blocks, submatrix_apply, Equiv.symm_apply_apply, blockDiagonal'_apply_eq]
      · intro j _ e
        refine Finset.sum_eq_zero fun b _ => ?_
        simp only [blocks, submatrix_apply, Equiv.symm_apply_apply]
        rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm e), mul_zero, zero_mul]
      · intro e; exact absurd (Finset.mem_univ i) e
    rw [k, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => (h i).2 fun a => v (Fintype.equivFin (Idx R) ⟨i, a⟩)

theorem pos_zero {n : ℕ} : Pos (0 : Matrix (Fin n) (Fin n) ℂ) := ⟨fun i j => by simp, fun v => by simp⟩

theorem pos_one {n : ℕ} : Pos (1 : Matrix (Fin n) (Fin n) ℂ) := by
  refine ⟨fun i j => ?_, fun v => ?_⟩
  · by_cases e : i = j
    · subst e; simp
    · rw [one_apply_ne e, one_apply_ne (Ne.symm e), star_zero]
  · rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ e => by rw [one_apply_ne (Ne.symm e), mul_zero, zero_mul]) fun e => absurd (Finset.mem_univ i) e,
      one_apply_eq, mul_one]
    have : (star (v i) * v i).re = (v i).re * (v i).re + (v i).im * (v i).im := by
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [this]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

end APFSib.ManyContexts
