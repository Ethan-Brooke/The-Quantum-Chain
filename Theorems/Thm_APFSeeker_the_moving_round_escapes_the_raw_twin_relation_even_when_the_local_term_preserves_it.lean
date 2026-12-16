/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_the_moving_round_escapes_the_raw_twin_relation_even_when_the_local_term_preserves_it
title: One moving step sends the signed twin pair outside the comparison even up to a common scalar
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: One moving step sends the signed twin pair outside the comparison even up to a common scalar. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_free_Weyl_walk_reaches_the_eight_signed_axis_and_rest_matrices
import Theorems.Thm_APFSeeker_a_single_paid_history_reads_the_two_twin_columns_and_their_common_reverse_quarter_turn

set_option autoImplicit false

namespace Seeker.Mass206

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

theorem leaves (v : Spinor) (nv : v 0 ≠ 0) (c : ℝ) (nz : c ≠ 0)
    (M : M4) (p : OnTwin (M *ᵥ twin v)) :
    ¬ OnTwin (offer c M (free (xP (Real.pi/2))) *ᵥ twin v) := by
  rw [xStep.1, offer, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec]
  intro stay
  have e := stay 0
  have l : (alphaM gX *ᵥ twin v) (.inl 0) = v 0 := by
    simp [alphaM,gX,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,twin,split]
  have r : (alphaM gX *ᵥ twin v) (.inr 0) = v 0 := by
    simp [alphaM,gX,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,twin,split]
  simp only [Pi.smul_apply,l,r,smul_eq_mul,Pi.sub_apply,p 0] at e
  apply mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr nz) Complex.I_ne_zero) nv
  linear_combination -e / 2

theorem anyScalar {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord}
    {s : Room} {a : Pair} (h : served C hr b w s a)
    (c : ℝ) (nz : c ≠ 0) (M : M4) (p : OnTwin (M *ᵥ cuts s))
    (z : ℂ) (v : Spinor) :
    offer c M (free (xP (Real.pi/2))) *ᵥ cuts s ≠ z • twin v := by
  rw [link h] at p ⊢
  intro e
  apply leaves _ (firstNonzero s) c nz M p
  rw [e]
  intro j
  simp [twin,split]

end Seeker.Mass206
