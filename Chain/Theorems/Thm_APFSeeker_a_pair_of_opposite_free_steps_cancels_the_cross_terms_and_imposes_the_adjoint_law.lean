/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_a_pair_of_opposite_free_steps_cancels_the_cross_terms_and_imposes_the_adjoint_law
title: Equal norms for opposite free steps constrain an arbitrary local matrix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: Equal norms for opposite free steps constrain an arbitrary local matrix. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFreeWalkWithOneConstantLocalMatrixAndACommonRealPropagationCoefficient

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

theorem cancellation (A B : M4) (h : Fits (A - B)) (g : Fits (-A - B)) :
    Aᴴ * B = -(Bᴴ * A) := by
  have u := h.trans g.symm
  simp only [conjTranspose_sub,conjTranspose_neg,sub_mul,mul_sub,neg_mul,mul_neg] at u
  ext i j
  have e := congrArg (fun P : M4 => P i j) u
  simp only [Matrix.neg_apply,Matrix.sub_apply] at e ⊢
  linear_combination -e / 2

theorem cross (c : ℝ) (nz : c ≠ 0) (M W : M4) (h : Fits (offer c M W))
    (g : Fits (offer c M (-W))) : Wᴴ * M = Mᴴ * W := by
  unfold offer at g
  rw [smul_neg] at g
  have e := cancellation _ _ h g
  simp [conjTranspose_smul] at e
  rw [smul_comm Complex.I c] at e
  exact (smul_right_inj Complex.I_ne_zero).mp ((smul_right_inj nz).mp e)

theorem signedAxis (G : M2) (hg : Gᴴ = G) :
    ((-Complex.I) • alphaM G)ᴴ = Complex.I • alphaM G := by
  simp [alphaM,fromBlocks_conjTranspose,hg]

end Seeker.Mass206
