/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_norm_preservation_at_the_eight_momenta_implies_both_the_even_squares_and_the_adjoint_condition
title: Eight norm checks force self adjointness and the three tests at opposite momenta
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: Eight norm checks force self adjointness and the three tests at opposite momenta. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_an_even_square_at_opposite_momenta_forces_the_rest_term_to_anticommute_with_each_axis
import Theorems.Thm_APFSeeker_a_pair_of_opposite_free_steps_cancels_the_cross_terms_and_imposes_the_adjoint_law
import Theorems.Thm_APFSeeker_the_free_Weyl_walk_reaches_the_eight_signed_axis_and_rest_matrices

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

theorem fromAxis (c : ℝ) (nz : c ≠ 0) (M : M4) (h : Mᴴ = M)
    (G : M2) (g : Gᴴ = G) (f : ℝ → Mom)
    (a : free (f (Real.pi/2)) = (-Complex.I) • alphaM G ∧
      free (f (-(Real.pi/2))) = -((-Complex.I) • alphaM G))
    (b : Fits (offer c M (free (f (Real.pi/2)))) ∧
      Fits (offer c M (free (f (-(Real.pi/2)))))) : EvenSquare M (alphaM G) := by
  rw [a.1,a.2] at b
  have e := cross c nz M _ b.1 b.2
  rw [h,signedAxis G g,Matrix.smul_mul,Matrix.mul_smul,neg_smul,← smul_neg] at e
  rw [oppositeMomenta]
  exact (neg_eq_iff_eq_neg.mp ((smul_right_inj Complex.I_ne_zero).mp e).symm)

theorem eightForce (c : ℝ) (nz : c ≠ 0) (M : M4) (e : EightChecks c M) :
    Mᴴ = M ∧ AxisEven M := by
  obtain ⟨a,b,f⟩ := e
  rw [rest.1] at a
  rw [rest.2] at b
  have h : Mᴴ = M := by simpa using (cross c nz M 1 a b).symm
  have x : gXᴴ = gX := by ext i j; fin_cases i <;> fin_cases j <;> simp [gX]
  have y : gYᴴ = gY := by ext i j; fin_cases i <;> fin_cases j <;> simp [gY]
  have z : gZᴴ = gZ := by ext i j; fin_cases i <;> fin_cases j <;> simp [gZ]
  exact ⟨h,fromAxis c nz M h _ x xP xStep (f xP (by simp)),
    fromAxis c nz M h _ y yP yStep (f yP (by simp)),
    fromAxis c nz M h _ z zP zStep (f zP (by simp))⟩

end Seeker.Mass206
