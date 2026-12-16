/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_the_single_local_exchange_coefficient_and_the_moving_coefficient_lie_on_one_circle
title: The two real coefficients lie on a circle and have a common angle
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: The two real coefficients lie on a circle and have a common angle. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFreeWalkWithOneConstantLocalMatrixAndACommonRealPropagationCoefficient
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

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

theorem circle (c d : ℝ) (h : Fits (offer c ((d : ℂ) • betaM) 1)) :
    c ^ 2 + d ^ 2 = 1 := by
  have e := congrArg (fun A : M4 => A (.inl 0) (.inl 0)) h
  simp [Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.conjTranspose_apply, offer, betaM, Matrix.one_apply] at e
  have u := congrArg Complex.re e
  simp at u
  linarith

theorem parametrization (c d : ℝ) (h : c ^ 2 + d ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = c ∧ Real.sin t = d := by
  have e : ‖((c : ℂ) + d * Complex.I)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1),
      Complex.sq_norm,Complex.normSq_apply]
    simpa [pow_two] using h
  obtain ⟨t,u⟩ := (Complex.norm_eq_one_iff _).mp e
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at u
  exact ⟨t,by simpa [-Complex.ofReal_cos,-Complex.ofReal_sin] using congrArg Complex.re u,by simpa [-Complex.ofReal_cos,-Complex.ofReal_sin] using congrArg Complex.im u⟩

end Seeker.Mass206
