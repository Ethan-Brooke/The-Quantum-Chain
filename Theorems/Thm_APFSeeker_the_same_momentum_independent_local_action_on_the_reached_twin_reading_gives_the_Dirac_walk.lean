/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_the_same_momentum_independent_local_action_on_the_reached_twin_reading_gives_the_Dirac_walk
title: A constant correction that preserves a reached twin at rest has the exact Dirac walk form
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: A constant correction that preserves a reached twin at rest has the exact Dirac walk form. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_three_key_trial_calibrates_the_exchange_direction_but_leaves_the_strength_free
import Theorems.Thm_APFSeeker_norm_preservation_at_the_eight_momenta_implies_both_the_even_squares_and_the_adjoint_condition
import Theorems.Thm_APFSeeker_the_single_local_exchange_coefficient_and_the_moving_coefficient_lie_on_one_circle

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

theorem extract (c : ℝ) (M : M4) (v : Spinor)
    (p : OnTwin ((offer c M (free (0,0,0))) *ᵥ twin v)) : OnTwin (M *ᵥ twin v) := by
  rw [rest.1,offer,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec] at p
  intro j
  have e := p j
  change (c : ℂ) * (-v j) - Complex.I * (M *ᵥ twin v) (.inr j) =
    -((c : ℂ) * v j - Complex.I * (M *ᵥ twin v) (.inl j)) at e
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination -e

theorem identify (c d : ℝ) (t : ℝ) (hc : Real.cos t = c) (hd : Real.sin t = d)
    (p : Mom) : offer c ((d : ℂ) • betaM) (free p) = diracRound t p 1 := by
  subst c d
  simp only [offer,free,diracRound,betaM,fromBlocks_smul,sub_eq_add_neg,fromBlocks_neg,
    fromBlocks_add,Complex.ofReal_zero,one_mul,mul_zero,Complex.sin_zero,Complex.cos_zero,zero_smul,one_smul,
    neg_zero,smul_zero,smul_neg,neg_neg,add_zero,zero_add,smul_smul,Complex.ofReal_cos,Complex.ofReal_sin]

theorem uniqueShape {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord}
    {s : Room} {a : Pair} (h : served C hr b w s a)
    (c : ℝ) (nz : c ≠ 0) (M : M4) (e : EightChecks c M)
    (p : OnTwin (offer c M (free (0,0,0)) *ᵥ cuts s)) :
    ∃ t : ℝ, Real.cos t = c ∧ M = (Real.sin t : ℂ) • betaM ∧
      ∀ k : Mom, offer c M (free k) = diracRound t k 1 := by
  obtain ⟨g,x⟩ := eightForce c nz M e
  have tied : OnTwin (M *ᵥ cuts s) := by
    rw [link h] at p ⊢
    exact extract c M _ p
  obtain ⟨d,rfl,_⟩ := actualForm h M g x tied
  have z := e.1
  rw [rest.1] at z
  obtain ⟨t,u,v⟩ := parametrization c d (circle c d z)
  exact ⟨t,u,by rw [v],identify c d t u v⟩

end Seeker.Mass206
