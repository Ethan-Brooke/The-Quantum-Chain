/-
APF Foundation Ledger — private research, Seeker 207
name: APFSeeker_the_actual_unscaled_return_agrees_with_a_unitary_Dirac_round_up_to_one_exact_gain
title: One measured pair of coefficients fixes the normalized angle data without discarding the absolute gain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 205 and 206, Builder pass 760 and record 123.
statement: One measured pair of coefficients fixes the normalized angle data without discarding the absolute gain. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_fixed_momentum_and_the_executed_knock_supply_the_two_directions_of_the_same_return

set_option autoImplicit false

namespace Seeker.Mass207

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

theorem angles (b : Option Bool) (t : ℝ) :
    diracRound t freq 1 *ᵥ hands (prepared (1,2) (arrival b)) =
    answer (Real.cos t) (Real.sin t) := by
  rw [← identify _ _ t rfl rfl,offer,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,Matrix.smul_mulVec]
  have h := directions (arrival b) (Real.cos t) (Real.sin t)
  rw [struck,join _ _ (setPair _ _).1,neg_smul,smul_neg,← smul_comm Complex.I (Real.sin t : ℂ),
    ← sub_eq_add_neg] at h
  exact h

theorem scaleAnswer (g c d : ℂ) :
    g • answer c d = answer (g*c) (g*d) := by
  funext j
  rcases j with j|j <;> fin_cases j <;> simp [split,answer] <;> ring

theorem exactScale (b : Option Bool) (g t : ℝ) :
    square (struck (1,2) (finishAt (near b))).1.2 =
      (g : ℂ) • (diracRound t freq 1 *ᵥ hands (prepared (1,2) (arrival b))) ↔
    g * Real.cos t = 64 ∧ g * Real.sin t = (near b : ℝ) := by
  rw [angles,scaleAnswer,← directions (arrival b),fit]
  norm_cast

theorem scaled (b : Option Bool) (g : ℝ) (pos : 0 < g)
    (len : g ^ 2 = 64 ^ 2 + (near b : ℝ) ^ 2) :
    ∃ t : ℝ, Real.cos t = 64/g ∧ Real.sin t = (near b : ℝ)/g ∧
      square (struck (1,2) (finishAt (near b))).1.2 =
        (g : ℂ) • (diracRound t freq 1 *ᵥ hands (prepared (1,2) (arrival b))) := by
  have norm : (64/g)^2 + ((near b : ℝ)/g)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,← len,div_self (pow_ne_zero _ pos.ne')]
  obtain ⟨t,c,d⟩ := parametrization _ _ norm
  refine ⟨t,c,d,(exactScale b g t).mpr ?_⟩
  rw [c,d,mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne']
  exact ⟨rfl,rfl⟩

theorem variableStrength :
    ¬ ∃ t : ℝ, ∀ b : Option Bool, ∃ g : ℝ,
      square (struck (1,2) (finishAt (near b))).1.2 =
        (g : ℂ) • (diracRound t freq 1 *ᵥ hands (prepared (1,2) (arrival b))) := by
  rintro ⟨t,h⟩
  obtain ⟨g,e⟩ := h none
  obtain ⟨f,r⟩ := h (some true)
  obtain ⟨x,y⟩ := (exactScale _ _ _).mp e
  obtain ⟨p,q⟩ := (exactScale _ _ _).mp r
  have nz : Real.cos t ≠ 0 := by
    intro k
    rw [k,mul_zero] at x
    norm_num at x
  have gf := mul_right_cancel₀ nz (x.trans p.symm)
  rw [gf,q] at y
  norm_num [near] at y

end Seeker.Mass207
