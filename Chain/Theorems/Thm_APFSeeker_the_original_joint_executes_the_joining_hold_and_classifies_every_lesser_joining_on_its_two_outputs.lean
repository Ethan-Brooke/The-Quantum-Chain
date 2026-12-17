/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_the_original_joint_executes_the_joining_hold_and_classifies_every_lesser_joining_on_its_two_outputs
title: Record 123 on one original paid history gives the bare joiner and a conditional law for lesser joinings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: Record 123 on one original paid history gives the bare joiner and a conditional law for lesser joinings. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_angle_passes_the_eight_checks_and_preserves_the_actual_twin_at_rest
import Theorems.Thm_APFSeeker_the_original_knock_executes_the_bare_joiner_on_the_two_outputs_and_forces_the_relative_chart_phase
import Theorems.Thm_APFSeeker_keeping_the_first_output_real_at_rest_identifies_the_scalar_exchange_on_one_held_sample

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem weighted (h : served C hr b w s a) (c d : ℝ) (k : Mom) :
    offer c ((d : ℂ) • betaM) (free k) *ᵥ hands s =
    (c : ℂ) • (free k *ᵥ hands s) + (d : ℂ) • hands (both s) := by
  rw [offer,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,joiner h,neg_smul,smul_neg,smul_comm Complex.I (d : ℂ),sub_eq_add_neg]

theorem bare (h : served C hr b w s a) (k : Mom) :
    diracRound (Real.pi/2) k 1 *ᵥ hands s = hands (both s) := by
  rw [← identify _ _ (Real.pi/2) Real.cos_pi_div_two Real.sin_pi_div_two,weighted h]
  simp

theorem firstReal (s : Room) (c d : ℝ) :
    ((offer c ((d : ℂ) • betaM) (free (0,0,0)) *ᵥ hands s) (.inl 0)).im = 0 := by
  rw [rest.1,sameExchange,realCoordinate]
  simp

theorem outputs (h : served C hr b w s a) (c : ℝ) (nz : c ≠ 0) (M : M4) :
    EightChecks c M ∧ ((offer c M (free (0,0,0)) *ᵥ hands s) (.inl 0)).im = 0 ↔
    ∃ t : ℝ, Real.cos t = c ∧ M = (Real.sin t : ℂ) • betaM ∧
      ∀ k : Mom, offer c M (free k) = diracRound t k 1 ∧
        diracRound t k 1 *ᵥ hands s =
        (c : ℂ) • (free k *ᵥ hands s) + (Real.sin t : ℂ) • hands (both s) := by
  constructor
  · rintro ⟨f,p⟩
    obtain ⟨d,rfl,q⟩ := symmetry s c nz M f p
    obtain ⟨t,l,r⟩ := parametrization c d q
    refine ⟨t,l,by rw [r],fun k => ⟨identify c d t l r k,?_⟩⟩
    rw [← identify c d t l r k,r,weighted h]
  · rintro ⟨t,rfl,rfl,_⟩
    exact ⟨(noSelection h t).1,firstReal s _ _⟩

theorem signsOnly (s t : Room) (c d : ℝ) (nz : c ≠ 0) (r : c^2+d^2=1)
    (e : offer c ((d : ℂ) • betaM) (free (0,0,0)) *ᵥ hands s = hands t) :
    d = 0 := by
  have q := congrFun e (.inl 0)
  rw [rest.1,sameExchange,realCoordinate] at q
  have z : c * (reading s).r + (-d) * (reading s).x = (reading t).r := by
    simpa [hands,chart,split,outputA,Complex.mul_re] using congrArg Complex.re q
  have m := noOverlap _ c (-d) (signSquares s).1 (signSquares s).2 (by simpa using r)
  have h' : c * (asSpinor (reading s) 0).re + -d * (asSpinor (reading s) 0).im =
      (reading t).r := by simpa [asSpinor] using z
  have n := (m (by rw [h']; exact (rawSigns t).1)).resolve_left nz
  exact neg_eq_zero.mp n

theorem paidJoiner (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, ∀ b : Bool, let w := startLeg 0 0
      HeldGrid138.OriginalRun C hr b 0 ∧ served C hr b w home a ∧
      Complete C hr b (w.append (Knock132.nativeWord 0)) (Knock132.after 0 home) ∧
      served C hr b (bothWord w) (both home) (a.1+1,a.2+1) ∧
      (∀ p : ℂ, chart p (both home) = (-Complex.I) • (betaM *ᵥ chart p home) ↔ p = Complex.I) ∧
      (∀ k : Mom, diracRound (Real.pi/2) k 1 *ᵥ hands home = hands (both home)) ∧
      ∀ (c : ℝ), c ≠ 0 → ∀ M : M4, EightChecks c M →
      ((offer c M (free (0,0,0)) *ᵥ hands home) (.inl 0)).im = 0 →
      ∃ t : ℝ, Real.cos t = c ∧ M = (Real.sin t : ℂ) • betaM ∧
        ∀ k : Mom, offer c M (free k) = diracRound t k 1 ∧
          diracRound t k 1 *ᵥ hands home =
          (c : ℂ) • (free k *ᵥ hands home) + (Real.sin t : ℂ) • hands (both home) := by
  obtain ⟨a,u⟩ := originalPair C hc hr
  refine ⟨a,?_⟩
  intro b
  obtain ⟨o,h⟩ := u b
  exact ⟨o,h,(firstPaid h).1,(bothRun h).1,uniqueChart h,bare h,
    fun c nz M f p => (outputs h c nz M).mp ⟨f,p⟩⟩

end Seeker.Mass206
