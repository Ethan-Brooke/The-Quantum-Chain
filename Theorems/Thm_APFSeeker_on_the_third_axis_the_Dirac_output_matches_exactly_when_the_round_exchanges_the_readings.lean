/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_on_the_third_axis_the_Dirac_output_matches_exactly_when_the_round_exchanges_the_readings
title: For the specified mass angle and positive gain the native output meets both Dirac blocks exactly when the first round supplies the other hand
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: For the specified mass angle and positive gain the native output meets both Dirac blocks exactly when the first round supplies the other hand. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_output_cannot_repeat_and_separate_the_same_pair_of_momentum_readings
import Theorems.Thm_APFSeeker_the_shifted_pair_of_the_uninterrupted_grid_reads_the_Dirac_round_at_rest

set_option autoImplicit false
namespace Seeker.Scope214
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

theorem quarterGain :
    let a : ℂ := ((2 * Real.sqrt 2 : ℝ) : ℂ)
    let r : ℂ := ((1:ℝ):ℂ) * ((Real.pi/4 : ℝ) : ℂ)
    a * (Complex.cos r + I * Complex.sin r) = factor ∧ a * (I * Complex.sin r) ≠ 0 := by
  dsimp only
  rw [Complex.ofReal_one,one_mul,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_pi_div_four,Real.sin_pi_div_four,Complex.ofReal_mul,Complex.ofReal_div]
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · norm_num [factor]
    linear_combination (1 + I) * h
  · norm_num

theorem axis (t : ℝ) :
    kC 1 (0,0,t) = (0,0,(t:ℂ)) ∧
    roundM (reflected (0,0,(t:ℂ))) = roundBackM (0,0,(t:ℂ)) := by
  simp [kC,reflected,roundM,roundBackM,a_step_at_no_momentum_is_one]

theorem exchanges (u : Bool) (n : ℕ) (t : ℝ) :
    let a : Momentum := (0,0,(t:ℂ))
    fits (actual u n) (actual u (n+1)) id id (2 * Real.sqrt 2 : ℝ) (Real.pi/4) 1 (0,0,t) ↔
      roundM a *ᵥ readAt (actual u n) a = readAt (actual u n) (shifted a) := by
  let a : Momentum := (0,0,(t:ℂ))
  let v := readAt (actual u n) a
  let w := readAt (actual u n) (shifted a)
  let b : ℂ := ((2 * Real.sqrt 2 : ℝ) : ℂ)
  let r : ℂ := ((1:ℝ):ℂ) * ((Real.pi/4 : ℝ) : ℂ)
  have c : b * (Complex.cos r + I * Complex.sin r) = factor := quarterGain.1
  have d : b * (I * Complex.sin r) ≠ 0 := quarterGain.2
  have h : kC (1:ℝ) (0,0,t) = a := by simpa using (axis t).1
  have hv : readAt (actual u (n+1)) a = factor • (roundM a *ᵥ v) := (bothHands a u n).1
  have hw : readAt (actual u (n+1)) (shifted a) = factor • (roundBackM a *ᵥ w) := by
    rw [← (show roundM (reflected a) = roundBackM a from (axis t).2)]
    exact (bothHands a u n).2
  constructor
  · intro run
    have z := (halves _ _ _ _ _ _ _ _ _ h run).1
    rw [hv,← c,mul_add,add_smul] at z
    exact smul_right_injective Hand d (add_left_cancel z)
  · intro f
    change roundM a *ᵥ v = w at f
    have j : roundBackM a *ᵥ w = v := by
      rw [← f,mulVec_mulVec,the_round_reversed_undoes_the_round,one_mulVec]
    unfold fits diracRound
    rw [h,fromBlocks_mulVec]
    change Sum.elim (readAt (actual u (n+1)) a) (readAt (actual u (n+1)) (shifted a)) =
      b • Sum.elim (((Complex.cos r) • roundM a) *ᵥ v + ((I * Complex.sin r) • (1:M2)) *ᵥ w)
        (((I * Complex.sin r) • (1:M2)) *ᵥ v + ((Complex.cos r) • roundBackM a) *ᵥ w)
    simp only [smul_mulVec,one_mulVec,hv,hw,f,j]
    funext i
    cases i with
    | inl i =>
      change (factor • w) i = (b • (Complex.cos r • w + (I * Complex.sin r) • w)) i
      rw [← add_smul,smul_smul,c]
    | inr i =>
      change (factor • v) i = (b • ((I * Complex.sin r) • v + Complex.cos r • v)) i
      rw [add_comm,← add_smul,smul_smul,c]
end

end Seeker.Scope214
