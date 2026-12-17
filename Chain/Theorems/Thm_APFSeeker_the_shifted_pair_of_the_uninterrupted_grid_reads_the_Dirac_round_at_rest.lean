/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_the_shifted_pair_of_the_uninterrupted_grid_reads_the_Dirac_round_at_rest
title: The exact native free flight agrees with the rest Dirac output on the reached equal hands for an explicit positive gain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: The exact native free flight agrees with the rest Dirac output on the reached equal hands for an explicit positive gain. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_four_quarter_samples_of_the_actual_flight_alternate_in_two_pairs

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

theorem rest (u : Bool) (n : ℕ) (gain : ℂ) (μ s : ℝ)
    (e : gain * (Complex.cos ((s:ℂ)*μ) + I * Complex.sin ((s:ℂ)*μ)) = factor) :
    fits (actual u n) (actual u (n+1)) id id gain μ s 0 := by
  have same (j : ℕ) : readAt (actual u j) (shifted 0) = readAt (actual u j) 0 :=
    (four u j).2.1
  have step : readAt (actual u (n+1)) 0 = factor • readAt (actual u n) 0 := by
    have h := (bothHands 0 u n).1
    rw [forwardNodes.1,one_mulVec] at h
    exact h
  have a : kC s 0 = 0 := by simp [kC]
  unfold fits diracRound
  rw [a,fromBlocks_mulVec,forwardNodes.1,backNodes.1]
  simp only [reportAt,id_eq,same,step]
  have t (v : Hand) : (Sum.elim v v) ∘ Sum.inl = v := rfl
  have w (v : Hand) : (Sum.elim v v) ∘ Sum.inr = v := rfl
  simp only [t,w,smul_mulVec,one_mulVec]
  have g (v : Hand) : gain • (Complex.cos ((s:ℂ)*μ) • v + (I * Complex.sin ((s:ℂ)*μ)) • v) =
      factor • v := by rw [← add_smul,smul_smul,e]
  funext j
  cases j with
  | inl j => exact congrFun (g _).symm j
  | inr j =>
    have r := g (readAt (actual u n) 0)
    rw [add_comm] at r
    exact congrFun r.symm j

theorem restExample (u : Bool) (n : ℕ) :
    fits (actual u n) (actual u (n+1)) id id (2 * Real.sqrt 2 : ℝ) (Real.pi/4) 1 0 := by
  apply rest
  rw [Complex.ofReal_one,one_mul,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_pi_div_four,Real.sin_pi_div_four,Complex.ofReal_mul,Complex.ofReal_div]
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  norm_num [factor]
  linear_combination (1 + I) * h
end

end Seeker.Scope214
