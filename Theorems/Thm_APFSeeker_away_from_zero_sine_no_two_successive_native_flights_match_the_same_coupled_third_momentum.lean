/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_away_from_zero_sine_no_two_successive_native_flights_match_the_same_coupled_third_momentum
title: A third momentum with nonzero sine cannot reproduce the coupled reading twice in a row
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: A third momentum with nonzero sine cannot reproduce the coupled reading twice in a row. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_on_the_third_axis_the_Dirac_output_matches_exactly_when_the_round_exchanges_the_readings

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

theorem separate (t : ℝ) (ht : Complex.sin (t:ℂ) ≠ 0) (w : Hand)
    (h : roundM (0,0,t) *ᵥ w = roundBackM (0,0,t) *ᵥ w) : w = 0 := by
  simp only [roundM,roundBackM,a_step_at_no_momentum_is_one,neg_zero,mul_one,one_mul] at h
  rw [stepM,stepM,Complex.cos_neg,Complex.sin_neg,mul_neg,neg_smul,sub_mulVec,sub_mulVec,
    neg_mulVec,smul_mulVec,smul_mulVec] at h
  have p := neg_eq_self.mp (sub_right_inj.mp h.symm)
  have r := (smul_eq_zero.mp p).resolve_left (mul_ne_zero I_ne_zero ht)
  have u := congrFun r 0
  have v := congrFun r 1
  simp [gZ,mulVec,dotProduct,Fin.sum_univ_two] at u v
  funext j
  fin_cases j
  · exact v
  · exact u

theorem noRepeat (u : Bool) (n : ℕ) (t : ℝ) (ht : Complex.sin (t:ℂ) ≠ 0)
    (first : fits (actual u n) (actual u (n+1)) id id (2 * Real.sqrt 2 : ℝ)
      (Real.pi/4) 1 (0,0,t)) :
    ¬ fits (actual u (n+1)) (actual u (n+2)) id id (2 * Real.sqrt 2 : ℝ)
      (Real.pi/4) 1 (0,0,t) := by
  intro second
  let a : Momentum := (0,0,(t:ℂ))
  let w := readAt (actual u n) (shifted a)
  have h : roundM a *ᵥ readAt (actual u n) a = w := (exchanges u n t).mp first
  have j : roundM a *ᵥ readAt (actual u (n+1)) a = readAt (actual u (n+1)) (shifted a) :=
    (exchanges u (n+1) t).mp second
  have hv : readAt (actual u (n+1)) a = factor • w := by
    rw [← h]
    exact (bothHands a u n).1
  have hw : readAt (actual u (n+1)) (shifted a) = factor • (roundBackM a *ᵥ w) := by
    rw [← (show roundM (reflected a) = roundBackM a from (axis t).2)]
    exact (bothHands a u n).2
  rw [hv,hw,mulVec_smul] at j
  have p := separate t ht w (smul_right_injective Hand gainLive j)
  exact carried (shifted a) u n (Prod.ext (congrFun p 0) (congrFun p 1))
end

end Seeker.Scope214
