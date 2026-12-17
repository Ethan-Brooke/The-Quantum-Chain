/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_two_lower_components_after_two_and_three_flights_at_the_same_third_momentum
title: The literal free readings have a common second entry at depths two and three
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: The literal free readings have a common second entry at depths two and three. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_at_two_pi_over_three_the_difference_of_the_two_phases_is_a_multiple_of_root_three

set_option autoImplicit false
namespace Seeker.Return215
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madeFirstF madeSecondF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem commonTail (n : ℕ) :
    readAt (actual true n) mode 1 = Complex.cos ((n:ℂ)*theta) * (factor^n * (-4*I)) ∧
    readAt (actual true n) (shifted mode) 1 =
      Complex.cos ((n:ℂ)*theta) * (factor^n * (-4*I)) := by
  obtain ⟨x,y⟩ := alongThird (theta:ℂ) n
  exact ⟨congrArg Prod.snd x,congrArg Prod.snd y⟩

theorem atTwo :
    readAt (actual true 2) mode 1 = -16 ∧
    readAt (actual true 2) (shifted mode) 1 = -16 := by
  have h := commonTail 2
  have k : Complex.cos (theta:ℂ) = -(1/2) := by
    rw [← Complex.ofReal_cos,trig.2]
    norm_num
  have sq : factor^2 = 8*I := by
    unfold factor
    linear_combination 4*I_sq
  rw [sq,show ((2:ℕ):ℂ) = 2 by norm_num,Complex.cos_two_mul,k] at h
  have v : (2 * (-(1/2:ℂ))^2 - 1) * (8*I * (-4*I)) = -16 := by
    linear_combination 16*I_sq
  rw [v] at h
  exact h

theorem atThree :
    readAt (actual true 3) mode 1 = factor * 32 ∧
    readAt (actual true 3) (shifted mode) 1 = factor * 32 := by
  have h := commonTail 3
  have k : ((3:ℕ):ℂ) * theta = 2*(Real.pi:ℂ) := by
    norm_num [theta]
    ring
  have v : factor^3 * (-4*I) = factor * 32 := by
    have sq : factor^2 = 8*I := by
      unfold factor
      linear_combination 4*I_sq
    rw [pow_succ,sq]
    linear_combination -32*factor*I_sq
  rw [k,Complex.cos_two_mul,Complex.cos_pi,show (2:ℂ) * (-1)^2 - 1 = 1 by norm_num,
    one_mul,v] at h
  exact h

theorem transported :
    (roundM mode *ᵥ readAt (actual true 2) mode) 1 = 32 ∧
    (roundBackM mode *ᵥ readAt (actual true 2) (shifted mode)) 1 = 32 := by
  obtain ⟨p,q⟩ := bothHands mode true 2
  rw [show roundM (reflected mode) = roundBackM mode from (axis theta).2] at q
  constructor
  · apply mul_left_cancel₀ gainLive
    exact (congrFun p 1).symm.trans atThree.1
  · apply mul_left_cancel₀ gainLive
    exact (congrFun q 1).symm.trans atThree.2
end

end Seeker.Return215
