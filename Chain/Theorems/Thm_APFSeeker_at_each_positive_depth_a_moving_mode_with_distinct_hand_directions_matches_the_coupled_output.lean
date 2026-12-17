/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_at_each_positive_depth_a_moving_mode_with_distinct_hand_directions_matches_the_coupled_output
title: At the selected third momentum both independent hand readings reproduce the coupled output in one native flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: At the selected third momentum both independent hand readings reproduce the coupled output in one native flight. The original supplied trial and the tested observation are fixed. No general encoding claim.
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

theorem moving (n : ℕ) (t : ℝ) (hp : (2*(n:ℝ)+1)*t = 2*Real.pi)
    (ht : 0 < t) (hl : t < Real.pi) :
    let a : Momentum := (0,0,(t:ℂ))
    let v := reading a (actual true n)
    let w := reading (shifted a) (actual true n)
    v.1*w.2 - v.2*w.1 ≠ 0 ∧
    fits (actual true n) (actual true (n+1)) id id (2 * Real.sqrt 2 : ℝ)
      (Real.pi/4) 1 (0,0,t) := by
  have e : (2*(n:ℂ)+1)*t = 2*(Real.pi:ℂ) := by exact_mod_cast hp
  have l : ((n:ℂ)+1)*t = 2*(Real.pi:ℂ)-n*(t:ℂ) := by linear_combination e
  have hs : Complex.sin (((n:ℂ)+1)*t) = -Complex.sin (n*(t:ℂ)) := by
    rw [l,Complex.sin_sub,Complex.sin_two_mul,Complex.cos_two_mul,Complex.sin_pi,Complex.cos_pi]
    ring
  have hc : Complex.cos (((n:ℂ)+1)*t) = Complex.cos (n*(t:ℂ)) := by
    rw [l,Complex.cos_sub,Complex.sin_two_mul,Complex.cos_two_mul,Complex.sin_pi,Complex.cos_pi]
    ring
  obtain ⟨i,j⟩ := alongThird (t:ℂ) n
  constructor
  · have d : 2 * Complex.sin (n*(t:ℂ)) * Complex.cos (n*(t:ℂ)) = -Complex.sin t := by
      have r : 2*(n*(t:ℂ)) = 2*(Real.pi:ℂ) - (t:ℂ) := by linear_combination e
      rw [← Complex.sin_two_mul,r,Complex.sin_sub,Complex.sin_two_mul,Complex.cos_two_mul,
        Complex.sin_pi,Complex.cos_pi]
      ring
    have h : Complex.sin (t:ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]
      exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi ht hl).ne'
    rw [i,j]
    dsimp only
    have eq : ∀ z : ℂ, -I * Complex.sin (n*t) * z * (Complex.cos (n*t) * z) -
        Complex.cos (n*t) * z * (I * Complex.sin (n*t) * z) = I * z^2 * Complex.sin t := by
      intro z
      linear_combination -I*z^2 * d
    rw [eq]
    simp [gainLive,h]
  · apply (exchanges true n t).mpr
    apply smul_right_injective Hand gainLive
    refine (bothHands (0,0,t) true n).1.symm.trans ?_
    unfold readAt
    rw [(alongThird (t:ℂ) (n+1)).1,j]
    funext k
    fin_cases k <;> simp [toVec,Nat.cast_add,hs,hc,pow_succ] <;> ring
end

end Seeker.Scope214
