/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_no_native_output_has_even_the_two_lower_entries_required_by_the_second_Dirac_reading
title: The required second coupled reading has no native output even if only its two lower entries are tested
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: The required second coupled reading has no native output even if only its two lower entries are tested. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_conjugation_rule_descends_to_the_two_readings_of_the_receiver_at_the_same_momentum
import Theorems.Thm_APFSeeker_the_two_lower_components_after_two_and_three_flights_at_the_same_third_momentum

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

theorem factors :
    let g : ℂ := (2 * Real.sqrt 2 : ℝ)
    let m : ℂ := ((1:ℝ):ℂ) * ((Real.pi/4 : ℝ):ℂ)
    g * Complex.cos m = 2 ∧ g * (I * Complex.sin m) = 2*I := by
  dsimp only
  rw [Complex.ofReal_one,one_mul,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_pi_div_four,Real.sin_pi_div_four]
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · norm_num
    linear_combination h
  · norm_num
    linear_combination I * h

theorem demand (G : Packet)
    (f : fits (actual true 2) G id id (2 * Real.sqrt 2 : ℝ)
      (Real.pi/4) 1 (0,0,theta)) :
    readAt G mode 1 = 64-32*I ∧ readAt G (shifted mode) 1 = 64-32*I := by
  have e : kC 1 (0,0,theta) = mode := (axis theta).1
  obtain ⟨a,b⟩ := halves _ _ _ _ _ _ _ _ _ e f
  rw [factors.1,factors.2] at a b
  simp only [id_eq] at a b
  rw [a,b]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,atTwo.1,atTwo.2,transported.1,transported.2]
  constructor <;> ring

theorem forbiddenOutput (x : Room) (h : native x.1.2) :
    ¬ fits (actual true 2) (rowAt x true) id id (2 * Real.sqrt 2 : ℝ)
      (Real.pi/4) 1 (0,0,theta) := by
  intro m
  exact blocked x h (demand _ m).1 (demand _ m).2
end

end Seeker.Return215
