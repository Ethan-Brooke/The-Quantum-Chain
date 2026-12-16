/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_grid_can_store_the_coupled_result_but_no_executed_word_of_the_original_service_can_produce_it
title: An explicit integer field satisfies the complete task and the numerical test while every native continuation misses its direction
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: An explicit integer field satisfies the complete task and the numerical test while every native continuation misses its direction. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_opposite_even_sites_give_the_prescribed_upper_readings_and_the_home_gives_both_lower_readings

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

theorem displayTest : test (actual true 2) (sampleRow control) nativeGain := by
  let v := readAt (actual true 2) mode
  let w := readAt (actual true 2) (shifted mode)
  let m : ℂ := ((1:ℝ):ℂ) * ((Real.pi/4:ℝ):ℂ)
  have a : nativeGain * Complex.cos m = 2 := factors.1
  have b : nativeGain * (I * Complex.sin m) = 2*I := factors.2
  have left : readAt (sampleRow control) mode =
      nativeGain • (Complex.cos m • (roundM mode *ᵥ v) + (I * Complex.sin m) • w) := by
    rw [smul_add,smul_smul,smul_smul,a,b]
    unfold v w
    funext j
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) j with rfl|rfl
    · change (reading mode (sampleRow control)).1 = _
      simp only [shown.1,Pi.add_apply,Pi.smul_apply,smul_eq_mul,topTransport.1,topTwo.2]
      linear_combination 32*(Real.sqrt 3:ℂ)*I_sq
    · change (reading mode (sampleRow control)).2 = _
      simp only [shown.1,Pi.add_apply,Pi.smul_apply,smul_eq_mul,transported.1,atTwo.2]
      ring
  have right : readAt (sampleRow control) (shifted mode) =
      nativeGain • ((I * Complex.sin m) • v + Complex.cos m • (roundBackM mode *ᵥ w)) := by
    rw [smul_add,smul_smul,smul_smul,b,a]
    unfold v w
    funext j
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) j with rfl|rfl
    · change (reading (shifted mode) (sampleRow control)).1 = _
      simp only [shown.2,Pi.add_apply,Pi.smul_apply,smul_eq_mul,topTransport.2,topTwo.1]
      linear_combination -32*(Real.sqrt 3:ℂ)*I_sq
    · change (reading (shifted mode) (sampleRow control)).2 = _
      simp only [shown.2,Pi.add_apply,Pi.smul_apply,smul_eq_mul,transported.2,atTwo.1]
      ring
  unfold test fits diracRound
  rw [show kC (1:ℝ) (0,0,theta) = mode from (axis theta).1,fromBlocks_mulVec]
  change Sum.elim (readAt (sampleRow control) mode) (readAt (sampleRow control) (shifted mode)) =
    nativeGain • Sum.elim (((Complex.cos m) • roundM mode) *ᵥ v + ((I * Complex.sin m) • (1:M2)) *ᵥ w)
      (((I * Complex.sin m) • (1:M2)) *ᵥ v + ((Complex.cos m) • roundBackM mode) *ᵥ w)
  simp only [smul_mulVec,one_mulVec]
  funext j
  cases j with
  | inl i => exact congrFun left i
  | inr i => exact congrFun right i

theorem storedOnly (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (nextFront 2) (endpoint 2) ∧
    control.1.1 = (endpoint 2).1.1 ∧ control.2 = (endpoint 2).2 ∧
    Seeker.Return.satisfies C hr control ∧ test (sampleRow (endpoint 2)) (sampleRow control) nativeGain ∧
    (∀ u : Word Fr gTwo gTwo, ¬ Executes step u (endpoint 2) control) ∧
    (∀ {h : Ctx} (w : Word Fr gTwo h) (z : St h), Executes step w served z →
      ∀ k : ℂ, k ≠ 0 → ¬ test (sampleRow (endpoint 2)) (sampleRow z) k) := by
  obtain ⟨r,s,_,t,_,_,_,p,_⟩ := named215 C hc hr b
  exact ⟨r,s,t,rfl,rfl,preservesTask C hr (x := served) rfl rfl s.2.2.1,displayTest,
    fun u e => p u control e _ nonzero displayTest,fun w _ e => fromAnyWord w e⟩
end

end Seeker.Return215
