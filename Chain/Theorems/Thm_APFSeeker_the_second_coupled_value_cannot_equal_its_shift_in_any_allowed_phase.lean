/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_second_coupled_value_cannot_equal_its_shift_in_any_allowed_phase
title: The predicted common second entry lies outside every allowed conjugate pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: The predicted common second entry lies outside every allowed conjugate pair. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThePositionSignAndTwoReadingsAtTheThirdRootOfUnity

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

theorem noninteger (k m : ℤ) (hk : k ≠ 0) (e : (k:ℝ) = Real.sqrt 3 * m) : False := by
  have h : Irrational (Real.sqrt 3) := by
    simpa using (show Nat.Prime 3 by decide).irrational_sqrt
  have hm : (m:ℝ) ≠ 0 := by
    intro z
    rw [z,mul_zero] at e
    exact hk (by exact_mod_cast e)
  exact h.ne_rational k m ((eq_div_iff hm).mpr e.symm)

theorem forbidden (c : ℂ) (hc : unitFour c) :
    ¬ gap ((64 - 32 * I) + conj (c * (64 - 32 * I))) := by
  rintro ⟨x,y,e⟩
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  rcases hc with rfl|rfl|rfl|rfl
  · apply noninteger 128 x (by decide)
    norm_num [Complex.mul_re,Complex.mul_im] at a ⊢
    exact a
  · apply noninteger (-64) y (by decide)
    norm_num [Complex.mul_re,Complex.mul_im] at b ⊢
    exact b
  · apply noninteger 96 x (by decide)
    norm_num [Complex.mul_re,Complex.mul_im] at a ⊢
    exact a
  · apply noninteger 32 x (by decide)
    norm_num [Complex.mul_re,Complex.mul_im] at a ⊢
    exact a
end

end Seeker.Return215
