/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_required_relative_direction_is_excluded_before_any_common_gain_is_chosen
title: The second direction is incompatible with the two coefficient classes for every common complex gain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: The second direction is incompatible with the two coefficient classes for every common complex gain. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_integer_and_root_three_parts_have_no_common_nonzero_entry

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

theorem excludeLine {x y c : ℂ} (hx : sameParts c x) (hy : sameParts c y)
    (e : (Real.sqrt 3:ℂ) * x = (2-I)*y) : y = 0 := by
  have j : (Real.sqrt 3:ℂ) * conj (c*x) = (2+I)*conj (c*y) := by
    have f : (Real.sqrt 3:ℂ) * (c*x) = (2-I)*(c*y) := by
      linear_combination c * e
    have b := congrArg (starRingEnd ℂ) f
    simpa only [map_mul,conj_ofReal,map_sub,map_ofNat,conj_I,sub_neg_eq_add] using b
  have a : y + conj (c*y) = 0 := by
    have z := plusIntegral (gapRoot hx.1) (byI hy.2)
    have r : (Real.sqrt 3:ℂ) * (x + conj (c*x)) + I*(y - conj (c*y)) =
        (y + conj (c*y)) + (y + conj (c*y)) := by
      linear_combination e + j
    rw [r] at z
    have h := disjoint (gapSum hy.1 hy.1) z
    linear_combination h / 2
  have b : y - conj (c*y) = 0 := by
    have z := gapSum (byRoot hx.2) (gapI hy.1)
    have r : (Real.sqrt 3:ℂ) * (x - conj (c*x)) + I*(y + conj (c*y)) =
        (y - conj (c*y)) + (y - conj (c*y)) := by
      linear_combination e - j
    rw [r] at z
    have h := disjoint z (plusIntegral hy.2 hy.2)
    linear_combination h / 2
  linear_combination (a + b) / 2
end

end Seeker.Return215
