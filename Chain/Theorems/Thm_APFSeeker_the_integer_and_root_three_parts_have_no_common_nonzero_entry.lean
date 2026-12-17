/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_integer_and_root_three_parts_have_no_common_nonzero_entry
title: The two coefficient classes meet only at zero
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: The two coefficient classes meet only at zero. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheIntegerAndRootThreePartsOfAReadingAtOneMomentum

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

theorem plusIntegral {x y : ℂ} (h : integral x) (j : integral y) : integral (x+y) := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨d,e,rfl⟩ := j
  refine ⟨a+d,b+e,?_⟩
  push_cast
  ring

theorem byI {z : ℂ} (h : integral z) : integral (I*z) := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨-b,a,?_⟩
  push_cast
  linear_combination (b:ℂ)*I_sq

theorem byRoot {z : ℂ} (h : integral z) : gap ((Real.sqrt 3:ℂ)*z) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a,b,rfl⟩

theorem gapSum {x y : ℂ} (h : gap x) (j : gap y) : gap (x+y) := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨d,e,rfl⟩ := j
  refine ⟨a+d,b+e,?_⟩
  push_cast
  ring

theorem gapI {z : ℂ} (h : gap z) : gap (I*z) := by
  obtain ⟨a,b,rfl⟩ := h
  rw [mul_left_comm]
  exact byRoot (byI ⟨a,b,rfl⟩)

theorem gapRoot {z : ℂ} (h : gap z) : integral ((Real.sqrt 3:ℂ)*z) := by
  obtain ⟨a,b,rfl⟩ := h
  have h3 : (Real.sqrt 3 : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [← mul_assoc,← sq,h3]
  refine ⟨3*a,3*b,?_⟩
  push_cast
  ring

theorem disjoint {z : ℂ} (h : gap z) (j : integral z) : z = 0 := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨x,y,rfl⟩ := j
  have p := congrArg Complex.re h
  have q := congrArg Complex.im h
  simp [Complex.mul_re,Complex.mul_im] at p q
  have hx : x = 0 := by by_contra hn; exact noninteger x a hn p
  have hy : y = 0 := by by_contra hn; exact noninteger y b hn q
  simp [hx,hy]
end

end Seeker.Return215
