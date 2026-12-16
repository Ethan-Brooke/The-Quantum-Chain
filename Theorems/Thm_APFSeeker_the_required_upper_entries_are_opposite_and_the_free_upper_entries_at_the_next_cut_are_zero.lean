/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_required_upper_entries_are_opposite_and_the_free_upper_entries_at_the_next_cut_are_zero
title: The first-row upper values are opposite at depth two and both free upper values vanish one flight later
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: The first-row upper values are opposite at depth two and both free upper values vanish one flight later. The original supplied trial and the shifted readings are fixed.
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

theorem upperTail (n : ℕ) :
    readAt (actual true n) mode 0 =
      -I * Complex.sin ((n:ℂ)*theta) * (factor^n * (-4*I)) ∧
    readAt (actual true n) (shifted mode) 0 =
      I * Complex.sin ((n:ℂ)*theta) * (factor^n * (-4*I)) := by
  obtain ⟨x,y⟩ := alongThird (theta:ℂ) n
  exact ⟨congrArg Prod.fst x,congrArg Prod.fst y⟩

theorem topTwo :
    readAt (actual true 2) mode 0 = 16 * I * (Real.sqrt 3:ℂ) ∧
    readAt (actual true 2) (shifted mode) 0 = -16 * I * (Real.sqrt 3:ℂ) := by
  have h := upperTail 2
  have k : Complex.sin (((2:ℕ):ℂ) * theta) = -(Real.sqrt 3:ℂ)/2 := by
    rw [show ((2:ℕ):ℂ) = 2 by norm_num,Complex.sin_two_mul,
      ← Complex.ofReal_sin,← Complex.ofReal_cos,trig.1,trig.2]
    push_cast
    ring
  have sq : factor^2 * (-4*I) = 32 := by
    have s : factor^2 = 8*I := by
      unfold factor
      linear_combination 4*I_sq
    rw [s]
    linear_combination -32*I_sq
  rw [k,sq] at h
  rw [h.1,h.2]
  constructor <;> ring

theorem topTransport :
    (roundM mode *ᵥ readAt (actual true 2) mode) 0 = 0 ∧
    (roundBackM mode *ᵥ readAt (actual true 2) (shifted mode)) 0 = 0 := by
  obtain ⟨p,q⟩ := bothHands mode true 2
  rw [show roundM (reflected mode) = roundBackM mode from (axis theta).2] at q
  have h := upperTail 3
  have k : ((3:ℕ):ℂ) * theta = 2*(Real.pi:ℂ) := by
    norm_num [theta]
    ring
  rw [k,Complex.sin_two_mul,Complex.sin_pi] at h
  simp only [mul_zero,zero_mul] at h
  constructor
  · apply mul_left_cancel₀ gainLive
    rw [mul_zero]
    exact (congrFun p 0).symm.trans h.1
  · apply mul_left_cancel₀ gainLive
    rw [mul_zero]
    exact (congrFun q 0).symm.trans h.2
end

end Seeker.Return215
