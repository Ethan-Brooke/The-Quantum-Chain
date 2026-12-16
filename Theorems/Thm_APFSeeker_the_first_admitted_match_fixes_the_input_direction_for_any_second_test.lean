/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_first_admitted_match_fixes_the_input_direction_for_any_second_test
title: Matching the first reading up to scale fixes what a second match must produce without assuming equality of rooms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: Matching the first reading up to scale fixes what a second match must produce without assuming equality of rooms. The original supplied trial and the shifted readings are fixed.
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

theorem first : test (actual true 1) (actual true 2) nativeGain := by
  have lo : 0 < theta := by unfold theta; positivity
  have hi : theta < Real.pi := by unfold theta; linarith [Real.pi_pos]
  have p : (2*((1:ℕ):ℝ)+1)*theta = 2*Real.pi := by
    unfold theta
    norm_num
    ring
  exact (moving 1 theta p lo hi).2

theorem nonzero : nativeGain ≠ 0 := by
  intro h
  have u : nativeGain * Complex.cos (((1:ℝ):ℂ) * ((Real.pi/4 : ℝ):ℂ)) = 2 := factors.1
  rw [h,zero_mul] at u
  norm_num at u

theorem relayPair (F G : Packet) (a b : ℂ)
    (p : test (actual true 1) F a) (q : test F G b) :
    test (actual true 2) G (b * (a / nativeGain)) := by
  have k := first
  unfold test fits at p q k ⊢
  rw [k,mulVec_smul,smul_smul,mul_assoc b,div_mul_cancel₀ _ nonzero]
  rw [p,mulVec_smul,smul_smul] at q
  exact q
end

end Seeker.Return215
