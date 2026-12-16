/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_no_two_admitted_interactions_can_reproduce_the_two_successive_readings_even_with_independent_normalizations
title: Two arbitrary typed continuations cannot match the two successive readings even with different nonzero gains
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: Two arbitrary typed continuations cannot match the two successive readings even with different nonzero gains. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_original_word_reaches_the_second_Dirac_direction_even_up_to_a_common_complex_gain
import Theorems.Thm_APFSeeker_the_first_admitted_match_fixes_the_input_direction_for_any_second_test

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

theorem impossiblePair {g h : Ctx} (x : St g) (y : St h)
    (r : native y.1.2) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ (test (actual true 1) (sampleRow x) a ∧ test (sampleRow x) (sampleRow y) b) := by
  rintro ⟨p,q⟩
  exact noRay y r _ (mul_ne_zero hb (div_ne_zero ha nonzero)) (relayPair _ _ a b p q)

theorem twoWords {g h : Ctx} (u : Word Fr gTwo g) (v : Word Fr g h)
    {x : St g} {y : St h} (p : Executes step u (endpoint 1) x) (q : Executes step v x y)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ (test (sampleRow (endpoint 1)) (sampleRow x) a ∧
       test (sampleRow x) (sampleRow y) b) := by
  have e : native (endpoint 1).1.2 :=
    afterService (Orbit101.laps101 1) (Orbit101.lapRun101 1 served)
  exact impossiblePair x y (follow v q (follow u p e)) a b ha hb

theorem secondWord {h : Ctx} (v : Word Fr gTwo h) {y : St h}
    (q : Executes step v (endpoint 2) y) (b : ℂ) (hb : b ≠ 0) :
    ¬ test (sampleRow (endpoint 2)) (sampleRow y) b := by
  have e : native (endpoint 2).1.2 :=
    afterService (Orbit101.laps101 2) (Orbit101.lapRun101 2 served)
  exact noRay y (follow v q e) b hb
end

end Seeker.Return215
