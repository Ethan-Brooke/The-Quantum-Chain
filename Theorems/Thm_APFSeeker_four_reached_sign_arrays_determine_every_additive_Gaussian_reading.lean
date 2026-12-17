/-
APF Foundation Ledger — private research, Seeker 231
name: APFSeeker_four_reached_sign_arrays_determine_every_additive_Gaussian_reading
title: The four signed arrays resolve four times every integer array and determine all additive Gaussian readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565, JointSheets, Seeker 132, 222 and 230A.
statement: The four signed arrays resolve four times every integer array and determine all additive Gaussian readings.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Theorems.Thm_APFSeeker_the_double_knock_reverses_one_reading_and_fixes_the_other_on_the_same_raw_pair

set_option autoImplicit false

namespace Seeker.Test231

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222

/-- This is a reconstruction formula, with no division in the raw lattice. -/
theorem expandPair (z w : GaussianInt) (X : JointM) :
    let A := pairM z w
    let B := twice A
    let third := knockSecond B
    let V := twice third
    scoreJM X A • A + scoreJM X B • B + scoreJM X third • third + scoreJM X V • V =
      ((z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2)) • X := by
  intro A B third V
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V,third,B,A,twice,pairM,knockFirst,knockSecond,scoreJM,Fin.sum_univ_two] <;> ring

theorem expandHeld (m : Memory) (X : JointM) :
    let A := joint m
    let B := twice A
    let third := knockSecond B
    let V := twice third
    scoreJM X A • A + scoreJM X B • B + scoreJM X third • third + scoreJM X V • V =
      (4 : ℤ) • X := by
  have weight (k : Fin 2) : (num m k).re ^ 2 + (num m k).im ^ 2 = 2 := by
    rw [parts]
    cases (context89 m k).2 3 <;> cases (context89 m k).2 7 <;> decide
  have e := expandPair (num m 0) (num m 1) X
  dsimp only at e
  rw [weight,weight] at e
  exact e

theorem determine (m : Memory) (R T : JointM →+ GaussianInt) :
    let A := joint m
    let B := twice A
    let third := knockSecond B
    let V := twice third
    R A = T A → R B = T B → R third = T third → R V = T V → ∀ X, R X = T X := by
  intro A B third V a b u v X
  have e : scoreJM X A • A + scoreJM X B • B + scoreJM X third • third + scoreJM X V • V =
      (4 : ℤ) • X := expandHeld m X
  have eq : (4 : ℤ) • R X = (4 : ℤ) • T X := by
    rw [← map_zsmul,← map_zsmul,← e]
    simp only [map_add,map_zsmul,a,b,u,v]
  rw [zsmul_eq_mul,zsmul_eq_mul] at eq
  exact mul_left_cancel₀ (by decide) eq

theorem orbit (A : JointM) :
    let B := twice A
    let third := knockSecond B
    let V := twice third
    knockFirst A = -third ∧ knockFirst B = -V ∧ knockFirst third = A ∧ knockFirst V = B ∧
    knockSecond A = V ∧ knockSecond B = third ∧ knockSecond third = -B ∧ knockSecond V = -A := by
  intro B third V
  refine ⟨?_,?_,?_,?_,?_,rfl,?_,?_⟩ <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [V,third,B,twice,knockFirst,knockSecond]

end Seeker.Test231
