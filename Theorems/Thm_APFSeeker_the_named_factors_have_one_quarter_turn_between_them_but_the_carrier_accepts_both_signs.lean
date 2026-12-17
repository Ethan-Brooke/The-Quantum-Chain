/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_the_named_factors_have_one_quarter_turn_between_them_but_the_carrier_accepts_both_signs
title: The supplied normalization fixes a forward quarter turn while general ordered sign rows allow both orientations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: The supplied normalization fixes a forward quarter turn while general ordered sign rows allow both orientations. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_writer_reaches_the_designated_occupant_exactly_for_a_live_opposed_source
import Definitions.Def_APFSeeker_TheOrderedSignTableForComparisonWithTheTwoOriginalFactors

set_option autoImplicit false

namespace Seeker.Source241

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Fork240

open Seeker.RingTest (D J rev readD)
open APFMark.Inside (signZ)

/-- Both orientations of a quarter turn are possible prior to choosing representatives. -/
theorem allSigns (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y : D) :
    reaches C hr (initial (pairOf (row x) (row y))) ↔ y = J x ∨ y = rev (J x) := by
  rw [iffTarget C hc hr]
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [opposed,alive,row,signZ,pairOf,TwoWays.cmul,J,rev]

theorem asGiven (i j : Bool) : pairOf (row (leftRow i)) (row (rightRow j)) = factors i j := by
  cases i <;> cases j <;> rfl

theorem normalized (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool) :
    reaches C hr (cross i j) ↔ rightRow j = J (leftRow i) := by
  rw [matchingIff C hc hr]
  cases i <;> cases j <;> decide

/-- The two readings in forward order recover a literal named input. -/
theorem forward (x : D) :
    pairOf (row x) (row (J x)) = FirstPairRecord.rawJoint (decide (x.1 = x.2)) := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> rfl

theorem backward (x : D) :
    pairOf (row x) (row (rev (J x))) =
      CornerScalar.joint (-1,0) (FirstPairRecord.rawJoint (decide (x.1 = x.2))) ∧
    ∀ i, pairOf (row x) (row (rev (J x))) ≠ FirstPairRecord.rawJoint i := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> refine ⟨rfl,?_⟩ <;> intro i <;> cases i <;> decide +kernel

/-- The placement in row is a mathematical recoding, different from the installed one-ring reading. -/
theorem differentSlots (m : APFMark.Inside.St APFMark.Inside.modulator) :
    row (readD (APFMark.Inside.readsCell m)) ≠ APFMark.Inside.numOfOne m := by
  intro e
  have h := congrArg Num4.x e
  change (0 : ℤ) = signZ ((APFMark.Inside.readsCell m).2 7) at h
  unfold signZ at h
  split at h <;> omega

end Seeker.Source241
