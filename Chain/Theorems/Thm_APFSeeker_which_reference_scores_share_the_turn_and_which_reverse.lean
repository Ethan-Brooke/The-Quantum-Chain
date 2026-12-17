/-
APF Foundation Ledger — private research, Seeker 222
name: APFSeeker_which_reference_scores_share_the_turn_and_which_reverse
title: A joint reference descends exactly when the two reference knocks agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Knock132, Sib 546 and 548, original B06 marks.
statement: A joint reference descends exactly when the two reference knocks agree. Two held factors of one room. No independent owner identification.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_AFixedTwoRingScoreTestOnTheServedReceiver

import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Seeker.Sheet222

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89)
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

theorem criterion (T : JointM) :
    (∀ C D : JointM, productReading C = productReading D → scoreJM C T = scoreJM D T) ↔
      T 0 1 = T 1 0 ∧ T 1 1 = -T 0 0 := by
  constructor
  · intro h
    have e := h !![1,0;0,1] !![0,0;0,0] (by decide)
    have d := h !![0,1;0,0] !![0,0;1,0] (by decide)
    simp [scoreJM,Fin.sum_univ_two] at e d
    exact ⟨d,by omega⟩
  · rintro ⟨p,q⟩ C D eq
    have a := congrArg (fun z : GaussianInt => z.re) eq
    have b := congrArg (fun z : GaussianInt => z.im) eq
    simp only [productReading] at a b
    simp only [scoreJM,Fin.sum_univ_two,p,q]
    linear_combination T 0 0 * a + T 1 0 * b

theorem referenceKnock (T : JointM) :
    knockFirst T = knockSecond T ↔ T 0 1 = T 1 0 ∧ T 1 1 = -T 0 0 := by
  constructor
  · intro e
    have d := congrFun (congrFun e 0) 0
    have h := congrFun (congrFun e 0) 1
    simp [knockFirst,knockSecond] at d h
    exact ⟨d.symm,by omega⟩
  · rintro ⟨p,q⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [knockFirst,knockSecond,p,q]

theorem otherSheet (C : JointM) :
    scoreJM C ref = (conjReading C).re + (conjReading C).im ∧
    scoreJM (knockFirst C) ref = -scoreJM (knockSecond C) ref ∧
    productReading (knockFirst C) = productReading (knockSecond C) := by
  refine ⟨?_,?_,?_⟩
  · simp [ref,scoreJM,conjReading,Fin.sum_univ_two]
    ring
  · simp [ref,scoreJM,knockFirst,knockSecond,Fin.sum_univ_two]
  · ext <;> simp [productReading,knockFirst,knockSecond] <;> ring

theorem priceSign (a b c d : Bool) :
    let s := APFMark.Inside.signZ
    let X := pairM ⟨s a,s b⟩ ⟨s c,s d⟩
    (scoreJM X ref = 2 ∨ scoreJM X ref = -2) ∧
      (0 < scoreJM X ref ↔ (if c = d then b = c else a = c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Seeker.Sheet222
