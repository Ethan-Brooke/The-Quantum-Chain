/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_the_opposed_projection_of_the_half_twisted_product_and_its_rotated_value
title: The rotated product is minus the exchanged product and the projected answer is unchanged exactly on the odd component
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: The rotated product is minus the exchanged product and the projected answer is unchanged exactly on the odd component. Supplied original world and source. The source and native timing choices are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoExchangeSignsBeforeTheOriginalWrite
import Definitions.Def_APFSib_TheHeadingTurnOfAWayItsFullTurnOnTheFirstWayOfAJointAndTheJointNegated

set_option autoImplicit false

namespace Seeker.Raw267

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open APFPaper6.TwoWays (pairOf)
open APFSib.Exclusion (headTurn)

theorem turnProduct (f : Num4) (c : ℤ × ℤ) :
    joint c (pairOf (headTurn f) (headTurn (headTurn f))) =
      joint (-1,0) (swapJ (joint c (pairOf f (headTurn f)))) := by
  apply Prod.ext <;> apply Num4.ext <;>
    simp [headTurn,pairOf,joint,num,cmul,swapJ] <;> ring

theorem halfTest (j : Joint2) :
    gainPair false (joint (-1,0) (swapJ j)) = gainPair false j ↔
      swapJ (gainPair false j) = joint (-1,0) (gainPair false j) := by
  simp [gainPair,joint,num,cmul,swapJ,Num4.ext_iff]
  omega

theorem rigidTest (c : ℤ × ℤ) (f : Num4) :
    let j := joint c (pairOf f (headTurn f))
    let k := joint c (pairOf (headTurn f) (headTurn (headTurn f)))
    gainPair false k = gainPair false j ↔
      swapJ (gainPair false j) = joint (-1,0) (gainPair false j) := by
  dsimp only
  rw [turnProduct]
  exact halfTest _

theorem zeroTrace (c : ℤ × ℤ) (f : Num4) :
    let j := joint c (pairOf f (headTurn f))
    j.1.r + j.2.y = 0 ∧ j.1.x + j.2.z = 0 := by
  dsimp only
  constructor <;> simp [joint,num,pairOf,headTurn,cmul] <;> ring

end Seeker.Raw267
