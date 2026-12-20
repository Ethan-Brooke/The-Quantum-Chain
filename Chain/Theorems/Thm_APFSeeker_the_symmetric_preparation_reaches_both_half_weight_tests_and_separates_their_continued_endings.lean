/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_the_symmetric_preparation_reaches_both_half_weight_tests_and_separates_their_continued_endings
title: The equal signs reach both half weight offers and the two continuations allow opposite positive cell readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: The equal signs reach both half weight offers and the two continuations allow opposite positive cell readings. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_fixed_native_lists_give_the_same_paid_support_for_every_strict_division_of_the_other_event

set_option autoImplicit false

namespace Seeker.Refine314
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
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder

open Seeker.Prediction312 APFSib.TheFarEndAtTheEnds
open APFMark.Inside (signZ drawCell)

open Seeker.Odds313

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

theorem symmetric (s r : Room) : chance s (screen r) = chance r (screen s) := by
  rw [determinant,determinant]
  rw [mul_comm (component (patternOf r).1),mul_comm (component (patternOf r).2),
    ← neg_sub,neg_div,Complex.normSq_neg]

theorem signature (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let t := after 0 s
    let k := fun i => w.append (tag t i)
    chance s (screen t) = 1/2 ∧
    remaining C x w ⟨gTwo,ask t⟩ ∧ remaining C x w ⟨gTwo,ask (opposite t)⟩ ∧
    (∀ i, paid C hr x (k i) (after i (result t s))) ∧
    remaining C x (k 0) ≠ remaining C x (k 1) ∧
    (∃ z, Persistence307.paid C hr x ((k 0).append (cellTest90 4)) z) ∧
    ¬ remaining C x (k 1) ⟨gTwo,cellTest90 4⟩ ∧
    (∃ z, Persistence307.paid C hr x ((k 1).append (cellTest90 13)) z) ∧
    ¬ remaining C x (k 0) ⟨gTwo,cellTest90 13⟩ := by
  intro t k
  have half := (symmetric s t).trans (oneTurn s p.2.2.1.2.2 l r)
  have go := (native hc p t).mpr (by rw [half]; norm_num)
  have rev := (native hc p (opposite t)).mpr (by
    rw [otherWeight (turnPaid p 0),half]
    norm_num)
  have h := (success hc p t go)
  have pr := h.1.2.2.1.2.2
  have left : signAt (result t s) 0 = (false,false) := by
    unfold signAt
    rw [h.2.1]
    exact l
  have right : signAt (result t s) 1 = (false,false) := by
    unfold signAt
    rw [h.2.1]
    exact r
  have a := ending hc p t go 0
  have b := ending hc p t go 1
  refine ⟨half,go,rev,ending hc p t go,different hc p t go,
    probePaid hc a 4 ?_,?_,probePaid hc b 13 ?_,?_⟩
  · change (signAt (after 0 (result t s)) 0).1 = true
    rw [signTurn _ pr,left]
    rfl
  · intro h1
    have e := (atCut b.1 b.2.1 (by rw [b.2.2.2.1]) 4).1.mp h1
    change (signAt (after 1 (result t s)) 0).1 = true at e
    rw [signOther _ 1 0 (by decide),left] at e
    exact Bool.false_ne_true e
  · change (signAt (after 1 (result t s)) 1).1 = true
    rw [signTurn _ pr,right]
    rfl
  · intro h0
    have e := (atCut a.1 a.2.1 (by rw [a.2.2.2.1]) 13).1.mp h0
    change (signAt (after 0 (result t s)) 1).1 = true at e
    rw [signOther _ 0 1 (by decide),right] at e
    exact Bool.false_ne_true e

end Seeker.Refine314
