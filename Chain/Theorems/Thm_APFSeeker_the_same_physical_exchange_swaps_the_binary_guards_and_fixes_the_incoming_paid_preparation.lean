/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_the_same_physical_exchange_swaps_the_binary_guards_and_fixes_the_incoming_paid_preparation
title: Exchanging the original interiors swaps acceptance of the two binary questions across every paid input
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: Exchanging the original interiors swaps acceptance of the two binary questions across every paid input. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_exchange_interchanges_the_two_possible_endings_at_the_symmetric_cut
import Theorems.Thm_APFSeeker_the_symmetric_preparation_reaches_both_half_weight_tests_and_separates_their_continued_endings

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

open Seeker.Frame194 (exchangeWord exchangeRoom swapCtx exchangeCost exchangeRuns)
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

theorem crossSwap (s : Room) (h : ∀ i, held (context89 s.2 i))
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (z : Room) (h2 : ∀ i, held (context89 (after 0 s).2 i))
    (h3 : ∀ i, held (context89 (after 0 (after 0 s)).2 i)) :
    let u := patternOf (after 0 s)
    let v := patternOf (opposite (after 0 s))
    differs u (patternOf (exchangeRoom z)) = differs v (patternOf z) ∧
    differs v (patternOf (exchangeRoom z)) = differs u (patternOf z) := by
  have a : patternOf (after 0 s) = ((true,false),(false,false)) := by
    rw [patternOf,signTurn _ h,signOther _ 0 1 (by decide),l,r]
    rfl
  have b : patternOf (opposite (after 0 s)) = ((false,true),(false,false)) := by
    rw [opposite,patternOf,signTurn _ h3,signTurn _ h2,signTurn _ h,l,
      signOther _ 0 1 (by decide),signOther _ 0 1 (by decide),signOther _ 0 1 (by decide),r]
    rfl
  have c : patternOf (exchangeRoom z) = ((patternOf z).2,(patternOf z).1) := by
    simp only [patternOf,signAt,(swapCtx z).1,(swapCtx z).2]
  have all : ∀ p : Pattern,
      differs ((true,false),(false,false)) (p.2,p.1) = differs ((false,true),(false,false)) p ∧
      differs ((false,true),(false,false)) (p.2,p.1) = differs ((true,false),(false,false)) p := by
    decide +kernel
  intro u v
  unfold u v
  rw [a,b,c]
  exact all _

theorem binarySwap (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    {y z : Room} {v : Offer} (q : paid C hr y v z) :
    let u := coarse (after 0 s)
    let k := v.append exchangeWord
    paid C hr y k (exchangeRoom z) ∧
    (remaining C y k ⟨gTwo,u 1⟩ ↔ remaining C y v ⟨gTwo,u 0⟩) ∧
    (remaining C y k ⟨gTwo,u 0⟩ ↔ remaining C y v ⟨gTwo,u 1⟩) := by
  intro u k
  have f := crossSwap s p.2.2.1.2.2 l r z (turnPaid p 0).2.2.1.2.2
    (turnPaid (turnPaid p 0) 0).2.2.1.2.2
  have tst (a b : Room) (e : differs (patternOf a) (patternOf (exchangeRoom z)) =
      differs (patternOf b) (patternOf z)) :
      remaining C y k ⟨gTwo,ask a⟩ ↔ remaining C y v ⟨gTwo,ask b⟩ :=
    (paidTest hc (exchange q) _).2.2.1.trans
      ((iff_of_eq (congrArg (fun c => c = true) e)).trans (paidTest hc q _).2.2.1.symm)
  exact ⟨exchange q,tst (after 0 s) (opposite (after 0 s)) f.1,tst (opposite (after 0 s)) (after 0 s) f.2⟩

end Seeker.Refine314
