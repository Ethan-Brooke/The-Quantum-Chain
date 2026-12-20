/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_the_original_second_branch_can_be_tested_again_on_a_different_axis
title: A successful second branch has two repeatable successor tests with equal readings on the same prefix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: A successful second branch has two repeatable successor tests with equal readings on the same prefix. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoRepeatableQuestionsOnOneAlignedPreparation

set_option autoImplicit false

namespace Seeker.Serial315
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

open Seeker.Refine314

variable {C : NNReal} {hr : Respects C} {x s y z : Room} {w v : Offer}

theorem checkedWord {r d : Room} {n : ℕ} (hc : 1 ≤ C) (p : paid C hr x w s)
    (ref : alignedAt n r) (e : screen z = ray (received r))
    (other : screen d = 1-screen z) (m : ℕ) (go : 0 < chance s (screen z)) :
    tested C hr x w s (stageWord z n) (stageWord d m) (landed z n s) := by
  obtain ⟨q,_,_,_,again,blocked⟩ := stable hc p ref e other m go
  obtain ⟨a,b,c⟩ := (executes_append step w (stageWord z n) ..).mp q.1
  rw [uniqueEnd w b p.1] at c
  exact ⟨q,c,again.2.1,blocked⟩

theorem secondHalf (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let t := after 0 s
    chance (opposite t) (screen s) = 1/2 ∧
    chance (opposite t) (screen (opposite s)) = 1/2 := by
  intro t
  have a := (signature hc p l r).1
  have j : chance (opposite t) (screen s) = 1/2 := by
    rw [symmetric,otherWeight (turnPaid p 0),a]
    norm_num
  exact ⟨j,by rw [otherWeight p,j]; norm_num⟩

theorem allFour (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    recovers C hr x w s := by
  let t := after 0 s
  have j : paid C hr x (w.append (nativeWord 0)) t := turnPaid p 0
  have e := l.trans r.symm
  have a : alignedAt 1 t := (reference p e 1).2
  have b : alignedAt 3 (opposite t) := (reference p e 3).2
  have c : alignedAt 0 s := e
  have d : alignedAt 2 (opposite s) := (reference p e 2).2
  have eq {h : Room} {v0 : Offer} (f : paid C hr x v0 h) :
      screen (opposite h) = ray (received h) := by
    rw [oppositeEffect f,screen,sub_sub_cancel]
  have rev {h : Room} {v0 : Offer} (f : paid C hr x v0 h) :
      screen h = 1-screen (opposite h) := by rw [oppositeEffect f,sub_sub_cancel]
  have h : chance s (screen t) = 1/2 := (signature hc p l r).1
  have pos : 0 < chance s (screen t) := by rw [h]; norm_num
  have q := (stagePaid hc p t 3 pos).1
  have hn := secondHalf hc p l r
  have split (u : Room) (v1 : chance (opposite t) (screen u) = 1/2) :
      0 < chance (landed t 3 s) (screen u) := by
    rw [(conditionalRead (A := screen u) hc p b (target j).symm pos
      (flipValid (rayData (received u)).2.2.1)).1,v1]
    norm_num
  refine ⟨checkedWord hc p a (eq j) (rev j) 3 ?_,
    checkedWord hc p b (target j).symm (oppositeEffect j) 1 pos,
    checkedWord hc q c (eq p) (rev p) 2 (split _ hn.2),
    checkedWord hc q d (target p).symm (oppositeEffect p) 0 (split _ hn.1)⟩
  rw [otherWeight j,h]
  norm_num

end Seeker.Serial315
