/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_the_same_three_fixed_words_have_the_predicted_support_on_every_paid_receiver
title: Keep one pair of reference settings fixed while varying the whole incoming paid prefix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: Keep one pair of reference settings fixed while varying the whole incoming paid prefix. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_second_branch_can_be_tested_again_on_a_different_axis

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

theorem later (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (q : paid C hr y v z) (u : Room) (n : ℕ)
    (mid : chance (opposite (after 0 s)) (screen u) = 1/2) :
    let t := after 0 s
    let b := landed t 3 z
    let f := (rightFirst s).append (stageWord u n)
    (remaining C y v ⟨gTwo,f⟩ ↔ 0 < chance z (screen t)) ∧
    (0 < chance z (screen t) →
      paid C hr y (v.append f) (landed u n b) ∧ chance b (screen u) = 1/2 ∧
      chance z (screen t * screen u * screen t) = chance z (screen t) * chance b (screen u)) := by
  intro t b f
  have lift : remaining C y v ⟨gTwo,f⟩ → 0 < chance z (screen t) := by
    intro h
    obtain ⟨i,g⟩ := (q.2.2.2.2.2 f).mp h |>.1
    obtain ⟨j,d,_⟩ := (executes_append step (rightFirst s) (stageWord u n) z i).mp g
    obtain ⟨k,e,_⟩ := (executes_append step (ask t) (turns 3) z j).mp d
    exact (lit t z).mpr ((executes z _).mp ⟨k,e⟩)
  by_cases h : 0 < chance z (screen t)
  case neg => exact ⟨iff_of_false (fun z0 => h (lift z0)) h,fun g => (h g).elim⟩
  have g := (stagePaid hc q t 3 h).1
  have a : alignedAt 3 (opposite t) := (reference p (l.trans r.symm) 3).2
  have eq := conditionalRead (A := screen u) hc q a (target (turnPaid p 0)).symm h
    (flipValid (rayData (received u)).2.2.1)
  have pos : 0 < chance b (screen u) := by unfold b; rw [eq.1.trans mid]; norm_num
  have full : paid C hr y (v.append f) (landed u n b) := by
    unfold f rightFirst
    rw [← Word.append_assoc]
    exact (stagePaid hc g u n pos).1
  exact ⟨⟨lift,fun _ => full.2.1⟩,fun _ => ⟨full,eq.1.trans mid,eq.2.2⟩⟩

theorem allInputs (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (q : paid C hr y v z) :
    supported C y v z (refined s) (threeWay (after 0 s) (1/2)) := by
  let t := after 0 s
  obtain ⟨m,d⟩ := secondHalf hc p l r
  refine ⟨(lists t (a := 1/2) (by norm_num) (by norm_num)).2.1,?_⟩
  intro i
  fin_cases i
  · change remaining C y v ⟨gTwo,stageWord (opposite t) 1⟩ ↔ 0 < chance z (1-screen t)
    rw [stageIff hc q,oppositeEffect (turnPaid p 0)]
  · change _ ↔ 0 < chance z (threeWay t (1/2) 1)
    rw [(weights z t (1/2)).2.1,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 1/2)]
    exact (later hc p l r q _ 0 d).1
  · change _ ↔ 0 < chance z (threeWay t (1/2) 2)
    rw [(weights z t (1/2)).2.2,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 1-1/2)]
    exact (later hc p l r q _ 2 m).1

end Seeker.Serial315
