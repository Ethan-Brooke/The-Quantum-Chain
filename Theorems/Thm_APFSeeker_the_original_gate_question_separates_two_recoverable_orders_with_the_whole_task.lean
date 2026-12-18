/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_the_original_gate_question_separates_two_recoverable_orders_with_the_whole_task
title: From one paid B06 trial the two orders settle and disagree, while the earlier distinction is lost
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: From one paid B06 trial the two orders settle and disagree, while the earlier distinction is lost. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_same_held_return_can_settle_the_early_input_and_merge_it_with_the_old_twin
import Theorems.Thm_APFSeeker_the_unsettled_gate_is_detectable_but_is_no_listed_distinction_of_the_original_world

set_option autoImplicit false

namespace Seeker.Response284

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}


theorem noLaterSeparator (h : served C hr b w s (1,1)) (q : WordFrom Fr gTwo) :
    (InClass C gTwo (launch b) ⟨q.1,(left w waitThree).append q.2⟩ ↔
     InClass C gTwo (launch b) ⟨q.1,(control w waitThree).append q.2⟩) ∧
    (InClass C gTwo (launch b) ⟨q.1,(left w back).append q.2⟩ ↔
     InClass C gTwo (launch b) ⟨q.1,(control w back).append q.2⟩) :=
  ⟨(waitLoss h).1.2.2.2.2 q,(routes h).2.2.2.2.2.2.2.2.2 q⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    let w := (((startLeg 0 0).append resetWord).append (laps101 n)).append both
    let s := next (room101 n (source home))
    let x := finish withdraw s
    let z := after 0 s
    served C hr b w s (1,1) ∧
    Complete C hr b ((w.append (program withdraw)).append readSecond) x ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,(w.append (nativeWord 0)).append readSecond⟩ ∧
    residual C x ≠ residual C z ∧
    joined C hr b (left w waitThree) (control w waitThree)
      (finish waitThree x) (finish waitThree z) ∧
    served C hr b (lowFirst w) (beforeEnd s) (2,1) ∧
    cut C hr b (lowLast w) (afterEnd s) afterLow ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,(lowFirst w).append readFirst⟩ ∧
    Complete C hr b ((lowLast w).append readFirst) (afterEnd s) ∧
    joined C hr b (lowFirst w) (control w back) (beforeEnd s) (finish back z) ∧
    served C hr b ((lowFirst w).append (program waitThree)) (finish waitThree (beforeEnd s)) (2,1) ∧
    served C hr b ((lowLast w).append (program waitThree)) (finish waitThree (afterEnd s)) (0,1) ∧
    served C hr b (((lowLast w).append readFirst).append (program waitThree))
      (finish waitThree (afterEnd s)) (0,1) := by
  have o := Orient283.named C hc hr b
  have h := commonPaid (o.2.2.2 n).1
  obtain ⟨_,_,_,pos,neg,_,ne⟩ := earlyPair h
  obtain ⟨x,y,l,r,_,eq⟩ := routes h
  exact ⟨o.1,h,pos,neg,ne,(waitLoss h).1,x,y,l,r,eq,finishBoth h⟩

end Seeker.Response284
