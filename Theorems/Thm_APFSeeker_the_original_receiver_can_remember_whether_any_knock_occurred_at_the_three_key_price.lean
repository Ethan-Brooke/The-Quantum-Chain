/-
APF Foundation Ledger — private research, Seeker 288
name: APFSeeker_the_original_receiver_can_remember_whether_any_knock_occurred_at_the_three_key_price
title: A single clear prefix before any finite history suffices for the turn-occurrence test on the original receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 286 and 287 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: A single clear prefix before any finite history suffices for the turn-occurrence test on the original receiver. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_four_turns_can_restore_the_old_paid_class_or_leave_an_executable_positive_record

set_option autoImplicit false

namespace Seeker.Raw288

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
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r u : Stage} {p q : Fin 4}

theorem allLogs (h : served C hr b w s (1,1)) :
    ∀ i j : Fin 4, ∃ (u : LocalWord) (z : Room),
      let v := w.append u
      let w0 := v.append clearW
      let x := cleared z
      served C hr b v z (i,j) ∧ z.1 = s.1 ∧ served C hr b w0 x (i,target false j) ∧
      APFMark.Inside.firstOf x.2 = APFMark.Inside.firstOf z.2 ∧
      (∀ (a : Bool) (t : List Bool),
        let l := w0.append (history a t)
        let y := doneAt a t x
        let ij := positions a t (i,target false j)
        served C hr b l y ij ∧ (context89 y.2 1).1 = (a && occurs t) ∧
        (InClass C gTwo (launch b) ⟨gTwo,l.append positive⟩ ↔ a = true ∧ occurs t = true) ∧
        (a = true → occurs t = true → served C hr b (l.append positive) y ij) ∧
        charge (l.append positive) = keys) ∧
      (∀ t : List Bool,
        APFMark.Inside.firstOf (doneAt true t x).2 = APFMark.Inside.firstOf (doneAt false t x).2 ∧
        (doneAt true t x).1 = (doneAt false t x).1 ∧
        (residual C (doneAt true t x) = residual C (doneAt false t x) ↔ occurs t = false)) := by
  intro i j
  obtain ⟨u,z,e,g⟩ := allStarts h i j
  refine ⟨u,z,e,g,arm e,emptySource z,armedRun e,?_⟩
  intro t
  obtain ⟨_,_,r,k,_,d⟩ := comparison e t
  exact ⟨r,k,d⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    let w := (((startLeg 0 0).append resetWord).append (laps101 n)).append both
    let s := next (room101 n (source home))
    served C hr b w s (1,1) ∧
    ∀ i j : Fin 4, ∃ (u : LocalWord) (z : Room),
      let v := w.append u
      let w0 := v.append clearW
      let x := cleared z
      served C hr b v z (i,j) ∧ z.1 = s.1 ∧ served C hr b w0 x (i,target false j) ∧
      APFMark.Inside.firstOf x.2 = APFMark.Inside.firstOf z.2 ∧
      (∀ (a : Bool) (t : List Bool),
        let l := w0.append (history a t)
        let y := doneAt a t x
        let ij := positions a t (i,target false j)
        served C hr b l y ij ∧ (context89 y.2 1).1 = (a && occurs t) ∧
        (InClass C gTwo (launch b) ⟨gTwo,l.append positive⟩ ↔ a = true ∧ occurs t = true) ∧
        (a = true → occurs t = true → served C hr b (l.append positive) y ij) ∧
        charge (l.append positive) = keys) ∧
      (∀ t : List Bool,
        APFMark.Inside.firstOf (doneAt true t x).2 = APFMark.Inside.firstOf (doneAt false t x).2 ∧
        (doneAt true t x).1 = (doneAt false t x).1 ∧
        (residual C (doneAt true t x) = residual C (doneAt false t x) ↔ occurs t = false)) := by
  obtain ⟨o,h,_⟩ := Response284.named C hc hr b n
  exact ⟨o,h,allLogs h⟩

end Seeker.Raw288
