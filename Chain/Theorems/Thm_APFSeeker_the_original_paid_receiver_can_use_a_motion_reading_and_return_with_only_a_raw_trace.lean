/-
APF Foundation Ledger — private research, Seeker 289
name: APFSeeker_the_original_paid_receiver_can_use_a_motion_reading_and_return_with_only_a_raw_trace
title: The original B06 service supports both the motion read and a return to every earlier paid answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 287 and 288 and the original served pair on master da0bafbd.
statement: The original B06 service supports both the motion read and a return to every earlier paid answer. Supplied original world. The later responses are offered words. A raw expression is not a paid reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_return_after_waiting_or_after_an_actual_read_restores_both_orientations_and_all_paid_futures

set_option autoImplicit false

namespace Seeker.Raw289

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
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287 Seeker.Raw288

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r u : Stage} {p q : Fin 4}

theorem trial (h : served C hr b w s (p,q)) :
    let x := cleared s
    let l := w.append clearW
    let u := l.append (history true quiet16)
    let v := (l.append (history true loop4)).append positive
    let y := doneAt true quiet16 x
    let z := doneAt true loop4 x
    served C hr b l x (p,target false q) ∧
    served C hr b u y (p,target false q) ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,u.append positive⟩ ∧
    served C hr b v z (p,target true (target false q)) ∧
    ¬ APFOne.Delta gTwo (fun k => (context89 k.2 1).1) ∧
    (∀ t r, residual C (doneAt true t x) = residual C (doneAt true r x) ↔
      knocks t % 4 = knocks r % 4 ∧ occurs t = occurs r) ∧
    (∀ m, residual C (Own281.run m y) ≠ residual C (Own281.run m z)) ∧
    joined C hr b (u.append (blockW true true)) (v.append (blockW true true))
      (blockEnd true y true) (blockEnd true z true) ∧
    joined C hr b (u.append finishW) (v.append finishW) (finishAt y) (finishAt z) ∧
    rawDepth (finishAt y) + 4 = rawDepth (finishAt z) ∧
    joined C hr b l (v.append closeW) x (closeAt z) ∧ closeAt z ≠ x ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,(v.append closeW).append positive⟩ := by
  obtain ⟨a,d,k,_,m,_⟩ := window h
  obtain ⟨_,_,r,g,_⟩ := commonEnd h
  obtain ⟨_,_,_,j,_,f,i⟩ := nativeClose h loop4 rfl rfl
  exact ⟨arm h,a,d,k,outsideDelta k (partnerFinish true _).2.1,
    fun t v => (measured h t v).1,fun t => (compareMoves h t).2.2,m,r,g,j,f,i⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    let w := (((startLeg 0 0).append resetWord).append (laps101 n)).append both
    let s := next (room101 n (source home))
    served C hr b w s (1,1) ∧
    ∀ i j : Fin 4, ∃ (a : LocalWord) (z : Room),
      let k := w.append a
      let l := k.append clearW
      let y := cleared z
      let v := (l.append (history true loop4)).append positive
      let r := doneAt true loop4 y
      served C hr b k z (i,j) ∧ z.1 = s.1 ∧
      served C hr b l y (i,target false j) ∧
      served C hr b v r (i,target true (target false j)) ∧
      residual C r ≠ residual C y ∧
      served C hr b (v.append closeW) (closeAt r) (i,target false j) ∧
      joined C hr b l (v.append closeW) y (closeAt r) ∧
      rawDepth (closeAt r) = rawDepth y + 4 ∧ closeAt r ≠ y ∧
      ¬ InClass C gTwo (launch b) ⟨gTwo,(v.append closeW).append positive⟩ := by
  obtain ⟨o,h,_⟩ := Raw288.named C hc hr b n
  refine ⟨o,h,?_⟩
  intro i j
  obtain ⟨a,z,k,g⟩ := allStarts h i j
  exact ⟨a,z,k,g,arm k,nativeClose k loop4 rfl rfl⟩

end Seeker.Raw289
