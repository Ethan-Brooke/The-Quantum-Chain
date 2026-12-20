/-
APF Foundation Ledger — private research, Seeker 289
name: APFSeeker_the_same_return_after_waiting_or_after_an_actual_read_restores_both_orientations_and_all_paid_futures
title: The same final word restores both phases on both histories with four extra crossings still in one source
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 287 and 288 and the original served pair on master da0bafbd.
statement: The same final word restores both phases on both histories with four extra crossings still in one source. Supplied original world. The later responses are offered words. A raw expression is not a paid reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_positive_use_and_three_native_partner_knocks_return_the_paid_class_while_the_raw_form_grows
import Theorems.Thm_APFSeeker_one_more_monitored_knock_loses_which_interval_moved_with_the_same_contact_still_enabled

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

theorem commonEnd (h : served C hr b w s (p,q)) :
    let x := cleared s
    let l := w.append clearW
    let u := l.append (history true quiet16)
    let v := (l.append (history true loop4)).append positive
    let y := doneAt true quiet16 x
    let z := doneAt true loop4 x
    joined C hr b l (u.append finishW) x (finishAt y) ∧
    joined C hr b l (v.append finishW) x (finishAt z) ∧
    joined C hr b (u.append finishW) (v.append finishW) (finishAt y) (finishAt z) ∧
    rawDepth (finishAt y) + 4 = rawDepth (finishAt z) ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,(u.append finishW).append positive⟩ ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,(v.append finishW).append positive⟩ := by
  have d := arrive h quiet16 rfl
  obtain ⟨a,k,r⟩ := finishRun h (occurs quiet16) d
    (identicalSource (cleared s) true quiet16).2
  obtain ⟨_,_,j,f,g⟩ := useAndReturn h loop4 rfl rfl
  exact ⟨k,f,sameFuture C hr b _ _ _ _ a.1 j.1 (k.2.2.1.symm.trans f.2.2.1),
    (depthGap quiet16 loop4 (cleared s) rfl).2.2,r,g⟩

theorem compareMoves (h : served C hr b w s (p,q)) (m : List Own281.Move) :
    let x := cleared s
    let l := w.append clearW
    let u := l.append (history true quiet16)
    let v := (l.append (history true loop4)).append positive
    let y := doneAt true quiet16 x
    let z := doneAt true loop4 x
    Complete C hr b (u.append (Own281.spell m)) (Own281.run m y) ∧
    Complete C hr b (v.append (Own281.spell m)) (Own281.run m z) ∧
    residual C (Own281.run m y) ≠ residual C (Own281.run m z) := by
  exact stillDifferent (motionless h) (loopRead (arm h)) (partnerFinish false q).2.1 m

theorem noPastTest (h : served C hr b w s (p,q)) :
    let l := w.append clearW
    let u := l.append (history true quiet16)
    let v := (l.append (history true loop4)).append positive
    ¬ ∃ k : WordFrom Fr gTwo,
      InClass C gTwo (launch b) ⟨k.1,(v.append finishW).append k.2⟩ ∧
      ¬ InClass C gTwo (launch b) ⟨k.1,(u.append finishW).append k.2⟩ := by
  dsimp only
  rintro ⟨k,d,e⟩
  exact e (((commonEnd h).2.2.1.2.2.2.2 k).mpr d)

end Seeker.Raw289
