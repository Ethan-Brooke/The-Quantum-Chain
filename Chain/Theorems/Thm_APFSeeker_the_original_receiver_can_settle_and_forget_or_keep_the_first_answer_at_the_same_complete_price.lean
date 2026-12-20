/-
APF Foundation Ledger — private research, Seeker 285
name: APFSeeker_the_original_receiver_can_settle_and_forget_or_keep_the_first_answer_at_the_same_complete_price
title: The original receiver can remember or forget at the same complete price on the same source
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 283 and 284 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The original receiver can remember or forget at the same complete price on the same source. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_feedback_arriving_after_the_two_histories_settle_can_no_longer_recover_the_answer

set_option autoImplicit false

namespace Seeker.Raw285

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
open Seeker.Response284

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n k : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    let w := (((startLeg 0 0).append resetWord).append (laps101 n)).append both
    let s := next (room101 n (source home))
    let x := finish withdraw s
    let y := after 0 s
    let l := (w.append (program withdraw)).append (series (k+5))
    let r := (latePrefix w).append (series (k+5))
    let a := receiving (k+5) x
    let d := receiving (k+5) y
    served C hr b w s (1,1) ∧
    Complete C hr b (earlyPrefix w) x ∧
    residual C x ≠ residual C y ∧ charge (series (k+5)) = ∅ ∧
    joined C hr b (left w waitThree) (control w waitThree)
      (finish waitThree x) (finish waitThree y) ∧
    oldAnswer waitThree (finish waitThree x) = true ∧
    oldAnswer waitThree (finish waitThree y) = false ∧
    served C hr b l a (3,1) ∧ served C hr b r d (2,1) ∧
    Complete C hr b (l.append checkFive) a ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,r.append checkFive⟩ ∧
    residual C a ≠ residual C d ∧
    served C hr b (((earlyPrefix w).append (series (k+5))).append checkFive) a (3,1) ∧
    joined C hr b ((left w waitThree).append (series (k+5)))
      ((control w waitThree).append (series (k+5)))
      (receiving (k+5) (finish waitThree x)) (receiving (k+5) (finish waitThree y)) := by
  obtain ⟨o,h,ne,j,t,f,_⟩ := namedLoss C hc hr b n
  obtain ⟨a,d,yes,no,_,apart⟩ := capture h k
  obtain ⟨p,_,q⟩ := serialCapture h k
  exact ⟨o,h,p,ne,emptySeries _,j,t,f,a,d,yes,no,apart,q,(delayed h (k+5)).2.2.1⟩

end Seeker.Raw285
