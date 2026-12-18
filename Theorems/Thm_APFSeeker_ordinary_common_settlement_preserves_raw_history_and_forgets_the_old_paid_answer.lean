/-
APF Foundation Ledger — private research, Seeker 285
name: APFSeeker_ordinary_common_settlement_preserves_raw_history_and_forgets_the_old_paid_answer
title: Common settlement keeps the literal inputs recoverable and loses the earlier paid difference
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 283 and 284 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Common settlement keeps the literal inputs recoverable and loses the earlier paid difference. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_different_recoverable_starts_never_reach_two_different_rests_on_one_drive
import Theorems.Thm_APFSeeker_the_entire_raw_room_can_be_reconstructed_after_every_fixed_relative_drive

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}

theorem settledPair (h : served C hr b w s (1,1)) (v : List Bool) {p q : Fin 4}
    (a : play v earlyStage = held p) (d : play v (held 2) = held q) :
    let x := finish v (finish withdraw s)
    let y := finish v (after 0 s)
    p = q ∧ served C hr b (left w v) x (p,1) ∧ served C hr b (control w v) y (p,1) ∧
    joined C hr b (left w v) (control w v) x y ∧
    oldAnswer v x = true ∧ oldAnswer v y = false ∧ x ≠ y ∧
    ¬∃ f : (WordFrom Fr gTwo → Prop) → Bool,
      f (residual C x) = oldAnswer v x ∧ f (residual C y) = oldAnswer v y := by
  obtain ⟨x,_,z,g⟩ := comparison h v
  have t := commonRest v a d
  subst q
  rw [a] at x
  rw [d] at z
  have j := identical x z g
  obtain ⟨k,l,n⟩ := oldBit h v
  refine ⟨rfl,x,z,j,k,l,n,?_⟩
  rintro ⟨f,m,u⟩
  exact Bool.false_ne_true (l.symm.trans (u.symm.trans
    ((congrArg f j.2.2.2.1.symm).trans (m.trans k))))

theorem namedLoss (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    let w := (((startLeg 0 0).append resetWord).append (laps101 n)).append both
    let s := next (room101 n (source home))
    let x := finish waitThree (finish withdraw s)
    let y := finish waitThree (after 0 s)
    served C hr b w s (1,1) ∧
    residual C (finish withdraw s) ≠ residual C (after 0 s) ∧
    joined C hr b (left w waitThree) (control w waitThree) x y ∧
    oldAnswer waitThree x = true ∧ oldAnswer waitThree y = false ∧ x ≠ y := by
  have o := Response284.named C hc hr b n
  have h := o.2.1
  have t := settledPair h waitThree settleFirst.1 (stutter 2)
  exact ⟨o.1,h,(earlyPair h).2.2.2.2.2.2,t.2.2.2.1,oldBit h waitThree⟩

end Seeker.Raw285
