/-
APF Foundation Ledger — private research, Seeker 288
name: APFSeeker_four_turns_can_restore_the_old_paid_class_or_leave_an_executable_positive_record
title: The original four-turn loop restores the paid class without contact and records an actual turn with it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 286 and 287 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The original four-turn loop restores the paid class without contact and records an actual turn with it. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_four_short_controls_characterize_the_whole_one_bit_observation_law
import Theorems.Thm_APFSeeker_the_detector_and_the_silent_control_have_equal_paid_futures_exactly_before_any_knock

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

theorem backAtPhase (p q : Fin 4) :
    positions false [true,true,true,true] (p,q) = (p,q) ∧
    (positions true [true,true,true,true] (p,q)).1 = p := by
  revert p q
  decide +kernel

theorem roundTrip (h : served C hr b w s (p,q)) :
    let t := [true,true,true,true]
    let l := w.append clearW
    let x := cleared s
    let u := doneAt false t x
    let v := doneAt true t x
    joined C hr b l (l.append (history false t)) x u ∧
    APFMark.Inside.firstOf v.2 = APFMark.Inside.firstOf u.2 ∧ v.1 = u.1 ∧
    residual C v ≠ residual C x ∧
    Complete C hr b ((l.append (history true t)).append positive) v ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,(l.append (history false t)).append positive⟩ := by
  let t := [true,true,true,true]
  have d := (armedRun h false t).1
  rw [(backAtPhase p (target false q)).1] at d
  have g := (identicalSource (cleared s) false t).2
  have bothRuns := comparison h t
  have neg := (armedRun h false t).2.2.1
  exact ⟨Own281.samePhase (arm h) d g.symm,bothRuns.2.2.1,bothRuns.2.2.2.1,
    opposite h h t [] false rfl rfl,((armedRun h true t).2.2.2.1 rfl rfl).1,
    fun e => Bool.false_ne_true (neg.mp e).1⟩

end Seeker.Raw288
