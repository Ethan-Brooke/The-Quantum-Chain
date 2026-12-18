/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_the_old_gate_one_answer_can_be_read_and_then_lost_inside_the_very_same_paid_history
title: The actual gate-one read followed by the wait leaves every listed record fixed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The actual gate-one read followed by the wait leaves every listed record fixed. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_gate_question_separates_two_recoverable_orders_with_the_whole_task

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


theorem readAndLose (h : served C hr b w s (1,1)) :
    let x := finish withdraw s
    let y := finish waitThree x
    let u := (w.append (program withdraw)).append readSecond
    let v := u.append (program waitThree)
    Complete C hr b u x ∧ served C hr b v y (2,1) ∧
    charge (program waitThree) = ∅ ∧
    (∀ f : APFOne.St gTwo → Bool, APFOne.Delta gTwo f → f y = f x) ∧
    ¬APFOne.Delta gTwo (fun t => (context89 t.2 0).2 1) ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,v.append readSecond⟩ ∧
    joined C hr b v (w.append (nativeWord 0)) y (after 0 s) := by
  obtain ⟨x,z,g,q,_⟩ := earlyPair h
  have read : cut C hr b ((w.append (program withdraw)).append readSecond)
      (finish withdraw s) earlyStage := ⟨q,x.2⟩
  have y := continueCut read waitThree
  rw [settleFirst.1] at y
  obtain ⟨e,f,grid,_⟩ := many waitThree _ (x.2.1 0)
  have all := APFOne.a_closed_word_that_keeps_no_record_changes_no_distinction_of_the_one_world
    gTwo (program waitThree) _ _ f e
  refine ⟨q,y,f,all,?_,?_,identical y z (grid.trans g)⟩
  · intro hf
    have l := all (fun t => (context89 t.2 0).2 1) hf
    change (context89 (finish waitThree (finish withdraw s)).2 0).2 1 =
      (context89 (finish withdraw s).2 0).2 1 at l
    rw [x.2.2.1,y.2.2.1] at l
    exact Bool.false_ne_true (firstInput.2.2.2.symm.trans (l.trans firstInput.2.2.1))
  · intro i
    exact Bool.false_ne_true (firstInput.2.2.2.symm.trans ((readCut y 1).1.mp i))

theorem serial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    let w := (((startLeg 0 0).append resetWord).append (laps101 n)).append both
    let s := next (room101 n (source home))
    let u := (w.append (program withdraw)).append readSecond
    let v := u.append (program waitThree)
    Complete C hr b u (finish withdraw s) ∧
    served C hr b v (finish waitThree (finish withdraw s)) (2,1) ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,v.append readSecond⟩ ∧
    joined C hr b v (w.append (nativeWord 0)) (finish waitThree (finish withdraw s)) (after 0 s) := by
  obtain ⟨q,y,_,_,_,ne,j⟩ := readAndLose (named C hc hr b n).2.1
  exact ⟨q,y,ne,j⟩

end Seeker.Response284
