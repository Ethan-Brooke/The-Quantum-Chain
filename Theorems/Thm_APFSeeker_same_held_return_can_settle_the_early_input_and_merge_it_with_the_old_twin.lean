/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_same_held_return_can_settle_the_early_input_and_merge_it_with_the_old_twin
title: Three quiet updates at rest erase a real early distinction before the identical returning drive
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Three quiet updates at rest erase a real early distinction before the identical returning drive. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_failure_to_transport_gate_zero_identifies_two_actually_distinguished_original_cuts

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


theorem doubleReturn (h : served C hr b w s a) :
    served C hr b (w.append (program back)) (finish back s) (-a.1,a.2) ∧
    joined C hr b w ((w.append (program back)).append (program back))
      s (finish back (finish back s)) := by
  have x := paid h back (reenter a.1)
  have y := paid x back (reenter (-a.1))
  rw [neg_neg] at y
  have g := (many back s (h.2.1 0)).2.2.1
  have f := (many back _ (x.2.1 0)).2.2.1
  exact ⟨x,Own281.samePhase h y (f.trans g).symm⟩

theorem waitLoss (h : served C hr b w s (1,1)) :
    joined C hr b (left w waitThree) (control w waitThree)
      (finish waitThree (finish withdraw s)) (finish waitThree (after 0 s)) ∧
    joined C hr b (left w waitThree) (w.append (nativeWord 0))
      (finish waitThree (finish withdraw s)) (after 0 s) := by
  obtain ⟨x,_,z,g⟩ := comparison h waitThree
  rw [settleFirst.1] at x
  rw [stutter] at z
  have c := (earlyPair h).2.1
  exact ⟨identical x z g,identical x c (g.trans (many waitThree _ (c.2.1 0)).2.2.1)⟩

theorem routes (h : served C hr b w s (1,1)) :
    served C hr b (lowFirst w) (beforeEnd s) (2,1) ∧
    cut C hr b (lowLast w) (afterEnd s) afterLow ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,(lowFirst w).append readFirst⟩ ∧
    Complete C hr b ((lowLast w).append readFirst) (afterEnd s) ∧
    charge ((lowFirst w).append readFirst) = keys ∧
    joined C hr b (lowFirst w) (control w back) (beforeEnd s) (finish back (after 0 s)) := by
  obtain ⟨x,y,z,g⟩ := comparison h back
  rw [merge.1] at x
  rw [reenter,show -(1 : Fin 4) = 3 by decide] at y
  rw [reenter,show -(2 : Fin 4) = 2 by decide] at z
  have no : ¬InClass C gTwo (launch b) ⟨gTwo,(lowFirst w).append readFirst⟩ :=
    fun e => Bool.false_ne_true ((show (held 2).2 0 = false from rfl).symm.trans
      ((readCut x 0).1.mp e))
  exact ⟨x,y,no,(readCut y 0).2.1 firstInput.2.1,(readCut x 0).2.2,identical x z g⟩

theorem finishBoth (h : served C hr b w s (1,1)) :
    served C hr b ((lowFirst w).append (program waitThree)) (finish waitThree (beforeEnd s)) (2,1) ∧
    served C hr b ((lowLast w).append (program waitThree)) (finish waitThree (afterEnd s)) (0,1) ∧
    served C hr b (((lowLast w).append readFirst).append (program waitThree))
      (finish waitThree (afterEnd s)) (0,1) := by
  obtain ⟨x,y,_,read,_⟩ := routes h
  have cutRead : cut C hr b ((lowLast w).append readFirst) (afterEnd s) afterLow :=
    ⟨read,y.2⟩
  have l := continueCut y waitThree
  have r := continueCut cutRead waitThree
  rw [settleFirst.2] at l r
  exact ⟨paid x waitThree (stutter 2),l,r⟩

end Seeker.Response284
