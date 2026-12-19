/-
APF Foundation Ledger — private research, Seeker 288
name: APFSeeker_the_same_literal_source_and_grid_run_with_and_without_the_contact
title: Every paired history preserves the ordinary source on the nose including its raw expressions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 286 and 287 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Every paired history preserves the ordinary source on the nose including its raw expressions. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_EveryUpdateOffersTheSameThreeSourceReadingsToTheOtherRing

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

open APFMark.Inside (firstOf)

theorem emptySource (s : Room) : firstOf (cleared s).2 = firstOf s.2 := by
  refine Prod.ext ?_ ?_
  · funext i
    fin_cases i
    rfl
  · funext i
    fin_cases i <;> rfl

theorem stepSource (s : Room) (a : Bool) :
    firstOf (beat a s).2 = firstOf (advance false s).2 := by
  refine Prod.ext ?_ ?_
  · funext i
    fin_cases i
    rfl
  · funext i
    fin_cases i <;> rfl

theorem stepAgrees {s t : Room} (a : Bool) (h : firstOf s.2 = firstOf t.2) :
    firstOf (beat a s).2 = firstOf (advance false t).2 := by
  have e := (APFMark.Wired.a_step_of_the_first_ring_runs_the_first_part_and_leaves_the_second s.2).1
  have d := (APFMark.Wired.a_step_of_the_first_ring_runs_the_first_part_and_leaves_the_second t.2).1
  rw [h] at e
  exact (stepSource s a).trans (e.trans d.symm)

theorem originalSource (s : Room) (a : Bool) :
    firstOf (blockEnd a s true).2 = firstOf (after 0 s).2 := by
  have k := stepSource (startTurn s) a
  have e := stepAgrees a (stepAgrees a (stepAgrees a k))
  rw [← exactReturn s]
  exact e

theorem blockSame {s t : Room} (a c : Bool) (h : firstOf s.2 = firstOf t.2) :
    firstOf (blockEnd a s c).2 = firstOf (blockEnd false t c).2 := by
  cases c
  · exact (stepAgrees a h).trans (stepSource t false).symm
  · have e := (APFMark.Wired.a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part s.2).1
    have d := (APFMark.Wired.a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part t.2).1
    rw [h] at e
    exact (originalSource s a).trans ((e.trans d.symm).trans (originalSource t false).symm)

theorem identicalSource (s : Room) (a : Bool) (t : List Bool) :
    firstOf (doneAt a t s).2 = firstOf (doneAt false t s).2 ∧ (doneAt a t s).1 = s.1 := by
  have bothRuns (l : List Bool) (x y : Room) (k : firstOf x.2 = firstOf y.2) :
      firstOf (doneAt a l x).2 = firstOf (doneAt false l y).2 ∧ (doneAt a l x).1 = x.1 := by
    induction l generalizing x y with
    | nil => exact ⟨k,rfl⟩
    | cons c l ih =>
      have d := ih _ _ (blockSame a c k)
      have g : (blockEnd a x c).1 = x.1 := by cases c <;> rfl
      exact ⟨d.1,d.2.trans g⟩
  exact bothRuns t s s rfl

end Seeker.Raw288
