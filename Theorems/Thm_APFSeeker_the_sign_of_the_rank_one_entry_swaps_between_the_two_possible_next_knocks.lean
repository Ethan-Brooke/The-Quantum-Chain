/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_the_sign_of_the_rank_one_entry_swaps_between_the_two_possible_next_knocks
title: The sign of the rank one entry swaps between the two possible next knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: The sign of the rank one entry swaps between the two possible next knocks. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeekerTwoPositivePortsAfterOneOfTwoHeldKnocks

set_option autoImplicit false

namespace Seeker.Track294

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem signEntry (a : Pair) : bit a = true ↔ (crossEntry a).1 < (crossEntry a).2 := by
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem matrixSign (h : paired s a) :
    bit a = true ↔ (matrixOf (asOne s) 0 1).re < (matrixOf (asOne s) 0 1).im := by
  rw [(integerEntry h).1,(integerEntry h).2,signEntry,Int.cast_lt]

theorem opposite (a : Pair) : bit (turn a false) = !bit (turn a true) := by
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem signal (a : Pair) (k : Bool) :
    decide (bit (turn a true) = bit (turn a k)) = k := by
  cases k
  · rw [opposite]
    cases bit (turn a true) <;> rfl
  · simp

theorem decode (a : Pair) (t : Bool) :
    bit (turn a (decide (bit (turn a true) = t))) = t := by
  by_cases e : bit (turn a true) = t
  · rw [decide_eq_true e,e]
  · rw [decide_eq_false e,opposite]
    revert e
    cases bit (turn a true) <;> cases t <;> decide

end Seeker.Track294
