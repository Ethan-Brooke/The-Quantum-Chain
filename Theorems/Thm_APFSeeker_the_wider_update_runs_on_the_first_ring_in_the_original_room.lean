/-
APF Foundation Ledger — private research, Seeker 189
name: APFSeeker_the_wider_update_runs_on_the_first_ring_in_the_original_room
title: The alternative expression runs on the original two-ring memory
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Row 1527 set-valued NOR, actual off-list addresses and the native wire test.
statement: The word computes the wider row on every original state. It has empty kept set and preserves the grid, listed cells, first input and second ring.
-/
import Definitions.Def_APFSeeker_A_Second_Wire_At_The_Same_Two_Contacts

set_option autoImplicit false

namespace Seeker.Sign189

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)

open Seeker.Origin188 (Gates answer op run turn)
open Seeker.Split150 (feedback)


theorem otherKeys : keptFrag gTwo gTwo gTwo otherTick = ∅ := by
  have noneKept : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators otherWire) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨z,hz⟩ := (APFMark.Words.what_a_wire_keeps _ _ _).1 hi
    fin_cases i <;> exact hz rfl
  change (APFMark.Words.keptFrag _ _ _ (.wire _ otherWire)).map (inrE gTwo) = _
  rw [noneKept,Finset.map_empty]

theorem vector (a : Bool) (x : Gates) :
    APFSib.EightMarks.step Wide184.wide a x =
      ![nor3 a (x 1) (x 4),nor2 (x 0) (x 2),nor2 (x 0) (x 3),nor2 (x 2) (x 4),
        nor3 a (x 0) (x 5),nor2 (x 3) (x 4),nor3 (x 1) (x 4) (x 7),nor3 (x 0) (x 5) (x 6)] := by
  funext i
  fin_cases i <;> simp [APFSib.EightMarks.step,APFSib.EightMarks.cross,Wide184.wide,
    APFSib.EightMarks.valueOf,nor2,nor3,Bool.and_assoc]

theorem first (s : Room) :
    context89 (act otherTick s).2 0 =
      ((context89 s.2 0).1,APFSib.EightMarks.step Wide184.wide
        (context89 s.2 0).1 (context89 s.2 0).2) := by
  rw [vector]
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> rfl

theorem second (s : Room) :
    context89 (act otherTick s).2 1 = context89 s.2 1 := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> rfl

theorem listed (s : Room) : (act otherTick s).2.1 = s.2.1 := by
  funext i
  fin_cases i <;> rfl

end Seeker.Sign189
