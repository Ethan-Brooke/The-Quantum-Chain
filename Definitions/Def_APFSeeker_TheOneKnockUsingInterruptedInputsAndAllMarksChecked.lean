/-
APF Foundation Ledger — private research, Seeker 187
name: APFSeeker_TheOneKnockUsingInterruptedInputsAndAllMarksChecked
title: A continuous interrogation from one held phase to the next
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original feedback, unmodified synchronous tick and calibrated scan of all marks. The finite schedule was found by searching for witnesses for each possible source.
statement: Rows carry the intended input and predicted pre-update readings. Only the input is changed. No internal state in the table is loaded by these words.
-/
import Theorems.Thm_APFSeeker_one_served_ring_fixes_both_update_maps_and_all_mark_preserving_wirings

set_option autoImplicit false

namespace Seeker.Arity187
open APFSib.EightMarks (Net inputAt run Halves ReadByTwo QuarterTurns HalfTurn relabelNet e4Net)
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
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)
open APFSib.EightMarks (cross valueOf step_relabel e4Net_step_is_eightStep)


open Seeker.Split150 (feedback)
open Seeker.Trace150 (scan gates)

/-- The input and eight current readings before each update. The last row
    allows the receiver to finish at the ordinary next held phase. -/
def rows : List Ring := [
  (true,![true,false,false,true,false,false,true,false]),
  (true,![false,false,false,true,false,false,true,false]),
  (false,![false,true,false,true,false,false,true,false]),
  (false,![true,true,false,true,false,false,false,false]),
  (false,![true,false,false,true,true,false,false,true]),
  (true,![false,false,false,false,true,false,false,true]),
  (true,![false,true,true,false,false,false,false,true]),
  (false,![false,false,true,false,false,true,false,true]),
  (false,![false,false,true,false,true,true,false,false]),
  (true,![true,false,true,false,true,false,true,false]),
  (false,![false,false,false,false,false,false,true,false]),
  (false,![true,true,true,true,false,true,true,false]),
  (true,![true,false,false,false,false,false,false,false]),
  (false,![false,false,false,true,false,true,true,true]),
  (true,![false,true,false,true,false,false,false,false])]

def aligned (x : Gates) : List Ring → Prop
  | [] => x = eight 1
  | z :: zs => z.2 = x ∧ aligned (eightStep z.1 z.2) zs

def move (same : Bool) : LocalWord :=
  if same then .single (tick 0) else .cons (feedback 0) (.single (tick 0))

def moved (same : Bool) (s : Room) : Room :=
  if same then act (tick 0) s else cut 0 s 1

/-- Skip the feedback when the input is already in the requested position. -/
noncomputable def walk (w : Net 8) (a : Bool) : List Ring → LocalWord
  | [] => .nil _
  | z :: zs => ((move (a == z.1)).append
      (scan 0 (APFSib.EightMarks.step w z.1 z.2) scratch gates)).append (walk w z.1 zs)

def endpoint (s : Room) (a : Bool) : List Ring → Room
  | [] => s
  | z :: zs => endpoint (moved (a == z.1) s) z.1 zs

def predicts (w : Net 8) (zs : List Ring) : Prop :=
  ∀ z ∈ zs, APFSib.EightMarks.step w z.1 z.2 = eightStep z.1 z.2

end Seeker.Arity187
