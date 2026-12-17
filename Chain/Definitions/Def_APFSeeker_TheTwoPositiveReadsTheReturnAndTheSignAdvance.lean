/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_TheTwoPositiveReadsTheReturnAndTheSignAdvance
title: Two positive answers followed by restoration and the actual sign advance
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original three commands of 188. The restoring input word starts at the actual shortened pulse endpoint. No internal vector is loaded.
statement: The history first reads the long test, then reads the short test. It then restores the held start and uses the isolated turn with later low updates. A comparison moves one high update by one position.
-/
import Theorems.Thm_APFSeeker_two_input_tests_and_their_positive_reads_run_in_series_on_the_original_three_keys
import Theorems.Thm_APFSeeker_the_two_ordinary_drawings_give_opposite_pulse_and_turn_tests

set_option autoImplicit false

namespace Seeker.Source190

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

open APFSib.EightMarks (Net HalfTurn inputAt e4Net valueOf)


open Seeker.Origin188 (probeAt result commands inspect)

def exchange : List (Fin 3) := [1,1,1,0,1,0,0,0,1,0,0,0,0]

def recovery : List (Fin 3) := [1,0,0,0,1,1,0,0,0,0,0]

def sequenceAt (n : Fin 4) : LocalWord :=
  ((probeAt n returnTest []).append (commands [1,0,0])).append inspect

def pulseEnd (s : Room) : Room := result (result s returnTest) [1,0,0]

def resetAt (n : Fin 4) : LocalWord :=
  (sequenceAt n).append (commands recovery)

def restored (s : Room) : Room := result (pulseEnd s) recovery

def afterTurn (k : ℕ) : List (Fin 3) := 2 :: List.replicate k 0

end Seeker.Source190
