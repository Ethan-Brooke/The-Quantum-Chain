/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_InterruptionsOfTheKnockOnTheFirstRing
title: Interruptions of the knock on the first ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The 190 held-cycle experiment, 188 commands, and two ordinary successive knocks to reach the other low phase.
statement: The pulse is one high command and k low commands. The initial gates and choice of commands are separate arguments. The longer preparation starts at the same low phase.
-/
import Theorems.Thm_APFSeeker_the_two_positive_questions_and_the_sign_turn_share_one_original_trial

set_option autoImplicit false

namespace Seeker.Withdraw191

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

open Seeker.Origin188 (probeAt prefixAt result commands inspect)
open Seeker.Source190 (predict ordinary drawing possible Row)


def pulse (k : ℕ) : List (Fin 3) := 1 :: List.replicate k 0

def respond (w : Net 8) (x : Gates) (u : List (Fin 3)) : Gates :=
  u.foldl (fun s c => Source190.command w c s) x

def oppositeStart : List (Fin 3) := [1,1,1,1,0,0,0,0]

end Seeker.Withdraw191
