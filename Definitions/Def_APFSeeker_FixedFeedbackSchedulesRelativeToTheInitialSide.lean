/-
APF Foundation Ledger — private research, Seeker 192
name: APFSeeker_FixedFeedbackSchedulesRelativeToTheInitialSide
title: Schedules using feedback and the first ring update
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The actual move fragment either advances under the current input or changes the input once before advancing. The list is fixed relative to the starting input.
statement: False means the original drive, true its opposite. Adjacent different levels use one feedback each. The word and endpoint functions do not inspect the starting phase.
-/
import Definitions.Def_APFSeeker_AnyReturnToRestUsingOnlyTheInputOfTheRing

set_option autoImplicit false

namespace Seeker.Revive192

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

open Seeker.Withdraw191 (pulse respond oppositeStart joined waitLow)
open APFSib.EightMarks (MeetsAll)


open Seeker.Arity187 (move moved)

def controls : List Bool := [true,false,false,true,false,false,false,true,true,true,true]

def schedule (d : Bool) : List Bool → LocalWord
  | [] => .nil _
  | c :: cs => (move (d == c)).append (schedule c cs)

def target (s : Room) (d : Bool) : List Bool → Room
  | [] => s
  | c :: cs => target (moved (d == c) s) c cs

def side (d : Bool) : List Bool → Bool
  | [] => d
  | c :: cs => side c cs

def back : LocalWord := schedule false controls

def previous (s : Room) : Room := target s false controls

def forward : LocalWord := Erase151.bare 0 4

def successor (s : Room) : Room := cut 0 s 4

def scheduleResult (s : Room) (base d : Bool) (x : Gates) (u : List Bool) : Prop :=
  context89 (target s d u).2 0 =
    (xor base (side d u),follow e4Net x (u.map (fun a => xor base a)))

end Seeker.Revive192
