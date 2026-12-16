/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_TheOriginalContactWordsOnTheTwoOutputSigns
title: The input reset, output turn and final question on the first ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: First ring feedback, native tick, original wire grammar and calibrated cell test.
statement: The extra wire only acts on the two signs. A high tick is surrounded by two feedbacks so every command ends at the original input.
-/
import Definitions.Def_APFSeeker_TheTwoSignsAsTheOnlyContactsOfTheServedRing

set_option autoImplicit false

namespace Seeker.Origin188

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



open Seeker.Split150 (feedback)
open Seeker.Arity187 (move moved)

/-- Off-list cells 4 and 8 are gates 3 and 7. The two listed cells come first. -/
def turnWire : Wire twoModulators.dims :=
  (fun i => .var i.val, fun i =>
    if i.val = 4 then .cross (.var 10) else if i.val = 8 then .var 6
    else .var (2 + i.val))

def turn : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators turnWire)

def command (c : Fin 3) : LocalWord :=
  if c = 0 then move true
  else if c = 1 then (move false).append (.single (feedback 0))
  else .single turn

def effect (c : Fin 3) (s : Room) : Room :=
  if c = 0 then moved true s
  else if c = 1 then act (feedback 0) (moved false s)
  else act turn s

def commands : List (Fin 3) → LocalWord
  | [] => .nil _
  | c :: cs => (command c).append (commands cs)

def result (s : Room) (cs : List (Fin 3)) : Room :=
  cs.foldl (fun z c => effect c z) s

def inspect : LocalWord := readCell (.inr (j 0 3))

def prefixAt (n : Fin 4) (u : List (Fin 3)) : LocalWord :=
  (startLeg 0 n.val).append (commands u)

def probeAt (n : Fin 4) (u v : List (Fin 3)) : LocalWord :=
  ((prefixAt n u).append (commands v)).append inspect

end Seeker.Origin188
