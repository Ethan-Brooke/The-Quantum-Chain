/-
APF Foundation Ledger — private research, Seeker 189
name: APFSeeker_A_Second_Wire_At_The_Same_Two_Contacts
title: A second native update at the same two contacts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original expression grammar for the first ring of the paired room and the wider drawing from 184.
statement: Only the first ring's update expressions change. Inputs, contact turn, other ring and charged questions use the existing constructors.
-/
import Definitions.Def_APFSeeker_TheSamePairTurnOnTheSecondSettlingLaw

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


/-- Input at variable 2. First-ring marks at variables 3 through 10. -/
def otherWire : Wire twoModulators.dims :=
  (fun i => .var i.val, fun i =>
    match i.val with
    | 1 => .cross (.beside (.beside (.var 2) (.var 4)) (.var 7))
    | 2 => .cross (.beside (.var 3) (.var 5))
    | 3 => .cross (.beside (.var 3) (.var 6))
    | 4 => .cross (.beside (.var 5) (.var 7))
    | 5 => .cross (.beside (.beside (.var 2) (.var 3)) (.var 8))
    | 6 => .cross (.beside (.var 6) (.var 7))
    | 7 => .cross (.beside (.beside (.var 4) (.var 7)) (.var 10))
    | 8 => .cross (.beside (.beside (.var 3) (.var 8)) (.var 9))
    | _ => .var (2 + i.val))

def otherTick : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators otherWire)

def word (c : Fin 3) : LocalWord :=
  if c = 0 then .single otherTick
  else if c = 1 then .cons (feedback 0) (.cons otherTick (.single (feedback 0)))
  else .single turn

def out (c : Fin 3) (s : Room) : Room :=
  if c = 0 then act otherTick s
  else if c = 1 then act (feedback 0) (act otherTick (act (feedback 0) s))
  else act turn s

def words : List (Fin 3) → LocalWord
  | [] => .nil _
  | c :: cs => (word c).append (words cs)

def finish (s : Room) (cs : List (Fin 3)) : Room :=
  cs.foldl (fun z c => out c z) s

def leg (n : Fin 4) (u : List (Fin 3)) : LocalWord :=
  (startLeg 0 n.val).append (words u)

def offer (n : Fin 4) (u v : List (Fin 3)) : LocalWord :=
  ((leg n u).append (words v)).append Origin188.inspect

end Seeker.Sign189
