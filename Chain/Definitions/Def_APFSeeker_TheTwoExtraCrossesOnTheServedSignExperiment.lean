/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_TheTwoExtraCrossesOnTheServedSignExperiment
title: Two additional crosses with their own changing states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The simultaneous NOR grammar, the reading marks 3 and 7, and the input command alphabet.
statement: Each extra cross has outgoing and incoming connections. The extra signals can both change. This is a representation of the questions, with no additional installed device assumed.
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



open APFSib.EightMarks (Net)

abbrev Ten := Fin 10 → Bool

def wider : Net 10 := fun i =>
  match i.val with
  | 0 => {none, some 7}
  | 1 => {some 0, some 2}
  | 2 => {some 0, some 3}
  | 3 => {some 2, some 4}
  | 4 => {none, some 6}
  | 5 => {some 3, some 4}
  | 6 => {some 1, some 7, some 8}
  | 7 => {some 6, some 5, some 9}
  | 8 => {some 0, some 1, some 2, some 6}
  | _ => {some 3, some 4, some 5, some 7}

def view (x : Ten) : Gates := ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7]

def embed (x : Gates) : Ten :=
  ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,false,false]

def safe (x : Ten) : Prop :=
  (x 8 = true → x 1 = true) ∧ (x 9 = true → x 5 = true)

def extra (c : Fin 3) (x : Ten) : Ten :=
  if c = 0 then APFSib.EightMarks.step wider false x
  else if c = 1 then APFSib.EightMarks.step wider true x
  else fun i => if i = 3 then !(x 7) else if i = 7 then x 3 else x i

def trace (x : Ten) (u : List (Fin 3)) : Ten :=
  u.foldl (fun s c => extra c s) x

def lifted (c : Fin 4) : Ten := embed (Seeker.Wide184.held c)

end Seeker.Origin188
