/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_TheTwoSignsAsTheOnlyContactsOfTheServedRing
title: The two signs as the only contacts on the served ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The held first ring, ordinary single update, two named signs and the oriented quarter turn.
statement: Commands request a low or high update, or turn the ordered output pair. The final question reads just the first sign.
-/
import Theorems.Thm_APFSeeker_the_continuous_original_word_identifies_E4_and_returns_to_the_next_class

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



abbrev Gates := Fin 8 → Bool

def op (c : Fin 3) (x : Gates) : Gates :=
  if c = 0 then eightStep false x else if c = 1 then eightStep true x else
    fun i => if i = 3 then !(x 7) else if i = 7 then x 3 else x i

def run (x : Gates) (u : List (Fin 3)) : Gates :=
  u.foldl (fun s c => op c s) x

def answer (u v : List (Fin 3)) : Bool :=
  run (run (Seeker.Interface149.eight 0) u) v 3

end Seeker.Origin188
