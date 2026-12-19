/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_the_original_word_pays_for_each_choice_and_the_common_flight
title: The original word pays for each choice and the common flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: The original word pays for each choice and the common flight. Original B06 trial and full union. No autonomous selection is presumed.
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

theorem movePaid (h : served C hr b w s a) (m : ℕ) (k : Bool) :
    served C hr b (move m w k) (arrive m s k) (turn a k) := by
  cases k
  · exact Way278.flyPaid (secondPaid h) m
  · exact Way278.flyPaid (firstPaid h) m

theorem moveGrid (s : Room) (m : ℕ) (k : Bool) :
    (arrive m s k).1 = (room101 m s).1 :=
  Way278.flightEq _ _ rfl m

theorem twicePaid (h : served C hr b w s a) (k : Bool) :
    served C hr b (twiceWord w k) (twiceRoom s k) (afterTwo a k) := by
  cases k
  · exact secondPaid (secondPaid h)
  · exact firstPaid (firstPaid h)

end Seeker.Track294
