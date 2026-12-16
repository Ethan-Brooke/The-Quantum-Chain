/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_the_short_pulse_detects_which_sign_has_an_immediate_return
title: A short input pulse determines the response to turning the signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Comparison of two one-sign readings in the mirrored ordinary candidates.
statement: A single high input followed by two low updates tests the direct return from mark seven to mark zero. The turned pair followed by three low updates gives the opposite first sign.
-/
import Definitions.Def_APFSeeker_TheOrdinaryTransitionsAndAnInputOnlyTestOfTheDisturbedSign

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


theorem pulse (a b d : Row) (ha : a ∈ possible 0) (hb : b ∈ possible 1)
    (hd : d ∈ possible 6) :
    let w := drawing a b d
    (predict w [1,0,0] 3 = true ↔ some 7 ∈ w 0) ∧
    (predict w [1,0,0] 3 = true ↔ some 6 ∈ w 4) ∧
    predict w [2,0,0,0] 3 = !(predict w [1,0,0] 3) ∧
    (some 7 ∈ w 0 → predict w [2,0] = run (eight 0) [2,0] ∧
      predict w [2,0,0] = run (eight 0) [2,0,0] ∧
      predict w [2,0,0,0] = fun _ => false) ∧
    APFSib.EightMarks.step w false (fun _ => false) = (fun _ => true) ∧
    APFSib.EightMarks.step w false (fun _ => true) = (fun _ => false) := by
  simp [possible] at ha hb hd
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> decide +kernel

end Seeker.Source190
