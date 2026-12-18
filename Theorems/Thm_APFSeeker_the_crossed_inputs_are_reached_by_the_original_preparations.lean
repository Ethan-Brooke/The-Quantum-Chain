/-
APF Foundation Ledger — private research, Seeker 258
name: APFSeeker_the_crossed_inputs_are_reached_by_the_original_preparations
title: Both crossed combinations occur on the four original prepared histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 2 gauge supplement v2.14, APFOne, Arrival255, Start256, Frame257.
statement: Both crossed combinations occur on the four original prepared histories. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_native_word_running_twice_runs_also_on_both_crossed_rooms
import Theorems.Thm_APFSeeker_the_captured_cell_compares_the_incoming_sign_in_every_local_frame

set_option autoImplicit false

namespace Seeker.Gate258

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256

theorem pairRoom (x y z : Room) (a : x.1 = z.1) (b : y.2 = z.2) :
    mix (g := gTwo) x y = z := by
  change (x.1,y.2) = z
  rw [a,b]

theorem sameTime (x y : Room) (a : x.1 = y.1) (i : Bool) :
    (atTime i x).1 = (atTime i y).1 := by
  cases i
  · exact gridOnly a
  · exact a

theorem emptyBook (m : Memory) : (src m).1.1 = (fun _ => false) := rfl

theorem inputGrid (m n : Memory) (h : (src m).1.2 = (src n).1.2) :
    (src m).1 = (src n).1 := by
  apply Prod.ext
  · exact (emptyBook m).trans (emptyBook n).symm
  · exact h

theorem mixArrival (m n : Memory) (i j : Bool) (h : (src m).1.2 = (src n).1.2) :
    mix (g := gTwo) (arrive m i) (arrive n j) = arrive n i :=
  pairRoom (arrive m i) (arrive n j) (arrive n i)
    ((grid m i).trans ((sameTime (src m) (src n) (inputGrid m n h) i).trans (grid n i).symm))
    ((marks n j).trans (marks n i).symm)

theorem crossed (d e f : D) (i j : Bool) :
    mix (g := gTwo) (arrive (canonical97 d e) i) (arrive (canonical97 d f) j) =
      arrive (canonical97 d f) i :=
  mixArrival (canonical97 d e) (canonical97 d f) i j (oneHeading d e f)

end Seeker.Gate258
