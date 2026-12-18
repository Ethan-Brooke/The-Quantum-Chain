/-
APF Foundation Ledger — private research, Seeker 259
name: APFSeeker_the_original_reset_loses_the_second_heading_before_the_writer_runs
title: At either timing the original executed reset leaves exactly the same room for every second heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256 and Gate258.
statement: At either timing the original executed reset leaves exactly the same room for every second heading. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FirstRecord259

set_option autoImplicit false

namespace Seeker.Write259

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
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Source241 (initial written)
open Seeker.Raw243 (reset resetRun)
open Seeker.Pair083 (named83)
open Seeker.Ancestry250 (gainFor)
open Seeker.Derivation (flatWrite)
open APFPaper6.TwoWays (Joint2)
open Seeker.RingTest (J)

theorem resetPoint (s : Room) :
    Executes step reset (endRow s) (s.1,named83) := by
  have eq : ((endRow s).1,named83) = (s.1,named83) :=
    congrArg (fun g => (g,named83)) (Contact249.path s).2.2
  exact eq ▸ (resetRun (endRow s)).1

theorem capturedAt (m : Memory) (i : Bool) :
    arrive m i = captured (atTime i (src m)) := by
  cases i
  · exact interchange (src m)
  · rfl

theorem resetReached (m : Memory) (i : Bool) :
    Executes step (toReset m i) (src m) (cleared m i) := by
  have first := (Gate258.leadRun m i).1
  rw [capturedAt] at first
  rw [toReset,executes_append]
  refine ⟨endRow (atTime i (src m)),?_,resetPoint (atTime i (src m))⟩
  rw [splitAfter first]
  exact (restAt (atTime i (src m))).1

theorem throughFocus (m : Memory) (i : Bool) :
    Executes step focusWord (endRow (atTime i (src m))) (focused m i) := by
  rw [focusWord,executes_append]
  exact ⟨cleared m i,resetPoint (atTime i (src m)),FieldLap130.run false (cleared m i)⟩

theorem resetEquality (m n : Memory) (i : Bool) (e : (src m).1.2 = (src n).1.2) :
    cleared m i = cleared n i :=
  congrArg (fun g => (g,named83)) (Gate258.sameTime (src m) (src n) (Gate258.inputGrid m n e) i)

theorem lost (d e f : D) (i : Bool) :
    cleared (canonical97 d e) i = cleared (canonical97 d f) i :=
  resetEquality _ _ i (oneHeading d e f)

end Seeker.Write259
