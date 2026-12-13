/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_TheTwoComplementaryNativeReadsOfTheOriginalFeedbackCell
title: Two complementary positive reads of the native feedback cell
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 1 Supplement v9.28, original four-lap control 134 and the native mark wire and read.
statement: Fixes the two existing-wire words, the named four-lap cuts and the original calibration reference.
-/
import Theorems.Thm_APFSeeker_the_original_knock_can_turn_the_incoming_field_before_the_same_four_lap_crossing

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Return (satisfies)
open Seeker.Match128 (finished word key)
open Seeker.NativeFlight134 (endRoom advance flight)
open APFMark.Inside LawsOfForm

namespace Seeker.MarkControl135

noncomputable section
def route (hit : Bool) := (word.append (Knock370.word (if hit then 1 else 0))).append flight
def cut (hit : Bool) : Room := endRoom ((act knock)^[if hit then 1 else 0] (finished false named83))
def reference := value ((finished false named83).2.2 0)

/-- A single fixed wire followed by the native positive own-cell read.
The complemented wire implements a positive test for the other Boolean value. -/
def wire (want : Bool) : Wire twoModulators.dims :=
  (fun _ => if want then .var 2 else .cross (.var 2),
   fun j => .var (twoModulators.dims.1 + 1 + j.val))

def probe (want : Bool) : Word Fr gTwo gTwo :=
  .cons (.marks (0,0) (.wire twoModulators (wire want))) (.single (.marks (0,0) (.read twoModulators 0)))

def finish (x : Room) (want : Bool) : Room := (x.1,runWire twoModulators.dims (wire want) x.2)

/-- Select one of the two fixed test words against the original reference.
The supplied guess names the desired history. -/
def wanted (guess : Bool) := if guess then !reference else reference


end
end Seeker.MarkControl135
