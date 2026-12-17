/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_TheTwoSidesOfOneTubeDetector
title: The two positive tests at one common place followed by two ticks to the original clock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: The two positive tests at one common place followed by two ticks to the original clock. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_OneTubeAndTwoReadingsOfTheFirstTick

set_option autoImplicit false

namespace Seeker.Tube226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)
open Seeker.Trial142 (clock tick)
open APFPaper6.TwoWays (Joint2 firstOpen gainFirst)
open Seeker.Native142 (slice)

def ask (d : Bool) : Word Fr gTwo gTwo :=
  ((flight 1).append (get pickup d)).append (fly 1 2)

def terminal (d : Bool) (x : StQ gTwo) : StQ gTwo :=
  out 1 (actQO (make pickup d) (reached 1 x)) 2

noncomputable def spent (a d : Bool) := insert (key pickup d) (four a)

end Seeker.Tube226
