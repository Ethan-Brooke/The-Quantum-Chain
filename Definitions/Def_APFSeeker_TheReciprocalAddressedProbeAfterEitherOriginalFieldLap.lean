/-
APF research tree candidate, 2026-12-11
name: APFSeeker_TheReciprocalAddressedProbeAfterEitherOriginalFieldLap
title: The reciprocal addressed side-making and read after a chosen field lap
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the original two native field laps and the original way-specific make and read fragments.
statement: At the same off-home physical position the receiver may try the positive first-way or second-way make and read that address. A history includes the full preparation and service before its chosen lap and test.
-/
import Definitions.Def_APFSeeker_TheTwoSeparateClockLapsOnTheOriginalJointField
import Definitions.Def_APFSeeker_TheSecondWayPrewriteReturnFromItsSeparatedPositiveSite

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open Seeker.Dispatch (Room)
namespace Seeker.Probe131

def corner : V3 := ⟨1,1,1⟩

def entry (way : Bool) : TiedGrid.Rc := TiedGrid.wayRec way (0,0) corner true

def key (way : Bool) : Rec gTwo := Sum.inl (entry way)

def test (way : Bool) : Word Fr gTwo gTwo :=
  .cons (.grid _ (.mk (0,0) way corner true)) (.single (.grid _ (.rd (0,0) way corner true)))

def result (way : Bool) (s : Room) : Room :=
  ((Function.update s.1.1 (entry way) true,TwoWaysGrid.madeF way corner true s.1.2),s.2)

noncomputable def after (b route : Bool) : Room := FieldLap130.afterLap route (Match128.finished b Pair083.named83)

def flightHistory (route : Bool) := Match128.word.append (FieldLap130.lap route)

def history (route probe : Bool) := (flightHistory route).append (test probe)

noncomputable def returned (b route choice : Bool) : Room := FieldLap130.afterLap choice (after b route)

def returnWord (route choice : Bool) : Word Fr gTwo gTwo :=
  (flightHistory route).append (FieldLap130.lap choice)

def homeTest (route choice : Bool) :=
  (returnWord route choice).append (TurnWriter.writeServe TicksBeforePair.site)

end Seeker.Probe131
