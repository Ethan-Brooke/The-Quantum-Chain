/-
APF research tree candidate, 2026-12-11
name: APFSeeker_TheTwoSeparateClockLapsOnTheOriginalJointField
title: A full clock lap in either coordinate of the original joint field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 6 grid rule, original B06 native ticks and the two flights before the original writer.
statement: The operations use three native grid ticks and return to the original context. The determinant reading tests for a single pair on a reached field.
-/
import Definitions.Def_APFSeeker_TheOriginalPrewriteWordAtThePositiveFirstWaySite
import Definitions.Def_APFSeeker_TheClockCutsAndExtremeSupportOfTheOriginalFlight

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open Seeker.Dispatch (Room)
namespace Seeker.FieldLap130

def lap : Bool → Word Fr gTwo gTwo
  | true => .cons Pre128.t0 (.cons Pre128.t1 (.single Pre128.t2))
  | false => .cons (TickOrbit101.tick .first) (.cons (TickOrbit101.tick .second) (.single (TickOrbit101.tick .third)))

def afterLap : Bool → Room → Room
  | true, x => act Pre128.t2 (act Pre128.t1 (act Pre128.t0 x))
  | false, x => act (TickOrbit101.tick .third) (act (TickOrbit101.tick .second) (act (TickOrbit101.tick .first) x))

def singleLap (u : V3 → Num4) : V3 → Num4 := MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1 u))

def realDet (J : TwoWays.Joint2) : ℤ :=
  (J.1.r * J.2.y - J.1.x * J.2.z) - (J.1.y * J.2.r - J.1.z * J.2.x)

end Seeker.FieldLap130
