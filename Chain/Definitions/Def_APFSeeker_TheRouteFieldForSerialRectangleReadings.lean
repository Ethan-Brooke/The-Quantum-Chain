/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_TheRouteFieldForSerialRectangleReadings
title: Route field in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, RouteField160.lean and its original source and build records.
statement: Defines route field data for serial rectangle readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_word_statements_for_serial_rectangle_readings
import Theorems.Thm_APFSeeker_the_pickup_statements_for_serial_rectangle_readings
import Theorems.Thm_APFSeeker_the_band_pickup_statements_for_serial_rectangle_readings
import Theorems.Thm_APFSeeker_the_translate_statements_for_serial_rectangle_readings
import Theorems.Thm_APFSeeker_the_adjacent_statements_for_serial_rectangle_readings

set_option autoImplicit false

namespace Seeker.RouteField160

open APFPaper1.Continuation APFPaper6 APFOne APFOne.Quarter

open Seeker.Word160

open Seeker.Trial142 (context tick reached)

def reading (r : Route) (L : LinksQ) : ZMod 4 :=
  match r with
  | .near => Rect616.vertical L 2 (-2) 0
  | .across => Rect616.vertical L 4 (-4) 0

end Seeker.RouteField160
