/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 153
name: APFSeeker_TheRouteForMatchedFlightsAndRemoteReception
title: Route in the matched flights and remote reception
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 153, Route153.lean and its original source and build records.
statement: Both arms have four three-tick laps. Only the first two lap settings differ.
-/
import Theorems.Thm_APFSeeker_the_far_signal_statements_for_source_and_receiving_circuit

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFOne APFOne.OccupiedFlight APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.FieldLap130 (lap afterLap)

open Seeker.TwoHomes145 (remote)

open Seeker.Pair083 (named83)

namespace Seeker.Route153

/-- Both arms have four three-tick laps. Only the first two lap settings differ. -/
def flight (knocked : Bool) : LocalWord :=
  (((lap (!knocked)).append (lap (!knocked))).append (lap false)).append (lap false)

def arrival (knocked : Bool) (s : Room) : Room :=
  afterLap false (afterLap false (afterLap (!knocked) (afterLap (!knocked) s)))

def emptyField (s : Room) : Room := ((s.1.1,fun _ _ => TwoWaysGrid.zeroJ),s.2)

end Seeker.Route153
