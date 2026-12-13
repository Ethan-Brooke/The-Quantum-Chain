/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_TheClockTestForSignedCircuitRecords
title: Clock test in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ClockTest140.lean and its original source and build records.
statement: Compare the primary output (mark 3) of the live and remembered rings. The resulting form is put on both already-paid own cells.
-/
import Theorems.Thm_APFSeeker_the_retained_clock_statements_for_signed_circuit_records

set_option autoImplicit false

open APFPaper1.Continuation APFOne LawsOfForm

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open APFMark.Inside (twoModulators Wire runWire drawCell)

open APFPaper5.K1.SideAndRing (held)

open Seeker.Domain089 (context89 afterService89)

open Seeker.Dispatch (Room keys)

open Seeker.Pair083 (named83 reached83)

open Seeker.NativeClock140 (way cut physicalWay)

open Seeker.RetainedClock140 (room copy history)

namespace Seeker.ClockTest140

/-- Compare the primary output (mark 3) of the live and remembered rings.
The resulting form is put on both already-paid own cells. -/
def compareWire : Wire twoModulators.dims :=
  (fun _ => Return.eqWire (.var 6) (.var 15),fun j => .var (2+j.val))

def mark (s : Room) : Room := (s.1,runWire twoModulators.dims compareWire s.2)

def test : Word Fr gTwo gTwo :=
  .cons (.marks (0,0) (.wire twoModulators compareWire))
    (.single (.marks (0,0) (.read twoModulators 0)))

end Seeker.ClockTest140
