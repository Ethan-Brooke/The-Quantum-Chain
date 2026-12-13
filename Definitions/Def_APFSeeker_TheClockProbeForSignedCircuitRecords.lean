/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_TheClockProbeForSignedCircuitRecords
title: Clock probe in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ClockProbe140.lean and its original source and build records.
statement: A concrete off-list index for the first or second bit of either fixed reading.
-/
import Theorems.Thm_APFSeeker_the_clock_wire_statements_for_signed_circuit_records

set_option autoImplicit false

namespace Seeker.ClockProbe140

open APFPaper1.Continuation APFOne LawsOfForm APFMark.Inside

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.ClockWire140 Seeker.HeldClock140

open Seeker.Domain089 (context89)

open Seeker.Return (satisfies)

/-- A concrete off-list index for the first or second bit of either fixed reading. -/
def port (k : Fin 2) (past imaginary : Bool) : Fin 18 :=
  if k = 0 then
    if past then (if imaginary then 7 else 3) else (if imaginary then 8 else 4)
  else if past then (if imaginary then 16 else 12) else (if imaginary then 17 else 13)

def readEnd (j : Fin 18) (s : Room) : Room := (s.1,fun _ => s.2.2 j,s.2.2)

end Seeker.ClockProbe140
