/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_TheClockNumberForSignedCircuitRecords
title: Clock number in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ClockNumber140.lean and its original source and build records.
statement: Defines clock number data for signed circuit records, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_clock_wire_statements_for_signed_circuit_records

set_option autoImplicit false

namespace Seeker.ClockNumber140

open APFOriented APFPaper5.K2.Record145

open APFPaper5.K1.SideAndRing (held)

open Seeker.HeldClock140 Seeker.ClockWire140

open Seeker.Domain089 (context89)

open Seeker.Dispatch (Room)

def seen (r : Ring) : Drawing (Bool × Bool) := once (now r) + once (other r)

end Seeker.ClockNumber140
