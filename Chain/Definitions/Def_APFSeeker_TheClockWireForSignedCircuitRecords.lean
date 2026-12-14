/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_TheClockWireForSignedCircuitRecords
title: Clock wire in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ClockWire140.lean and its original source and build records.
statement: Defines clock wire data for signed circuit records, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_held_clock_statements_for_signed_circuit_records
import Theorems.Thm_APFSeeker_the_original_settled_service_realizes_the_counted_quarter_turn_for_three_addresses

set_option autoImplicit false

namespace Seeker.ClockWire140

open APFPaper1.Continuation APFOne LawsOfForm APFMark.Inside

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Domain089 (context89)

open Seeker.Return (satisfies)

open Seeker.HeldClock140

open APFPaper5.K1.SideAndRing (held)

def select (k : Fin 2) (j : Fin 18) : Bool :=
  if k = 0 then j == 3 || j == 7 else j == 12 || j == 16

def wire (k : Fin 2) : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    let v := Expr.var (twoModulators.dims.1 + 1 + j.val)
    if select k j then Expr.cross v else v)

def move (k : Fin 2) : Word Fr gTwo gTwo := .single (.marks (0,0) (.wire twoModulators (wire k)))

def finish (k : Fin 2) (s : Room) : Room :=
  (s.1,s.2.1,fun j => if select k j then Form.cross (s.2.2 j) else s.2.2 j)

end Seeker.ClockWire140
