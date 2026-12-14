/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_ThePosFlagForSignedCircuitRecords
title: Pos flag in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, PosFlag140.lean and its original source and build records.
statement: Both blank or both marked, drawn with the native crossing and juxtaposition.
-/
import Theorems.Thm_APFSeeker_the_clock_wire_statements_for_signed_circuit_records
import Theorems.Thm_APFSeeker_the_guard_statements_for_held_ring_and_original_service

set_option autoImplicit false

namespace Seeker.PosFlag140

open APFPaper1.Continuation APFOne APFOne.TurnWriter APFMark.Inside LawsOfForm

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (context89 serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open Seeker.Return (satisfies)

open Seeker.Price086 (bill86)

open Seeker.HeldClock140

open APFPaper5.K1.SideAndRing (held)

open Seeker.Families090 (cellTest90 cellTestRuns90)

def destination (k : Fin 2) : Fin 18 := if k = 0 then 5 else 14

def firstNow (k : Fin 2) : Fin 18 := if k = 0 then 4 else 13

def firstOther (k : Fin 2) : Fin 18 := if k = 0 then 3 else 12

def off (j : Fin 18) : Expr := .var (twoModulators.dims.1 + 1 + j.val)

/-- Both blank or both marked, drawn with the native crossing and juxtaposition. -/
def compareExpr (a b : Expr) : Expr :=
  .beside (.cross (.beside a b)) (.cross (.beside (.cross a) (.cross b)))

def wire (k : Fin 2) : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j => if j.val = (destination k).val
      then compareExpr (off (firstNow k)) (off (firstOther k)) else off j)

def write (k : Fin 2) : Word Fr gTwo gTwo := .single (.marks (0,0) (.wire twoModulators (wire k)))

def out (k : Fin 2) (s : Room) : Room :=
  (s.1,s.2.1,fun j => if j.val = (destination k).val then
    drawCell _ s.2 (compareExpr (off (firstNow k)) (off (firstOther k))) else s.2.2 j)

def before (crossed : Bool) (k : Fin 2) (s : Room) : Room :=
  if crossed then ClockWire140.finish k s else s

def branch (crossed : Bool) (k : Fin 2) : Word Fr gTwo gTwo :=
  if crossed then (ClockWire140.move k).append (write k) else write k

end Seeker.PosFlag140
