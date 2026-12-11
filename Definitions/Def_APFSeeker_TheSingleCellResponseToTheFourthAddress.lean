/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheSingleCellResponseToTheFourthAddress
title: A receiver word crosses interior cell two after a fourth-address read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, native OneWorld wires, the landed fourth-address trial.
status: Both original preparations and prescribed onward depths in the supplied original world.
statement: The word and receiver update describe an original native wire crossing only interior cell two, offered after the original book read.
note: The chosen word uses the existing receiver syntax. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_named_fourth_address_write_and_read_keep_the_whole_original_task

set_option autoImplicit false
open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFMark.Inside (Wire twoModulators runWire drawCell)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (flatFinish sameWord)
open Seeker.Price086 (bill86)
open Seeker.Record119 (bit read)
open Seeker.Radius102 (test probeKey)
open Seeker.Reuse116 (prefixWord finish)
open Seeker.Return (satisfies)

namespace Seeker.Action123

/-- A fixed wiring diagram: preserve the two listed places; cross interior two once. -/
def crossWire : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    let v := Expr.var (twoModulators.dims.1 + 1 + j.val)
    if j = 2 then Expr.cross v else v)

def move : Word Fr gTwo gTwo := .single (.marks (0,0) (.wire twoModulators crossWire))

def next (s : Room) : Room :=
  (s.1,s.2.1,fun j => if j = 2 then Form.cross (s.2.2 j) else s.2.2 j)

def guarded (q : V3) : Word Fr gTwo gTwo := (read q).append move

end Seeker.Action123
