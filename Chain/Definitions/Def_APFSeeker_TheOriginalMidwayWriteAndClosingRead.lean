/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheOriginalMidwayWriteAndClosingRead
title: The original second-way clock with a making at the midpoint and an aligned making and read at home
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, the tied-grid native second-way clock, the Paper 5 supplied two-place setting and the reached Seeker 124 packet.
status: Specific native original-world continuation.
statement: Six successive ticks carry the second clock. A positive making at the forward neighbor follows tick one. An aligned positive making and native book read close the sixth tick.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheOtherWaysClosingRead

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open Seeker.Dispatch (Room)
open Seeker.TickOrbit101 (clock tick)
open Seeker.Radius102 (test probeKey)

namespace Seeker.Mid125

def entry (q : V3) := TiedGrid.wayRec false (0,1) (MarkGrid.ahead 1 q) true

def key (q : V3) : Rec gTwo := .inl (entry q)

def midpoint (q : V3) : Fr (clock .second) (clock .second) :=
  .grid _ (.mk (0,1) false (MarkGrid.ahead 1 q) true)

def out (q : V3) : Word Fr gTwo (clock .second) :=
  .cons (tick .first) (.single (midpoint q))

def back : Word Fr (clock .second) gTwo :=
  .cons (tick .second) (.cons (tick .third) (.cons (tick .first)
    (.cons (tick .second) (.single (tick .third)))))

def finish (q : V3) : Word Fr gTwo gTwo := (test .first q).append (Record119.read q)

def word (q : V3) : Word Fr gTwo gTwo := (out q).append (back.append (finish q))

def atMid (q : V3) (v : Room) : St (clock .second) :=
  act (midpoint q) (act (tick .first) v)

def atHome (q : V3) (v : Room) : Room :=
  act (tick .third) (act (tick .second) (act (tick .first)
    (act (tick .third) (act (tick .second) (atMid q v)))))

def result (q : V3) (v : Room) : Room := Record119.written q (atHome q v)

end Seeker.Mid125
