/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_TheWordForSignedReceiverTests
title: Word in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Word161.lean and its original source and build records.
statement: After a positive make and reread, complete the current axis cycle.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_serial_rectangle_readings

set_option autoImplicit false

namespace Seeker.Word161

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open Trial142 (clock context flight reached)

abbrev phase (i : Fin 3) : Ctx := ((i,0),gTwo.2)

def next (i : Fin 3) : Fr (phase i) (phase (i+1)) := .grid _ (.tick1 _)

/-- After a positive make and reread, complete the current axis cycle. -/
def align : (i : Fin 3) → Word Fr (phase i) gTwo
  | 0 => .nil _
  | 1 => .cons (next 1) (.single (next 2))
  | 2 => .single (next 2)

def aligned : (i : Fin 3) → StQ (phase i) → StQ gTwo
  | 0,s => s
  | 1,s => actQO (next 2) (actQO (next 1) s)
  | 2,s => actQO (next 2) s

def key (n : Nat) (p : V3) (side : Bool) := TiedGrid.wayRec true (context n).1 p side

def addr (n : Nat) (p : V3) (side : Bool) : Rec gTwo := Sum.inl (key n p side)

def make (n : Nat) (p : V3) (side : Bool) : Fr (context n) (context n) :=
  .grid _ (.mk _ true p side)

def read (n : Nat) (p : V3) (side : Bool) : Fr (context n) (context n) :=
  .grid _ (.rd _ true p side)

def close (n : Nat) (p : V3) (side : Bool) : Word Fr (context n) gTwo :=
  .cons (make n p side) (.cons (read n p side) (align (clock n)))

def response (n : Nat) (p : V3) (side : Bool) := (flight n).append (close n p side)

def terminal (n : Nat) (p : V3) (side : Bool) (x : StQ gTwo) :=
  aligned (clock n) (actQO (make n p side) (reached n x))

def active (n : Nat) (p : V3) (side : Bool) (x : StQ gTwo) :=
  TwoWaysGrid.openFirstAt p side (reached n x).1.1.2

end Seeker.Word161
