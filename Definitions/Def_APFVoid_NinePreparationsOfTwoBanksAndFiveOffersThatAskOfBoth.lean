/-
name: APFVoid_NinePreparationsOfTwoBanksAndFiveOffersThatAskOfBoth
title: Nine preparations of two banks and five offers that ask of both
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 035, one ring calibrates the two-ring sum (Closet void/one-ring-unit-096), 23 December 2026, 13:17; research, carried under record 196. Definitions are placed apart from theorems, and raised limits are taken out. No statement
 is changed.
status: definitions only.
statement: in words.
 Defined here: Seat, val, index, gateNumber, bankBit, wire, held, setting, before, gate, both, anyGate, one, zero, question, checkWire, screen, entry. Absent, minus or plus.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheInletOf096ForEachPairOfHeldSigns
import Theorems.Thm_APFVoid_what_the_two_held_signs_bring_to_the_inlet_of_096_is_no_sum_of_a_part_for_each_and_no_one_word_can_carry_their_sum_from_these_cuts

set_option autoImplicit false

noncomputable section

namespace Astra.UnitSeats096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (twoModulators Wire runWire sideAt)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Interface149 (eight)

open EmissionMultiplicity (W kept source)

open HeldPortGate (initial base acted applyWire)

open PortGate093 (flag literal)

abbrev Seat := Fin 3

def val (s : Seat) : ℤ := (s.val:ℤ)-1

def index (a b : Seat) : Fin 5 := ⟨a.val+b.val,by omega⟩

def gateNumber (j : Fin 18) : Fin 8 := ⟨(j.val % 9)-1,by omega⟩

def bankBit (s : Seat) (j : Fin 8) := (s != 1) && eight (HeldRoute096.phase (s == 2)) j

def wire (a b : Seat) : Wire twoModulators.dims :=
  (fun i => .var i.val,fun j => if j.val=0 ∨ j.val=9 then .var (2+j.val)
    else literal (bankBit (if j.val<9 then a else b) (gateNumber j)))

def held (a b : Seat) := acted (wire a b) initial

def setting (a b : Seat) : W := if a=1 ∧ b=1 then .nil _ else applyWire (wire a b)

def before (a b : Seat) := base.append (setting a b)

def gate (k : Fin 2) (j : Fin 8) : Expr := .var (2+(Seeker.Timed150.j k j).val)

def both (j : Fin 8) := RelativeRead.conjE (gate 0 j) (gate 1 j)

def anyGate (j : Fin 8) := Expr.beside (gate 0 j) (gate 1 j)

def one (j other : Fin 8) := RelativeRead.conjE (anyGate j) (.cross (.beside (both j) (anyGate other)))

def zero : Expr := .beside (RelativeRead.conjE (anyGate 3) (anyGate 7))
    (.cross (.beside (anyGate 3) (anyGate 7)))

def question (k : Fin 5) : Expr := ![both 3,one 3 7,zero,one 7 3,both 7] k

def checkWire (k : Fin 5) : Wire twoModulators.dims := (fun _ => question k,fun _ => .blank)

def screen (k : Fin 5) : W := .cons (.marks (0,0) (.wire twoModulators (checkWire k)))
    (.single (.marks (0,0) (.read twoModulators 0)))

def entry (a b : Seat) (k : Fin 5) := ((before a b).append (screen k)).append HeldRoute096.clean

end Astra.UnitSeats096
