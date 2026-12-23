/-
name: APFVoid_ANativeTestThatTwoBackContactsAreEqualAndItsComplement
title: A native test that two back contacts are equal, and its complement
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. eqContacts, ask, wire, test, after: the question, its wire, the word, and the room after it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSecondRingsDisplayAndTheTwoCrossingsOfIt
import Theorems.Thm_APFVoid_one_calibration_from_any_memory_shows_the_second_ring_and_two_crossings_put_the_signed_coefficient_on_the_lower_heading

set_option autoImplicit false

namespace Astra.SecondFilter093

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (twoModulators Wire runWire signZ)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Contact (Memory)

open Seeker.Relay196 (backSigns)

open PortGate093 (flag)

open InletControl093 (setting)

open KeptSign093 (controlRoom settingWord)

open SecondDisplay093 (crossed signed display)

def eqContacts := RelativeRead.eqE (.var 5) (.var 9)

def ask (active : Bool) : Expr := if active then eqContacts else .cross eqContacts

def wire (active : Bool) : Wire twoModulators.dims :=
  (fun _ => ask active,fun j => .var (2+j.val))

def test (active : Bool) : LocalWord :=
  .cons (.marks (0,0) (.wire twoModulators (wire active)))
    (.single (.marks (0,0) (.read twoModulators 0)))

def after (active : Bool) (s : Room) : Room := (s.1,runWire twoModulators.dims (wire active) s.2)

end Astra.SecondFilter093
