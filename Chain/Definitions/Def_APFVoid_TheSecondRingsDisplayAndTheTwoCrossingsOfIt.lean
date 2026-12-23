/-
name: APFVoid_TheSecondRingsDisplayAndTheTwoCrossingsOfIt
title: The second ring's display, and the two crossings of it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. display: the back display at each dial place. twoCross, crossed, signed: two crossings, and the coefficient read.
 2. quadrature: the imaginary part at the two off places.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheInletsLaneRecordsNoneOneOrTwoWithTheNativeOffersKeptSet
import Theorems.Thm_APFVoid_with_the_mounted_inlet_the_native_record_of_the_sign_costs_five_six_or_seven_addresses_by_how_many_lane_records_are_kept

set_option autoImplicit false

namespace Astra.SecondDisplay093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Relay196 (present bank backSigns)

open Seeker.Frame194 (vector paired)

open Seeker.Return (settled order)

open PortDelivery093 (start)

open PortSettings093 (tune tuned)

open PortGate093 (prepare ready preparedAt displayed)

open InletControl093 (stage panel command setting)

open KeptSign093 (controlRoom settingWord)

open InletRelay093 (amplitude)

def display (k : Fin 4) := APFSib.Undoing.splitB (vector (k+1,k))

def twoCross : Word MarkWorld.Fr 0 2 := .cons (.cross 0) (.single (.cross 1))

def crossed (v : Num4) := MarkWorld.relay (MarkWorld.relay v)

def signed (v : Num4) := -(crossed v).y

def quadrature (k : Fin 4) : ℤ := if k=1 then -4 else if k=3 then 4 else 0

end Astra.SecondDisplay093
