/-
name: APFVoid_TheTwelveTickFlightOfTheOnePacketStartAndTheTwoSelectedColumns
title: The twelve-tick flight of the one-packet start, and the two selected columns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. R, P, L, Q: the reference and the places. cut, tagged, times, axes: the flown room, the two columns, a multiple, the clock.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_the_signed_fields_are_the_start_with_the_two_executed_end_fields_added_or_taken_away

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.RecombinedFlight093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open TwoWaysGrid (JField zeroJ onlyAtJ)

open TwoWays (Joint2)

open Seeker.Ports093 (port93)

open Seeker.Contact (Memory)

open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open PortFlight093 (flight rightAt seed signal)

open PortDelivery093 (start)

open WordBranches093 (selected steps)

open TiedHops APFSib.MobiusOccupant.JointRuns

abbrev R := Seeker.Coupling.source false

abbrev P := site

abbrev L := port93 false

abbrev Q := port93 true

def cut (m : Memory) := room101 4 (start m)

def tagged : Joint2 := TwoWays.jadd (selected true) (selected false)

def times (c : ℤ) (j : Joint2) := (nscale c j.1,nscale c j.2)

def axes := jointAxesFrom gTwo.1 (List.replicate 12 false)

end Astra.RecombinedFlight093
