/-
name: APFSeeker_TheWireThatChangesTwoMembersOverAtOnePlaceAndTheTwoRunsFromOneRoom
title: The wire that changes two members over at one place and the two runs from one room
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: route, changeOne, rerun. Only one is run on a given history.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheTwoPairsOfMembersOfTheExample
import Theorems.Thm_APFSeeker_Two_pairs_of_members_with_one_mark_changed_over_have_the_same_total_and_the_one_wire_tells_them_apart_while_the_other_does_not

set_option autoImplicit false

noncomputable section

namespace Seeker.Delivery376

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open Astra

open EmissionMultiplicity (W source kept)

open Seeker.Dispatch (Room keys)

open APFMark.Inside (Wire twoModulators)

open HeldPortGate (applyWire acted resetWire initial)

open LawsOfForm

open Seeker.Trial150 (Complete)

open Seeker.Raw376

open PortGate093 (literal)

open APFMark.Inside (drawCell)

def route (i : port) : Lead :=
  board fun b j => tap (if j = i then !b else b) j

def changeOne (i : port) (p : Data) := (inbound p).append (applyWire (route i))

def rerun (i : port) (d : Bool) (p : Data) :=
  (changeOne i p).append (applyWire (wire d))

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

end Seeker.Delivery376
