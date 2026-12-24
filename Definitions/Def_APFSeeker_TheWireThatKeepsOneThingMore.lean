/-
name: APFSeeker_TheWireThatKeepsOneThingMore
title: The wire that keeps one thing more
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: conjunction, extra, bit, wire, delivered. Whether both first marks came on one member.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_ThePlacesOfTwoMembersInTheOriginalRoomHowTheyAreLoadedAndTheWireThatCountsThem
import Theorems.Thm_APFSeeker_One_fixed_wire_of_the_original_room_takes_the_marks_of_two_members_that_are_loaded_there_to_one_at_least_and_both_at_each_place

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

open Seeker.Raw376

open PortGate093 (flag)

def conjunction (a b : Expr) := Expr.cross (.beside (.cross a) (.cross b))

def extra : Expr :=
  .beside (conjunction (tap false (0,false)) (tap false (0,true)))
    (conjunction (tap true (0,false)) (tap true (0,true)))

def bit (p : Data) :=
  (p.1 (0,false) && p.1 (0,true)) || (p.2 (0,false) && p.2 (0,true))

/-- Two fixed wires. False is the bare combiner. True remembers one
    extra exchange-invariant predicate of the incoming contact pairing. -/
def wire (d : Bool) : Lead :=
  (combine.1, fun j => if d && decide (j.val = 17) then extra else combine.2 j)

def delivered (d : Bool) (p : Data) := acted (wire d) (placed p)

end Seeker.Delivery376
