/-
name: APFVoid_TheOfferForOnePairAndTheFlightOfAListOfPairs
title: The offer for one pair and the flight of a list of pairs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: pick, Slot, contact, code, laps, leg, route. Six laps for yes, two for no, four for an empty place.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoMembersBroughtUpFromRestAndOneContactBetweenThem
import Theorems.Thm_APFVoid_On_096_two_members_brought_up_by_their_own_knocks_meet_at_one_contact_whose_yes_or_no_is_the_same_for_a_turn_of_either_and_turns_over_when_both_are_turned

set_option autoImplicit false

noncomputable section

namespace Astra.JointFlight096

open APFPaper1.Continuation APFOne APFPaper6 LawsOfForm

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open EmissionMultiplicity (W kept state source)

open TwoInputs096 (Pair lamp meet joined)

open TwoRouteCounts096 (advance)

open FamilyFlight096 (Plan Row delay)

open LocalFlights096 (duration)

open RailReference096 (ending reference signal)

open RailPulse096 (ask)

open APFMark.Inside (twoModulators)

/-- The question sees just the one stored output, cell 13. -/
def pick (p : Pair) (x : Bool) :=
  ((meet p).append (ask 1 false x)).append HeldRoute096.clean

abbrev Slot := Option Pair

def contact : Slot → W
  | none => .nil _
  | some p => pick p (lamp p)

def code : Slot → Row
  | none => (1,1)
  | some p => (if lamp p then 2 else 0,1)

def laps : Slot → ℕ
  | none => 4
  | some p => if lamp p then 6 else 2

def leg (s : Slot) := ((contact s).append (EmissionMultiplicity.run (laps s))).append (UnitTests096.trip 4)

def route : List Slot → W
  | [] => RailReference096.withReference []
  | s::ss => (route ss).append (leg s)

end Astra.JointFlight096
