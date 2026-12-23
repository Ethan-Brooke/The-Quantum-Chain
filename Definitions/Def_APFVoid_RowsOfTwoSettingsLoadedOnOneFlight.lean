/-
name: APFVoid_RowsOfTwoSettingsLoadedOnOneFlight
title: Rows of two settings loaded on one flight
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Row, Plan, Clock, loadRow, arm, offer, word, delay, elapsed, agrees, route. A delay for each setting, and the laps of a list.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AMakingAtThePortAndTheMergeAfterIt
import Definitions.Def_APFVoid_TheEdgeOfTheFlightAfterSomeLaps
import Theorems.Thm_APFVoid_One_fixed_word_makes_the_reading_at_that_port_and_brings_it_home_through_the_original_merge_at_five_units_in_all_with_the_same_records_for_all_nine_settings
import Theorems.Thm_APFVoid_The_edge_of_the_flight_gives_the_sum_against_a_fixed_four_the_preparation_costs_three_units_and_with_no_wait_for_empty_seats_opposite_pairs_match_them_only_if_none_waits

set_option autoImplicit false

noncomputable section

namespace Astra.FamilyFlight096

open APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open OccupiedFlight (charge charge_append)

open EmissionMultiplicity (W source state kept)

open HeldPortGate (applyWire resetWire)

open LocalFlights096 (waiting guarded)

open UnitSeats096 (Seat setting)

abbrev Row := Seat × Seat

abbrev Plan := List Row

abbrev Clock := Seat → ℕ

/-- One flight stays live. The offered checks and waits are local to each bank. -/
def loadRow (p : Row) := (applyWire resetWire).append (setting p.1 p.2)

def arm (f : Clock) (i : Fin 2) (s : Seat) :=
  (guarded i s).append (EmissionMultiplicity.run (f s))

def offer (f : Clock) (p q : Row) :=
  (((loadRow p).append (arm f 0 q.1)).append (arm f 1 q.2)).append HeldRoute096.clean

def word (f : Clock) : Plan → W
  | [] => EmissionMultiplicity.serviceRun 2
  | p::ps => (word f ps).append (offer f p p)

def delay (f : Clock) (p : Row) := f p.1 + f p.2

def elapsed (f : Clock) (ps : Plan) := (ps.map (delay f)).sum

def agrees (C : NNReal) (f : Clock) (l r : Plan) : Prop :=
  ∀ {g : Ctx} (w : Word Fr gTwo g),
  InClass C gTwo source ⟨g,(word f l).append w⟩ ↔ InClass C gTwo source ⟨g,(word f r).append w⟩

def route (f : Clock) (l : Plan) := List.replicate (2+elapsed f l) false

end Astra.FamilyFlight096
