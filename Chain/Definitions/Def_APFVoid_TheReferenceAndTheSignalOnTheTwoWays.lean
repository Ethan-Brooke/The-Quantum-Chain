/-
name: APFVoid_TheReferenceAndTheSignalOnTheTwoWays
title: The reference and the signal on the two ways
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: slides, withReference, reference, signal, ending, route, same. Two laps first on each, and four for each row on the first.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_SettingsToldApartByPaidWords
import Theorems.Thm_APFVoid_If_the_three_settings_of_one_seat_can_be_told_apart_the_two_checks_have_opposite_senses_and_the_empty_wait_is_midway_so_equal_totals_at_one_width_have_all_futures_alike

set_option autoImplicit false

noncomputable section

namespace Astra.RailReference096

open APFPaper1.Continuation APFOne APFPaper6

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open Seeker.Lineage091 (move91)

open EmissionMultiplicity (source state W)

open TwoRouteCounts096 (trial room advance aCount bCount)

open FamilyFlight096 (Plan Row elapsed delay)

open RailPulse096 (row)

open RailLaw096 (direct)

open LocalFlights096 (duration)

open FamilyRule096 (total)

/-- The signal operation commutes with advancing the unused way by one lap. -/
def slides (w : W) := ∀ s t : Room, Executes step w s t →
    Executes step w (advance true s) (advance true t)

/-- The reference also starts with two laps. Each two-seat row contributes
    four reference laps unconditionally. The same spatial field carries both. -/
def withReference : Plan → W
  | [] => (EmissionMultiplicity.serviceRun 2).append (UnitTests096.trip 2)
  | p::ps => ((withReference ps).append (row direct p)).append (UnitTests096.trip 4)

def reference (ps : Plan) := 2+4*ps.length

def signal (ps : Plan) := 2+elapsed duration ps

def ending (ps : Plan) := (advance true)^[reference ps] (state (signal ps))

def route (l : Plan) := List.replicate (reference l) true ++ List.replicate (signal l) false

def same (C : NNReal) (l r : Plan) : Prop := ∀ {g : Ctx} (w : Word Fr gTwo g),
  InClass C gTwo source ⟨g,(withReference l).append w⟩ ↔ InClass C gTwo source ⟨g,(withReference r).append w⟩

end Astra.RailReference096
