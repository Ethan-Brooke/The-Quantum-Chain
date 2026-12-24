/-
name: APFVoid_SettingsToldApartByPaidWords
title: Settings told apart by paid words
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: same, distinguishes, direct. And the quickest choice of the two checks.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoChecksForEachBankWithTwoWaitsInCommon
import Definitions.Def_APFVoid_TheSignedTotalOfAListAndItsReversal
import Definitions.Def_APFVoid_WhenThePortOpensAndARivalOrderOfDelays
import Theorems.Thm_APFVoid_With_two_gate_checks_for_each_bank_and_one_common_choice_of_two_waits_just_one_branch_of_each_check_runs_and_a_row_is_a_wait_fixed_by_its_settings
import Theorems.Thm_APFVoid_If_the_delay_of_an_empty_seat_is_midway_between_those_of_the_two_signs_lists_of_one_width_and_one_total_have_the_same_paid_futures_and_reversal_keeps_this_only_then
import Theorems.Thm_APFVoid_The_port_opens_again_after_two_laps_and_no_sooner_none_and_two_and_four_are_the_quickest_delays_in_order_and_another_order_can_tell_an_opposite_pair_from_two_empty_seats

set_option autoImplicit false

noncomputable section

namespace Astra.RailLaw096

open APFPaper1.Continuation APFOne

open FamilyFlight096 (Clock Row Plan elapsed agrees)

open FamilyRule096 (total balanced)

open RailPulse096 (Drive clock run transfer)

open UnitSeats096 (Seat)

open LocalFlights096 (duration)

open EmissionMultiplicity (source)

open FamilyPort096 (serves byLap)

def same (C : NNReal) (d : Drive) (l r : Plan) : Prop :=
  ∀ {g : Ctx} (w : Word Fr gTwo g),
    InClass C gTwo source ⟨g,(run d l).append w⟩ ↔
    InClass C gTwo source ⟨g,(run d r).append w⟩

/-- One occupied position, each of the three settings tested against the other two. -/
def distinguishes (C : NNReal) (d : Drive) : Prop :=
  ∀ a b : Seat, same C d [(a,1)] [(b,1)] → a=b

/-- The first positive return of the fixed port is the pulse. One contact
    suppresses a pulse on a mark, the other releases a pulse on a mark. -/
def direct : Drive := ⟨fun on => if on then 2 else 0,fun j x => if j then x else !x⟩

end Astra.RailLaw096
