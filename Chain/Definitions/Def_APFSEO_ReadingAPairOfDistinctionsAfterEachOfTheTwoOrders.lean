/-
name: APFSEO_ReadingAPairOfDistinctionsAfterEachOfTheTwoOrders
title: Reading a pair of distinctions after each of the two orders
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: carries. A count of steps and a reading for each order.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ACrossingThatWakesAnInputGateAndPassesTheTwoOrders
import Definitions.Def_APFSEO_TwoOppositeStartsThatNoTwoRunsBringTogether
import Theorems.Thm_APFSEO_If_a_crossing_is_allowed_only_when_it_wakes_a_gate_at_the_input_and_passes_the_two_orders_every_history_left_alone_settles_to_its_count_of_knocks
import Theorems.Thm_APFSEO_The_two_orders_pass_exactly_when_some_one_reading_of_the_gates_tells_two_opposite_starts_apart_at_every_later_cut_in_every_order

set_option autoImplicit false

namespace PhaseRetention

open CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

open APFSib.Basement (HeldOnD ReEnters)

/-- The two orders must be valid continuations of the same distinguished
    pair. The decoder can depend on the chosen schedule. Each schedule has
    one common step count and one current-state decoder for the pair. -/
def carries (y : St) (f g : ℕ → Bool) :=
  ∀ b, ∃ (n : ℕ) (read : St → Bool),
    read (applyList (probe b) y) = f (n+1) ∧
    read (applyList (probe b) (twin y)) = g (n+1)

end PhaseRetention
