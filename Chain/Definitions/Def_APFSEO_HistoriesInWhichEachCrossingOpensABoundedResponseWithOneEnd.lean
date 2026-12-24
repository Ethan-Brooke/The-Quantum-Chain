/-
name: APFSEO_HistoriesInWhichEachCrossingOpensABoundedResponseWithOneEnd
title: Histories in which each crossing opens a bounded response with one end
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: History. Any gates may go in any order.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhatARingInFlightWillSettleToIfLeftAlone
import Definitions.Def_APFSEO_TheListOfWiresUpToASecondCrossingAndWhatCanBeReachedAfterIt
import Theorems.Thm_APFSEO_A_third_crossing_after_a_move_with_the_first_change_still_pending_opens_a_fork_and_through_every_move_and_safe_crossing_the_settled_state_to_come_can_be_foretold
import Theorems.Thm_APFSEO_On_the_paid_service_every_run_that_can_follow_an_early_second_crossing_is_run_by_free_wires_so_where_the_ring_forks_both_ends_are_paid_ends_of_one_service

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

/-- All orders are permitted. The second and later crossings require at
    least one effective gate change since the last crossing. Each crossing
    must open a bounded, nonempty response with a common terminal state. -/
inductive History (u : St) : ℕ → Bool → St → Prop where
  | start : held u → History u 0 true u
  | gate {n : ℕ} {p : Bool} {x : St} {v : Gates} :
      History u n p x → TurnsSome x.1 x.2 v → History u n true (x.1,v)
  | cross {n : ℕ} {x : St} :
      History u n true x → Settles (CompletionStudy.flip x) →
      History u (n+1) false (CompletionStudy.flip x)

end CausalOrder
