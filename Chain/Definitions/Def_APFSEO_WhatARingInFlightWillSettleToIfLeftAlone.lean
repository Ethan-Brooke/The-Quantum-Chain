/-
name: APFSEO_WhatARingInFlightWillSettleToIfLeftAlone
title: What a ring in flight will settle to if left alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: extra, Follow. And whether a gate has changed since the last crossing.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheNineStatesByTheirPlaceInTheChainAndThePendingChange
import Theorems.Thm_APFSEO_After_the_one_safe_early_crossing_one_pending_change_and_a_chain_of_four_can_go_in_any_order_but_that_the_last_of_the_chain_waits_for_the_pending_one

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

def extra (i : Fin 9) := i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 7

/-- p remembers whether a gate has changed since the most recent crossing.
    z is the predicted settled state if no further input changes occur. -/
inductive Follow : Bool → St → St → Prop where
  | rest {p : Bool} {z : St} : held z → Follow p z z
  | normal {p : Bool} {z : St} {k : ℕ} : held z → k < 4 →
      Follow p (pulse k z) (knock z)
  | pendingStep {p : Bool} (b : Bool) (i : Fin 9) : extra i → (p = true → i ≠ 0) →
      Follow p (true,node b i) (knock (knock (base b)))

end CausalOrder
