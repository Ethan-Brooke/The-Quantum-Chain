/-
name: APFSEO_OneHoldThatGivesTheResultOnAStartAndOnItsOpposite
title: One hold that gives the result on a start and on its opposite
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When do two update orders count as the same turn?" (Closet apf-seo/time-one-step-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: realizes. Compared with the ring as it settles just before the crossing.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhatARingComesToByOneOfTwoMirrorOrdersAfterACrossing
import Theorems.Thm_APFSEO_When_two_mirror_orders_settle_a_ring_one_of_them_keeps_two_opposite_starts_apart_exactly_when_the_two_orders_agree_on_one_start

set_option autoImplicit false

namespace OneStep

open PhaseRetention

open Blank362 (checkEnd schedule Selection read3)

open CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

open APFSib.HeldRingWorld (Hold)

open APFSib.MobiusOccupant.ContextHoldReach (Outs mono)

/-- Compare the return to the settled phase obtained by stopping just before
    the proposed crossing. There is one action for the pair of preparations.
    No action on an unsettled input is posited. -/
def realizes (r q x : St) (b : Bool) (f : Hold 2) :=
  f.act (pair r q) = pair r (returnedBy b x) ∧
  f.act (pair r (twin q)) = pair r (returnedBy b (twin x))

end OneStep
