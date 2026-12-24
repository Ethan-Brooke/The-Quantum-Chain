/-
name: APFSEO_TheExchangeOfTheEightGatesAsAList
title: The exchange of the eight gates as a list
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: perm. It is the symmetry of the ring.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ASecondCrossingAfterSomeChangesAndTheRunsThatCanFollowIt
import Theorems.Thm_APFSEO_Crossed_back_after_one_or_two_changes_or_after_three_from_two_of_the_four_starts_a_ring_can_end_in_either_of_two_settled_states_by_the_order_in_which_its_gates_go

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

def perm : Fin 8 → Fin 8 := ![4,5,3,2,0,1,7,6]

end CausalOrder
