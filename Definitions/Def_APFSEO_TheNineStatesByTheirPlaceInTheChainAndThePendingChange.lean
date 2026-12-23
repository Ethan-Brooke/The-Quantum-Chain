/-
name: APFSEO_TheNineStatesByTheirPlaceInTheChainAndThePendingChange
title: The nine states by their place in the chain and the pending change
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: stage, cleared, edge, base, node, pending, chain. For the two starts where it is safe.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheExchangeOfTheEightGatesAsAList
import Theorems.Thm_APFSEO_A_second_crossing_leads_to_one_end_exactly_after_all_four_changes_or_after_three_from_two_of_the_four_starts_and_a_rule_said_alike_of_all_starts_must_wait_for_all_four

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

def stage : Fin 9 → ℕ := ![0,1,1,0,2,2,3,3,4]

def cleared : Fin 9 → ℕ := ![0,1,0,1,1,0,1,0,1]

/-- One pending event and a chain of four. The last event of the
    chain needs the pending event to have finished strictly earlier. -/
def edge (i j : Fin 9) : Prop :=
  (cleared j = cleared i ∨ cleared j = cleared i + 1) ∧
  (stage j = stage i ∨ stage j = stage i + 1) ∧ i ≠ j ∧
  (stage j = 4 → cleared i = 1)

def base (b : Bool) : St := if b then z2 else z0

def node (b : Bool) (i : Fin 9) := if b then swapG (SeedOfTime.g i) else SeedOfTime.g i

def pending (b : Bool) : Fin 8 := if b then 1 else 5

def chain (b : Bool) : Fin 4 → Fin 8 := if b then ![4,5,7,6] else ![0,1,6,7]

end CausalOrder
