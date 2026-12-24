/-
name: APFSEO_TheSignalMadeOfTheInputAndFourGates
title: The signal made of the input and four gates
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: matchPairs, enabled, observed, readsEnough, inputs. And which bits are enough.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_HistoriesInWhichEachCrossingOpensABoundedResponseWithOneEnd
import Theorems.Thm_APFSEO_If_a_gate_changes_between_crossings_and_each_crossing_opens_a_bounded_response_with_one_end_then_after_any_number_of_crossings_the_ring_settles_to_that_many_knocks

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

def matchPairs (a b c d e : Bool) : Bool := decide (b ≠ c ∧ d ≠ e ∧ decide (b = d) = a)

def enabled (x : St) := matchPairs x.1 (x.2 2) (x.2 3) (x.2 6) (x.2 7)

def observed (x : St) := ∃ u n p, History u n p x

def readsEnough (s : Finset (Fin 9)) :=
  ∀ x y, observed x → observed y → (∀ i ∈ s, bit x i = bit y i) → enabled x = enabled y

def inputs : Finset (Fin 9) := {0,3,4,7,8}

end CausalOrder
