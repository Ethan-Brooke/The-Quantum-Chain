/-
name: APFSEO_ACrossingAndThenAFixedNumberOfRounds
title: A crossing and then a fixed number of rounds
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: pulse, fastCheck, (an instance). Fed its own input crossed.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_RunsOfTheEightGatesInWhichAnyGatesMayRespondAndWaitsAreFree
import Theorems.Thm_APFSEO_From_a_settled_ring_one_crossing_of_the_input_wakes_one_gate_at_a_time_so_with_any_delays_and_any_gates_tried_the_settled_end_comes_after_four_changes_and_is_the_knock

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

/-- The same waiting time on every crossing. The drive is fed its own negation. -/
def pulse (h : ℕ) (z : St) : St := (!z.1,settle eightStep (!z.1) h z.2)

def fastCheck (h : ℕ) (z : St) : Prop :=
  ((pulse h)^[10] z) = ((pulse h)^[6] z) ∧
  ∀ j : Fin 10, eightStep ((pulse h)^[j.val+1] z).1 ((pulse h)^[j.val+1] z).2 ≠ ((pulse h)^[j.val+1] z).2

instance (h : ℕ) (z : St) : Decidable (fastCheck h z) := by
  unfold fastCheck
  infer_instance

end OwnMotion
