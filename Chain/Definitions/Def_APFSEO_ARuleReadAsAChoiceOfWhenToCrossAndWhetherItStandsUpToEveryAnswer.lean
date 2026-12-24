/-
name: APFSEO_ARuleReadAsAChoiceOfWhenToCrossAndWhetherItStandsUpToEveryAnswer
title: A rule read as a choice of when to cross and whether it stands up to every answer
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When a common rotation survives gate perturbations" (Closet apf-seo/time-gate-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: eventually, input, robust. Its drive decision is kept and the gates are freed.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARuleForBothRingsWithTheContactTriedAfterEachStep
import Theorems.Thm_APFSEO_A_rule_brings_the_ring_to_rest_with_its_drive_crossed_whatever_open_gates_answer_exactly_when_it_does_not_cross_again_during_the_four_stages
import Theorems.Thm_APFSEO_With_the_guarded_contact_tried_after_every_step_two_equal_rings_go_on_by_either_rule_with_no_crossing_from_it_one_pair_back_in_twenty_steps_and_the_other_in_twenty_eight

set_option autoImplicit false

namespace FreeGate

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion CompletionStudy

open RawOrbit (allowed fixed_tail begins standard clean exact_motion detour)

def eventually (f : St → St) := ∀ a, held a →
  ∃ n : ℕ, held (f^[n] a) ∧ (f^[n] a).1 ≠ a.1

/-- Keep the current-state drive decision. At a release allow the
    responding gate to change. No hidden counter is consulted. -/
def input (f : St → St) (x : St) := decide ((f x).1 ≠ x.1)

def robust (Uo : Options) (f : St → St) := ∀ a, held a → Back Uo (input f) a.1 (flip a)

end FreeGate
