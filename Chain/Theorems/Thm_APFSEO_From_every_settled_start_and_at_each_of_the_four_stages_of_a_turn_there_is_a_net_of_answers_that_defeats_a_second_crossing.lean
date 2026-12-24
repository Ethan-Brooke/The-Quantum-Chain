/-
name: APFSEO_From_every_settled_start_and_at_each_of_the_four_stages_of_a_turn_there_is_a_net_of_answers_that_defeats_a_second_crossing
title: From every settled start and at each of the four stages of a turn there is a net of answers that defeats a second crossing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When a common rotation survives gate perturbations" (Closet apf-seo/time-gate-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 all_cuts: sixteen nets, each checked state by state.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheSixteenNetsOfAnswers
import Theorems.Thm_APFSEO_A_rule_chooses_when_to_cross_the_drive_while_any_open_gate_may_answer_and_where_the_gates_can_answer_so_that_no_crossing_helps_the_rule_must_not_cross
import Definitions.Def_APFSEO_ARuleThatChoosesWhenToCrossWhileTheGatesAnswerFreely

set_option autoImplicit false

namespace FreeGate

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion CompletionStudy

theorem all_cuts (a : St) (ha : held a) (k : ℕ) (hk : k < 4) :
    Nonempty (Net a.1 (pulse k a)) := by
  rcases four a ha with rfl|rfl|rfl|rfl <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨w00⟩
  · exact ⟨w01⟩
  · exact ⟨w02⟩
  · exact ⟨w03⟩
  · exact ⟨w10⟩
  · exact ⟨w11⟩
  · exact ⟨w12⟩
  · exact ⟨w13⟩
  · exact ⟨w20⟩
  · exact ⟨w21⟩
  · exact ⟨w22⟩
  · exact ⟨w23⟩
  · exact ⟨w30⟩
  · exact ⟨w31⟩
  · exact ⟨w32⟩
  · exact ⟨w33⟩

end FreeGate
