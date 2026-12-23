/-
name: APFSEO_A_rule_chooses_when_to_cross_the_drive_while_any_open_gate_may_answer_and_where_the_gates_can_answer_so_that_no_crossing_helps_the_rule_must_not_cross
title: A rule chooses when to cross the drive while any open gate may answer, and where the gates can answer so that no crossing helps, the rule must not cross
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When a common rotation survives gate perturbations" (Closet apf-seo/time-gate-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. one_changes, scope: one gate at a time, or any set.
 2. no_cross: the use of such a net of answers.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARuleThatChoosesWhenToCrossWhileTheGatesAnswerFreely
import Theorems.Thm_APFSEO_If_at_most_one_gate_is_unstable_crossing_the_input_opens_one_single_response_exactly_when_the_ring_is_settled_and_a_ring_that_crosses_only_then_takes_a_knock_in_five_steps
import Definitions.Def_APFSEO_OneUnstableGateAndARuleThatCrossesTheInputOnlyWhenOneResponseOpens

set_option autoImplicit false

namespace FreeGate

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion CompletionStudy

theorem one_changes {z : St} {i : Fin 8} (h : hot z i) : change z (one z i) := by
  constructor
  · intro j
    unfold one
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro e
    exact h (by simpa [one] using congrFun e i)

theorem scope : (admits oneOnly ∧ honest oneOnly) ∧ (admits change ∧ honest change) := by
  refine ⟨⟨fun z i h => ⟨i,h,rfl⟩,?_⟩,fun _ _ h => one_changes h,fun _ _ h => h⟩
  rintro z y ⟨i,h,rfl⟩
  exact one_changes h

theorem no_cross {Uo : Options} {f : GateRule} {x : St} {d : Bool}
    (ad : admits Uo) (t : Net d x) (success : Back Uo f d x) : f x = false := by
  by_contra fail
  have avoid : ∀ z, Back Uo f d z → z ∉ t.states := by
    intro z h
    induction h with
    | @done y settled changed => exact fun inside => changed (t.stop y inside settled)
    | @cross y h _ _ ih => exact fun inside => ih (t.cross y inside h)
    | @release y h push _ _ ih =>
      intro inside
      rcases t.gate y inside h with e | ⟨i,p,m⟩
      · exact fail (e ▸ push)
      · exact ih _ (ad y i p) m
  exact avoid x success t.entry

end FreeGate
