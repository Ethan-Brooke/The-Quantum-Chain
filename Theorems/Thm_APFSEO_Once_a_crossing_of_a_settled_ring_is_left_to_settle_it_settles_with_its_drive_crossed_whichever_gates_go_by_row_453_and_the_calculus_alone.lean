/-
name: APFSEO_Once_a_crossing_of_a_settled_ring_is_left_to_settle_it_settles_with_its_drive_crossed_whichever_gates_go_by_row_453_and_the_calculus_alone
title: Once a crossing of a settled ring is left to settle, it settles with its drive crossed whichever gates go, by row 453 and the calculus alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the common turn already guarantees" (Closet apf-seo/time-response-sources-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 from_453, installed_selector: also with the rule that reads five bits and keeps no count.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheMovesOfRow453AsAnswers
import Theorems.Thm_APFSEO_A_rule_chooses_when_to_cross_the_drive_while_any_open_gate_may_answer_and_where_the_gates_can_answer_so_that_no_crossing_helps_the_rule_must_not_cross
import Theorems.Thm_APFSEO_Crossed_back_after_three_of_its_four_changes_a_ring_has_two_orders_open_and_yet_one_end_since_every_run_of_changes_from_there_stops_at_one_settled_state_in_at_most_five
import Theorems.Thm_APFSEO_Five_steps_of_the_self_timed_ring_are_the_turn_of_the_calculus_yet_the_way_back_passes_the_same_tests_of_its_ends_and_shows_the_same_input_at_each_return
import Definitions.Def_APFSEO_ARuleThatChoosesWhenToCrossWhileTheGatesAnswerFreely
import Definitions.Def_APFSEO_TheNineStatesThatCanFollowAnEarlyCrossingAndHowManyChangesAreLeft
import Definitions.Def_APFSEO_WhatTheTestsOfTheEndsAskOfAStep

set_option autoImplicit false

namespace GateSource

open LawsOfForm OwnMotion CompletionStudy

open APFPaper5.K1.SideAndRing (St held knock)

open FreeGate (Back)

open APFSib.E4AsWritten (TurnsSome)

/-- C6: let the ring settle. The selector need only agree during the
    four stages of this particular crossing. No later flip is prescribed. -/
theorem from_453 (a : St) (ha : held a) (p : St → Bool)
    (settleFirst : ∀ i : Fin 4, p (pulse i.val a) = false) :
    Back moves p a.1 (CompletionStudy.flip a) := by
  have last : Back moves p a.1 (pulse 4 a) := by
    refine .done ((in_flight a ha 4 le_rfl).2.mpr rfl) ?_
    change (!a.1) ≠ a.1
    cases a.1 <;> decide
  have back (k : ℕ) (hk : k < 4) (h : Back moves p a.1 (pulse (k+1) a)) :
      Back moves p a.1 (pulse k a) := by
    obtain ⟨j,hj⟩ := SeedOfTime.use_453 a ha ⟨k,hk⟩
    have un : ¬held (pulse k a) := by
      intro r
      exact (hj j).mpr rfl (congrFun (show eightStep (pulse k a).1 (pulse k a).2 = _ from r) j)
    refine .release un (settleFirst ⟨k,hk⟩) ?_ ?_
    · refine ⟨eightStep (pulse k a).1 (pulse k a).2, (SeedOfTime.same_moves _ _).mp ?_⟩
      exact ⟨fun _ => Or.inr rfl,un⟩
    · intro y u
      obtain ⟨localStep,different⟩ := (SeedOfTime.same_moves _ _).mpr u
      rw [forced_update hj localStep different]
      exact h
  exact back 0 (by decide) (back 1 (by decide) (back 2 (by decide) (back 3 (by decide) last)))

/-- The existing five-bit autonomous selector supplies this policy
    on the normal path. It has no step counter. -/
theorem installed_selector (a : St) (ha : held a) :
    ready a = true ∧ Back moves ready a.1 (CompletionStudy.flip a) ∧
    tick^[5] a = APFCalculus.turn a := by
  refine ⟨(five_correct a (Or.inl ha)).mpr ha, from_453 a ha ready ?_,realizes_turn a ha⟩
  intro k
  have path : normalPath (pulse k.val a) := Or.inr ⟨a,ha,k,rfl⟩
  have bad : ¬ held (pulse k.val a) := before_rest a ha k.val k.isLt
  exact Bool.eq_false_iff.mpr (fun e => bad ((five_correct _ path).mp e))

end GateSource
