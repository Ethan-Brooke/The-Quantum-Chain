/-
name: APFSEO_The_keeper_of_the_earlier_rows_is_served_as_well_by_the_seven_step_turn_which_passes_every_test_of_a_finished_knock_and_does_not_stand_up_to_a_gate_that_answers_otherwise
title: The keeper of the earlier rows is served as well by the seven step turn, which passes every test of a finished knock and does not stand up to a gate that answers otherwise
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the common turn already guarantees" (Closet apf-seo/time-response-sources-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. old_class, on_original, inherits_tests: the tests ask of finished turns.
 2. ordinary, interrupted, no_transfer: so they do not give the inside of a turn.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ATurnMadeInSomeNumberOfStepsPutForTheKeepersAnswer
import Theorems.Thm_APFSEO_A_rule_that_moves_of_itself_and_rests_with_its_drive_crossed_whatever_open_gates_answer_is_the_ordinary_turn_and_the_seven_step_rule_fails_if_one_gate_answers_otherwise
import Theorems.Thm_APFSEO_Five_steps_of_the_self_timed_ring_are_the_turn_of_the_calculus_yet_the_way_back_passes_the_same_tests_of_its_ends_and_shows_the_same_input_at_each_return
import Definitions.Def_APFSEO_ARuleReadAsAChoiceOfWhenToCrossAndWhetherItStandsUpToEveryAnswer
import Definitions.Def_APFSEO_WhatTheTestsOfTheEndsAskOfAStep

set_option autoImplicit false

namespace GateSource

open LawsOfForm OwnMotion CompletionStudy

open APFPaper5.K1.SideAndRing (St held knock)

open FreeGate (Back)

open APFPaper1.Enforce APFPaper5.K1

open SideAndRing (pert after)

open RawOrbit (detour)

/-- The old perturbation is one *completed* knock. -/
theorem old_class (t : St → St) : t ∈ pert ↔ t = knock := Iff.rfl

theorem on_original {f : St → St} {n : ℕ} (run : realizes f n)
    (t : St → St) (ht : t ∈ pert) (a : St) (ha : held a) :
    respond f n true t a = after true t a := by
  have e : t = knock := ht
  subst t
  have h : held (knock a) := (complete_cycles a ha 1).2
  change f^[n] (knock a) = after true knock a
  rw [run _ h]
  change knock (knock a) = _
  rcases a with ⟨d,g⟩
  cases d <;> rfl

theorem inherits_tests {f : St → St} {n : ℕ} (run : realizes f n) : old_tests f n := by
  have old := put_back_up_to_a_change_they_cannot_see_is_put_back_as_far_as_runs_can_tell
    pert held (fun z : St => z.1) after true
    with_the_ring_in_the_state_the_keeper_puts_back_up_to_a_change_the_perturbation_cannot_see
  constructor
  · intro t ht a ha
    rw [on_original run t ht a ha]
    rfl
  · intro t ht a ha
    rw [on_original run t ht a ha]
    exact old t ht a ha

theorem ordinary : realizes tick 5 ∧ old_tests tick 5 ∧ FreeGate.robust FreeGate.oneOnly tick := by
  have h : realizes tick 5 := realizes_turn
  exact ⟨h,inherits_tests h,((FreeGate.criterion FreeGate.scope.1.1 FreeGate.scope.1.2
    RawOrbit.tick_allowed).mpr (fun _ _ _ => rfl)).2⟩

theorem interrupted : realizes detour 7 ∧ old_tests detour 7 ∧
    ¬FreeGate.robust FreeGate.oneOnly detour := by
  have h : realizes detour 7 := fun _ e => (RawOrbit.perturbed_turn _ e).1
  exact ⟨h,inherits_tests h,FreeGate.separating.2.1⟩

/-- A distinction even as strong as the entire final ring-state mapping
    cannot select robustness inside a turn. -/
theorem no_transfer :
    ¬ ∀ (f : St → St) (n : ℕ), (∀ z, RawOrbit.allowed z (f z)) →
      FreeGate.eventually f → realizes f n → old_tests f n → FreeGate.robust FreeGate.oneOnly f := by
  intro h
  exact interrupted.2.2 (h detour 7 RawOrbit.local_detour FreeGate.separating.1 interrupted.1 interrupted.2.1)

end GateSource
