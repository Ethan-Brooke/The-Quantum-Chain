/-
name: APFSEO_ATurnMadeInSomeNumberOfStepsPutForTheKeepersAnswer
title: A turn made in some number of steps put for the keepers answer
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the common turn already guarantees" (Closet apf-seo/time-response-sources-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: respond, realizes, old_tests. And the two tests of the keeper.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFPaper5_K1_the_wave_without_end_needs_only_that_no_run_of_perturbations_tells_the_returned_state_from_the_held_one
import Definitions.Def_APFSEO_ARuleReadAsAChoiceOfWhenToCrossAndWhetherItStandsUpToEveryAnswer
import Definitions.Def_APFSEO_WhatTheTestsOfTheEndsAskOfAStep
import Theorems.Thm_APFSEO_A_rule_that_moves_of_itself_and_rests_with_its_drive_crossed_whatever_open_gates_answer_is_the_ordinary_turn_and_the_seven_step_rule_fails_if_one_gate_answers_otherwise
import Theorems.Thm_APFSEO_Five_steps_of_the_self_timed_ring_are_the_turn_of_the_calculus_yet_the_way_back_passes_the_same_tests_of_its_ends_and_shows_the_same_input_at_each_return

set_option autoImplicit false

namespace GateSource

open LawsOfForm OwnMotion CompletionStudy

open APFPaper5.K1.SideAndRing (St held knock)

open FreeGate (Back)

open APFPaper1.Enforce APFPaper5.K1

open SideAndRing (pert after)

open RawOrbit (detour)

/-- Test the keeper with an actual n-update implementation. The original
    perturbation argument remains untouched, as does the observed side. -/
def respond (f : St → St) (n : ℕ) (q : Bool) (t : St → St) (a : St) : St :=
  if q then f^[n] (t a) else t a

def realizes (f : St → St) (n : ℕ) :=
  ∀ z, held z → f^[n] z = APFCalculus.turn z

def old_tests (f : St → St) (n : ℕ) :=
  MaintainsAgainst pert held Prod.fst (respond f n true) ∧
  PutsBackAsFarAsRunsCanTell pert held Prod.fst (respond f n) true

end GateSource
