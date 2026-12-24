/-
name: APFSEO_Five_steps_of_the_self_timed_ring_are_the_turn_of_the_calculus_yet_the_way_back_passes_the_same_tests_of_its_ends_and_shows_the_same_input_at_each_return
title: Five steps of the self timed ring are the turn of the calculus, yet the way back passes the same tests of its ends and shows the same input at each return
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Does a crossing have to wait for the previous one to finish?" (Closet apf-seo/mobius-completion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. realizes_turn: the turn of eight marks.
 2. same_checks, same_return_mark, return_reentry, c4_at_return: what the ends do not tell.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhatTheTestsOfTheEndsAskOfAStep
import Theorems.Thm_APFSEO_After_a_paid_service_the_self_timed_wire_gives_one_common_turn_at_every_fifth_use_on_both_original_launches_and_beside_it_the_way_back_is_allowed_at_the_same_whole_bill
import Definitions.Def_APFSEO_OneWireRepeated

set_option autoImplicit false

namespace CompletionStudy

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

/-- A fresh computation of the supplied C6 operation by the selective wire. -/
theorem realizes_turn (z : St) (hz : held z) :
    CompletionStudy.tick^[5] z = APFCalculus.turn z := (first_return z hz).1

theorem same_checks (z : St) (hz : held z) :
    endpoints APFCalculus.turn z ∧ endpoints reversed z ∧
    (reversed z).1 = !z.1 ∧ reversed z ≠ APFCalculus.turn z := by
  refine ⟨APFCalculus.settled_the_ring_turns_a_quarter_at_each_crossing z.1 z.2 hz,?_⟩
  have a (u : St) (h : held u) : reversed u = knock (knock (knock u)) := (interrupted u h).1
  have r {u : St} (hu : held u) := (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter u hu).1
  have g (u : St) (h : held u) : held (reversed u) := by rw [a u h]; exact r (r (r h))
  unfold endpoints
  have b := g z hz
  have c := g _ b
  rw [a _ (g _ c),a _ c,a _ b,a _ hz]
  rcases four z hz with rfl|rfl|rfl|rfl <;> decide +kernel

/-- The two rules give the identical mark sequence in return number.
    This comparison hides extra internal crossings of the interrupted process. -/
theorem same_return_mark (z : St) (hz : held z) (n : ℕ) :
    (reversed^[n] z).1 = (APFCalculus.turn^[n] z).1 ∧ held (reversed^[n] z) := by
  induction n with
  | zero => exact ⟨rfl,hz⟩
  | succ n ih =>
    have a := same_checks _ ih.2
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' APFCalculus.turn]
    refine ⟨a.2.2.1.trans (congrArg Bool.not ih.1),?_⟩
    unfold held
    rw [a.2.2.1]
    exact a.2.1.1

theorem return_reentry (z : St) (hz : held z) :
    APFSib.Basement.ReEnters (fun n => (reversed^[n] z).1) := by
  intro n
  have a := same_return_mark z hz n
  change (reversed^[n+1] z).1 = value (Form.cross (normal (reversed^[n] z).1))
  rw [Function.iterate_succ_apply',(same_checks _ a.2).2.2.1]
  cases (reversed^[n] z).1 <;> rfl

theorem c4_at_return (z : St) (hz : held z) (n : ℕ) :
    (reversed^[n+1] z).1 ≠ (reversed^[n] z).1 ∧
    (reversed^[n+2] z).1 = (reversed^[n] z).1 :=
  APFCalculus.a_mark_that_re_enters_is_crossed_at_every_step (fun k => (reversed^[k] z).1) (return_reentry z hz) n

end CompletionStudy
