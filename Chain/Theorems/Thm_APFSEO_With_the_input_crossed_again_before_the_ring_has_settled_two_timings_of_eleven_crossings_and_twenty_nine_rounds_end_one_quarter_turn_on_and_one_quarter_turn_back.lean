/-
name: APFSEO_With_the_input_crossed_again_before_the_ring_has_settled_two_timings_of_eleven_crossings_and_twenty_nine_rounds_end_one_quarter_turn_on_and_one_quarter_turn_back
title: With the input crossed again before the ring has settled, two timings of eleven crossings and twenty nine rounds end one quarter turn on and one quarter turn back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. event_values, same_crossings, matched_counts: the input's history is the same in both.
 2. early_recross: three crossings, two of them early.
 3. matched_forward, matched_reverse, opposite_readings: the two ends, from every settled start, and first settled at the end.
note: So the crossings alone do not say which way round a ring has gone. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARingCrossedAfterGivenNumbersOfRoundsAndTheFirstTimeItIsSettledAgain
import Theorems.Thm_APFSEO_If_all_eight_gates_go_together_the_same_number_of_rounds_between_crossings_the_ring_is_ever_settled_again_at_a_crossing_exactly_when_that_number_is_four_or_more
import Definitions.Def_APFSEO_ACrossingAndThenAFixedNumberOfRounds

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

/-- Count input crossings, irrespective of how many gate rounds separate them. -/
theorem event_values (z : St) (ds : List ℕ) :
    (follow z ds).1 = Bool.not^[ds.length] z.1 := by
  induction ds generalizing z with
  | nil => rfl
  | cons d ds ih =>
    rw [follow,ih,List.length_cons,Function.iterate_succ_apply]
    rfl

theorem matched_counts : straight.length = 11 ∧ reverseTiming.length = 11 ∧
    straight.sum = 29 ∧ reverseTiming.sum = 29 := by decide

theorem same_crossings (z : St) (k : ℕ) :
    (follow z (straight.take k)).1 = (follow z (reverseTiming.take k)).1 := by
  rw [event_values,event_values,List.length_take,List.length_take]
  rfl

/-- A short example with three crossings and nine rounds. -/
theorem early_recross (z : St) (hz : held z) :
    firstReturn z [2,3,4] ∧ follow z [2,3,4] = knock (knock (knock z)) := by
  obtain ⟨a,s⟩ := z
  have hs : eightStep a s = s := hz
  rcases SettledByTwoOutputs.a_settled_state_is_one_of_four a s hs with
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide +kernel

theorem matched_forward (z : St) (hz : held z) :
    firstReturn z straight ∧ follow z straight = knock z := by
  obtain ⟨a,s⟩ := z
  have hs : eightStep a s = s := hz
  rcases SettledByTwoOutputs.a_settled_state_is_one_of_four a s hs with
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide +kernel

theorem matched_reverse (z : St) (hz : held z) :
    firstReturn z reverseTiming ∧ follow z reverseTiming = knock (knock (knock z)) := by
  obtain ⟨a,s⟩ := z
  have hs : eightStep a s = s := hz
  rcases SettledByTwoOutputs.a_settled_state_is_one_of_four a s hs with
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide +kernel

theorem opposite_readings (z : St) (hz : held z) :
    (follow z straight).2 3 = !(z.2 7) ∧ (follow z straight).2 7 = z.2 3 ∧
    (follow z reverseTiming).2 3 = z.2 7 ∧ (follow z reverseTiming).2 7 = !(z.2 3) := by
  rw [(matched_forward z hz).2,(matched_reverse z hz).2]
  obtain ⟨h1,a,b⟩ := a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz
  obtain ⟨h2,c,d⟩ := a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ h1
  obtain ⟨_,e,f⟩ := a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ h2
  rw [e,f,c,d,a,b]
  simp

end OwnMotion
