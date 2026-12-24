/-
name: APFSEO_If_all_eight_gates_go_together_the_same_number_of_rounds_between_crossings_the_ring_is_ever_settled_again_at_a_crossing_exactly_when_that_number_is_four_or_more
title: If all eight gates go together the same number of rounds between crossings, the ring is ever settled again at a crossing exactly when that number is four or more
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. slow, slow_trace: with four or more, each crossing is a knock.
 2. fast_cycle, fast_never_settles: with one, two or three it runs into a loop and is never settled.
 3. return_iff, drive_wave: the criterion; and the input goes over at every crossing in both cases.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ACrossingAndThenAFixedNumberOfRounds
import Theorems.Thm_APFSEO_From_a_settled_ring_one_crossing_of_the_input_wakes_one_gate_at_a_time_so_with_any_delays_and_any_gates_tried_the_settled_end_comes_after_four_changes_and_is_the_knock
import Definitions.Def_APFSEO_RunsOfTheEightGatesInWhichAnyGatesMayRespondAndWaitsAreFree

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

theorem drive_wave (z : St) (h n : ℕ) :
    ((pulse h)^[n+1] z).1 = value (Form.cross (normal ((pulse h)^[n] z).1)) := by
  rw [Function.iterate_succ_apply']
  change (!((pulse h)^[n] z).1) = _
  cases ((pulse h)^[n] z).1 <;> rfl

theorem slow (z : St) (hz : held z) {h : ℕ} (hh : 4 ≤ h) : pulse h z = knock z := by
  have e := (TheKnockForced.the_knock_crosses_the_input_is_held_and_four_or_more_steps_give_its_ring
    z hz).2.2 h hh
  exact Prod.ext rfl e

theorem slow_trace (z : St) (hz : held z) {h : ℕ} (hh : 4 ≤ h) (n : ℕ) :
    ((pulse h)^[n] z) = knock^[n] z ∧ held ((pulse h)^[n] z) := by
  induction n with
  | zero => exact ⟨rfl,hz⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' knock,slow _ ih.2 hh]
    exact ⟨congrArg knock ih.1,(a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ ih.2).1⟩

theorem fast_cycle (z : St) (hz : held z) {h : ℕ} (hp : 0 < h) (hf : h < 4) : fastCheck h z := by
  obtain ⟨a, s⟩ := z
  have hs : eightStep a s = s := hz
  rcases SettledByTwoOutputs.a_settled_state_is_one_of_four a s hs with
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    (rcases (show h = 1 ∨ h = 2 ∨ h = 3 by omega) with rfl|rfl|rfl) <;> decide +kernel

theorem fast_never_settles (z : St) (hz : held z) {h : ℕ} (hp : 0 < h) (hf : h < 4)
    (n : ℕ) : ¬ held ((pulse h)^[n+1] z) := by
  obtain ⟨period,base⟩ := fast_cycle z hz hp hf
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 10
    · exact base ⟨n,small⟩
    have e : ((pulse h)^[n+1] z) = ((pulse h)^[(n-4)+1] z) := by
      have a := congrArg ((pulse h)^[n-9]) period
      rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
        show n-9+10 = n+1 by omega, show n-9+6 = n-4+1 by omega] at a
      exact a
    rw [e]
    exact ih (n-4) (by omega)

theorem return_iff (z : St) (hz : held z) {h : ℕ} (hp : 0 < h) :
    (∃ n : ℕ, held ((pulse h)^[n+1] z)) ↔ 4 ≤ h := by
  constructor
  · rintro ⟨n,hn⟩
    by_contra e
    exact fast_never_settles z hz hp (by omega) n hn
  · exact fun hh => ⟨0,(slow_trace z hz hh 1).2⟩

end OwnMotion
