/-
name: APFSEO_Crossed_back_at_the_first_chance_and_then_refreshed_all_together_two_starts_half_a_turn_apart_come_to_the_same_state_and_yet_both_outputs_go_on_changing_at_every_round
title: Crossed back at the first chance and then refreshed all together, two starts half a turn apart come to the same state, and yet both outputs go on changing at every round
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. erase, no_decoder: nothing left tells the two starts apart.
 2. cycle_start, cycle_step, trapped, laps, crossing_outputs: the loop of two states, where each output re-enters.
 3. exit_values: either settled state can be reached from it.
note: So a mark that goes on alternating does not show that the start is kept. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheLoopOfTwoStatesWithAllGatesAlikeAndTheWaysOutOfIt
import Theorems.Thm_APFSEO_If_a_crossing_is_allowed_only_when_it_wakes_a_gate_at_the_input_and_passes_the_two_orders_every_history_left_alone_settles_to_its_count_of_knocks
import Definitions.Def_APFSEO_ACrossingThatWakesAnInputGateAndPassesTheTwoOrders

set_option autoImplicit false

namespace PhaseRetention

open CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

open APFSib.Basement (ReEnters)

theorem erase (z : St) (a : held z) :
    loopStart z = phase z.1 ∧ loopStart (twin z) = loopStart z ∧
    uptake (pulse 1 z) ∧ twin z ≠ z := by
  rcases four z a with rfl|rfl|rfl|rfl <;> decide +kernel

theorem cycle_start (a : Bool) : inLoop (phase a) := by cases a <;> decide

theorem cycle_step (x : St) (h : inLoop x) :
    inLoop (refresh x) ∧ ¬ held x ∧ refresh (refresh x) = x ∧
    x.2 3 = x.2 7 ∧ (refresh x).2 3 = !x.2 3 ∧ (refresh x).2 7 = !x.2 7 := by
  obtain ⟨a,v⟩ := x
  change (a,v) = darkAt a ∨ (a,v) = refresh (darkAt a) at h
  rcases h with e|e <;> rw [e] <;> cases a <;> decide

theorem trapped (x : St) (h : inLoop x) (n : ℕ) : inLoop (refresh^[n] x) := by
  induction n with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact (cycle_step _ ih).1

theorem laps (x : St) (h : inLoop x) (n : ℕ) : refresh^[2*n] x = x := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [show 2*(i+1) = 2+2*i by omega,Function.iterate_add_apply,ih]
    exact (cycle_step _ h).2.2.1

theorem crossing_outputs (x : St) (h : inLoop x) (i : Fin 8) (hi : i = 3 ∨ i = 7) :
    ReEnters (fun n => (refresh^[n] x).2 i) := by
  intro n
  have q := (cycle_step _ (trapped x h n)).2.2.2.2
  change (refresh^[n+1] x).2 i = value (Form.cross (normal ((refresh^[n] x).2 i)))
  rw [Function.iterate_succ_apply']
  have e : (refresh (refresh^[n] x)).2 i = !(refresh^[n] x).2 i :=
    hi.elim (fun a => a.symm ▸ q.1) (fun a => a.symm ▸ q.2)
  rw [e]
  cases (refresh^[n] x).2 i <;> rfl

theorem exit_values (a b : Bool) :
    applyList (exitList b) (phase a) = exitState a b ∧ held (exitState a b) ∧
    (exitState a b).1 = a ∧ (exitState a b).2 3 = b ∧
    exitState a (!b) = twin (exitState a b) := by cases a <;> cases b <;> decide +kernel

theorem no_decoder (z : St) (a : held z) :
    ¬ ∃ decode : St → Bool, decode (loopStart z) = z.2 3 ∧
      decode (loopStart (twin z)) = (twin z).2 3 := by
  rintro ⟨f,g,h⟩
  rw [(erase z a).2.1,g] at h
  exact (opposite z a).2.2 h.symm

end PhaseRetention
