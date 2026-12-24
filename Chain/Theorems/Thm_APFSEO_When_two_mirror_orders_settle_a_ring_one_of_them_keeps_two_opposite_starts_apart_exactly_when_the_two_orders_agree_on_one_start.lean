/-
name: APFSEO_When_two_mirror_orders_settle_a_ring_one_of_them_keeps_two_opposite_starts_apart_exactly_when_the_two_orders_agree_on_one_start
title: When two mirror orders settle a ring, one of them keeps two opposite starts apart exactly when the two orders agree on one start
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When do two update orders count as the same turn?" (Closet apf-seo/time-one-step-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. mirror_move, mirror_list, conjugate, two_states: the mirror.
 2. dichotomy, mark_iff: agreement of the two orders, and what one keeps.
 3. held_returns, phase_test, undo_iff: on safe histories, and as being able to undo the step.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhatARingComesToByOneOfTwoMirrorOrdersAfterACrossing
import Theorems.Thm_APFSeeker_On_a_reached_history_a_crossing_is_safe_exactly_when_it_wakes_the_ring_and_two_fixed_mirror_orders_of_seven_refreshes_end_with_the_same_third_mark
import Theorems.Thm_APFSEO_A_timing_that_does_the_same_at_every_use_undoes_itself_in_two_and_makes_the_third_mark_re_enter_can_still_fail_the_two_orders_so_re_entry_of_a_mark_is_not_enough
import Definitions.Def_APFSeeker_SevenRefreshesAndTheirMirrorAndWhatTheThirdMarkReadsAfterEach
import Definitions.Def_APFSEO_TwoCrossingsTwoChangesApartAndThenFiveRounds

set_option autoImplicit false

namespace OneStep

open PhaseRetention

open Blank362 (checkEnd schedule Selection read3)

open CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

/-- Reflect the gate names and the refresh mask together. -/
theorem mirror_move (d : Bool) (v : Gates) (m : Selection) :
    Blank362.refresh d (swapG v) (swapG m) = swapG (Blank362.refresh d v m) := by
  funext i
  rw [permutes]
  unfold Blank362.refresh
  rw [gate_symmetry,permutes,permutes,permutes]

theorem mirror_list (d : Bool) (v : Gates) (l : List Selection) :
    Blank362.finish d (swapG v) (l.map swapG) = swapG (Blank362.finish d v l) := by
  induction l generalizing v with
  | nil => rfl
  | cons q t ih =>
    change Blank362.finish d (Blank362.refresh d (swapG v) (swapG q)) (t.map swapG) =
      swapG (Blank362.finish d (Blank362.refresh d v q) t)
    rw [mirror_move,ih]

theorem conjugate (b : Bool) (x : St) :
    returnedBy b (twin x) = twin (returnedBy (!b) x) := by
  have e (v : St) : returnedBy true (twin v) = twin (returnedBy false v) :=
    Prod.ext rfl (mirror_list (!v.1) v.2 Blank362.first)
  cases b
  · have p := congrArg twin (e (twin x))
    rw [twin_twice,twin_twice] at p
    exact p.symm
  · exact e x

theorem two_states (x y : St) (h : held x) (g : held y) (a : x.1 = y.1) :
    x = y ∨ x = twin y := by
  revert a
  rcases four x h with rfl|rfl|rfl|rfl <;>
    rcases four y g with rfl|rfl|rfl|rfl <;> decide

/-- On two settled endpoints at one drive, either order retaining the
    pair forces agreement. If they differ, each order forgets the pair. -/
theorem dichotomy (x : St) (h : ∀ b, held (returnedBy b x)) (b : Bool) :
    agreeHere x ↔ faithful b x := by
  unfold agreeHere faithful
  rw [conjugate]
  have eq : returnedBy false x = returnedBy true x ↔
      returnedBy b x = returnedBy (!b) x := by cases b; exact Iff.rfl; exact eq_comm
  rw [eq]
  constructor
  · intro a
    rw [a]
    exact Ne.symm (PhaseRetention.opposite _ (h _)).2.1
  · intro ne
    exact (two_states _ _ (h b) (h (!b)) rfl).resolve_right ne

theorem held_returns {x z : St} (h : Follow true x z) (b : Bool) :
    held (returnedBy b x) := by
  cases b
  · exact (Blank362.checks_on_reached h).1.1
  · exact (Blank362.checks_on_reached h).1.2

theorem mark_iff (x : St) (h : ∀ b, held (returnedBy b x)) :
    agreeHere x ↔ read3 false (CompletionStudy.flip x) = read3 true (CompletionStudy.flip x) := by
  constructor
  · exact fun e => congrArg (fun z : St => z.2 3) e
  · intro e
    rcases two_states _ _ (h false) (h true) rfl with a|a
    · exact a
    · change (returnedBy false x).2 3 = (returnedBy true x).2 3 at e
      rw [a] at e
      exact absurd e (PhaseRetention.opposite _ (h true)).2.2

theorem phase_test {x z : St} (h : Follow true x z) (a : uptake x) (b : Bool) :
    faithful b x ↔ Settles (CompletionStudy.flip x) := by
  rw [← dichotomy x (held_returns h) b,mark_iff x (held_returns h)]
  exact ((Blank362.test_iff h).trans (and_iff_right (wakes a))).symm

theorem undo_iff {x : St} (d : x ≠ twin x) (b : Bool) :
    canUndo b x ↔ faithful b x := by
  constructor
  · rintro ⟨f,p,q⟩ e
    exact d (p.symm.trans ((congrArg f e).trans q))
  · intro h
    exact ⟨fun y => if y = returnedBy b x then x else twin x,if_pos rfl,if_neg (Ne.symm h)⟩

end OneStep
