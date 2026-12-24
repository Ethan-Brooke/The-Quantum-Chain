/-
name: APFSEO_If_a_gate_changes_between_crossings_and_each_crossing_opens_a_bounded_response_with_one_end_then_after_any_number_of_crossings_the_ring_settles_to_that_many_knocks
title: If a gate changes between crossings and each crossing opens a bounded response with one end, then after any number of crossings the ring settles to that many knocks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. forecast, bounded_tail, bounded, continue_path, arbitrary_crossings: for every history and every order.
 2. fresh, gate_run, all_counts, early_history: such histories exist for every number, and one with an overlap.
 3. undo: with no change asked between crossings the count fails.
note: That each crossing opens such a response is a premise. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_HistoriesInWhichEachCrossingOpensABoundedResponseWithOneEnd
import Theorems.Thm_APFSEO_A_third_crossing_after_a_move_with_the_first_change_still_pending_opens_a_fork_and_through_every_move_and_safe_crossing_the_settled_state_to_come_can_be_foretold
import Theorems.Thm_APFSEO_On_the_paid_service_every_run_that_can_follow_an_early_second_crossing_is_run_by_free_wires_so_where_the_ring_forks_both_ends_are_paid_ends_of_one_service
import Definitions.Def_APFSEO_WhatARingInFlightWillSettleToIfLeftAlone
import Definitions.Def_APFSEO_TheListOfWiresUpToASecondCrossingAndWhatCanBeReachedAfterIt

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

theorem forecast {u x : St} {n : ℕ} {p : Bool} (h : History u n p x) :
    Follow p x (knock^[n] u) := by
  induction h with
  | start a => exact Follow.rest a
  | gate _ m ih => exact after_move ih _ m
  | cross _ ok ih => rw [Function.iterate_succ_apply']; exact after_cross ih ok

theorem bounded_tail (x : St) (v : Gates) (h : held x ∨ Settles x)
    (m : TurnsSome x.1 x.2 v) : held (x.1,v) ∨ Settles (x.1,v) := by
  rcases h with a | ⟨_,N,t,b⟩
  · exact absurd (quiet a m.2) m.1
  by_cases q : held (x.1,v)
  · exact Or.inl q
  refine Or.inr ⟨q,N,t,?_⟩
  intro j y r
  have d := b _ _ (cons x m r)
  exact ⟨by omega,d.2⟩

theorem bounded {u x : St} {n : ℕ} {p : Bool} (h : History u n p x) :
    held x ∨ Settles x := by
  induction h with
  | start a => exact Or.inl a
  | gate _ m ih => exact bounded_tail _ _ ih m
  | cross _ ok _ => exact Or.inr ok

theorem continue_path {u x : St} {n : ℕ} {p : Bool} (h : History u n p x)
    {k : ℕ} {y : Gates} (r : Path x k y) : ∃ q, History u n q (x.1,y) := by
  obtain ⟨f,a,m,rfl⟩ := r
  induction k with
  | zero => rw [a]; exact ⟨p,h⟩
  | succ k ih =>
    obtain ⟨q,e⟩ := ih (fun i hi => m i (by omega))
    exact ⟨true,History.gate (x := (x.1,f k)) e (m k (by omega))⟩

/-- For any number of crossings, pause the input at any cut. Every
    maximal continuation settles at exactly the predicted ordinary knock. -/
theorem arbitrary_crossings {u x : St} {n : ℕ} {p : Bool} (h : History u n p x) :
    (held x ∨ Settles x) ∧
    (∃ v, EndsAt x v) ∧
    ∀ v, EndsAt x v → (x.1,v) = knock^[n] u := by
  have t := bounded h
  refine ⟨t,?_,?_⟩
  · rcases t with a|a
    · exact ⟨_,a,0,nil x⟩
    · exact terminal a
  · rintro v ⟨e,j,r⟩
    obtain ⟨_,d⟩ := continue_path h r
    exact at_rest (forecast d) e

theorem fresh (x : St) (hx : held x) : Settles (CompletionStudy.flip x) := by
  obtain ⟨u,a,rfl⟩ : ∃ u, held u ∧ x = knock u := by
    rcases four x hx with rfl|rfl|rfl|rfl
    · exact ⟨z3,by decide,by decide⟩
    · exact ⟨z0,by decide,by decide⟩
    · exact ⟨z1,by decide,by decide⟩
    · exact ⟨z2,by decide,by decide⟩
  exact flip_done u a

theorem gate_run {u : St} {n : ℕ} {x : St} (h : History u n true x)
    (a : held x) (k : ℕ) (hk : k ≤ 4) :
    History u (n+1) (decide (0 < k)) (pulse k x) := by
  induction k with
  | zero => exact History.cross h (fresh _ a)
  | succ j ih =>
    have m : TurnsSome (pulse j x).1 (pulse j x).2 (pulse (j+1) x).2 :=
      ⟨before_rest x a j hk, fun _ => Or.inr rfl⟩
    rw [decide_eq_true (Nat.zero_lt_succ j)]
    exact History.gate (ih (by omega)) m

theorem all_counts (u : St) (a : held u) (n : ℕ) :
    History u n true (knock^[n] u) ∧ held (knock^[n] u) := by
  induction n with
  | zero => exact ⟨History.start a,a⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨gate_run ih.1 ih.2 4 (by decide),
      (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ ih.2).1⟩

theorem early_history : History z0 2 false (again z0 3) ∧ ¬ held (pulse 3 z0) :=
  ⟨History.cross (gate_run (History.start (u := z0) (by decide)) (by decide) 3 (by decide)) overlap,by decide⟩

/-- Without a progress condition an immediate third crossing passes
    the same test and erases the second one. -/
theorem undo :
    let x := again z0 3
    Settles x ∧ Settles (CompletionStudy.flip x) ∧
    CompletionStudy.flip x = pulse 3 z0 ∧
    EndsAt (CompletionStudy.flip x) z1.2 ∧ z1 ≠ knock^[3] z0 := by
  have a := (bounded (gate_run (History.start (u := z0) (by decide)) (by decide) 3 (by decide))).resolve_left
    early_history.2
  exact ⟨overlap,a,rfl,⟨by decide,1,run_word _ [5] _ (by decide)⟩,by decide⟩

end CausalOrder
