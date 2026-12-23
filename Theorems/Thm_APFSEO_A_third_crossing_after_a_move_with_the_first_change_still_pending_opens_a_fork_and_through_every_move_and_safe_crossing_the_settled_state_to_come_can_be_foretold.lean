/-
name: APFSEO_A_third_crossing_after_a_move_with_the_first_change_still_pending_opens_a_fork_and_through_every_move_and_safe_crossing_the_settled_state_to_come_can_be_foretold
title: A third crossing after a move with the first change still pending opens a fork, and through every move and safe crossing the settled state to come can be foretold
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. disagree, pending_fork: the forks.
 2. from_node, after_move, after_cross, at_rest: the forecast goes with every move and every safe crossing.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhatARingInFlightWillSettleToIfLeftAlone
import Theorems.Thm_APFSEO_After_the_one_safe_early_crossing_one_pending_change_and_a_chain_of_four_can_go_in_any_order_but_that_the_last_of_the_chain_waits_for_the_pending_one
import Definitions.Def_APFSEO_TheNineStatesByTheirPlaceInTheChainAndThePendingChange

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

/-- Witnesses for crossing again during an overlap. -/
theorem disagree (x : St) (u v : Gates) (l r : List (Fin 8))
    (a : word x l u) (b : word x r v) (c : eightStep x.1 u = u)
    (d : eightStep x.1 v = v) (e : u ≠ v) : ¬ Settles x :=
  fun t => e (agree t ⟨c,_,run_word _ _ _ a⟩ ⟨d,_,run_word _ _ _ b⟩)

theorem pending_fork (b : Bool) (i : Fin 9) (h : extra i) (hi : i ≠ 0) :
    ¬ Settles (CompletionStudy.flip (true,node b i)) := by
  rcases h with rfl|rfl|rfl|rfl
  · exact absurd rfl hi
  · cases b
    · exact disagree _ z1.2 z3.2 [0,5] [1,5,6,4,3,2,1,7] (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact disagree _ z3.2 z1.2 [1,4] [1,5,7,0,2,3,5,6] (by decide) (by decide)
        (by decide) (by decide) (by decide)
  · cases b
    · exact disagree _ z1.2 z3.2 [0,1,5] [5,6,4,3,2,1,7] (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact disagree _ z3.2 z1.2 [1,4,5] [1,7,0,2,3,5,6] (by decide) (by decide)
        (by decide) (by decide) (by decide)
  · cases b
    · exact disagree _ z1.2 z3.2 [0,1,5,6] [4,3,2,1,5,7] (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact disagree _ z3.2 z1.2 [1,4,5,7] [0,1,2,3,5,6] (by decide) (by decide)
        (by decide) (by decide) (by decide)

theorem from_node (b : Bool) (j : Fin 9) (h : j ≠ 0) :
    Follow true (true,node b j) (knock (knock (base b))) := by
  have a : held (knock (base b)) := by cases b <;> decide
  have normal (k : ℕ) (hk : k < 4) (eq : (true,node b j) = pulse k (knock (base b))) :
      Follow true (true,node b j) (knock (knock (base b))) :=
    eq.symm ▸ Follow.normal a hk
  fin_cases j
  · exact absurd rfl h
  · exact normal 1 (by decide) (by cases b <;> decide)
  · exact Follow.pendingStep b _ (Or.inr (Or.inl rfl)) (fun _ => h)
  · exact normal 0 (by decide) (by cases b <;> decide)
  · exact normal 2 (by decide) (by cases b <;> decide)
  · exact Follow.pendingStep b _ (Or.inr (Or.inr (Or.inl rfl))) (fun _ => h)
  · exact normal 3 (by decide) (by cases b <;> decide)
  · exact Follow.pendingStep b _ (Or.inr (Or.inr (Or.inr rfl))) (fun _ => h)
  · change Follow true (true,node b 8) _
    rw [← (boundaries b).2.2.1]
    exact Follow.rest (by cases b <;> decide)

theorem after_move {p : Bool} {x z : St} (h : Follow p x z) (v : Gates)
    (m : TurnsSome x.1 x.2 v) : Follow true (x.1,v) z := by
  cases h with
  | rest a => exact absurd (quiet a m.2) m.1
  | @normal u k a hk =>
    obtain ⟨i,s⟩ := one_enabled u a k hk
    have e : v = (pulse (k+1) u).2 := forced_update s m.2 m.1
    rw [e]
    change Follow true (pulse (k+1) u) (knock u)
    rcases Nat.eq_or_lt_of_le (show k+1 ≤ 4 from hk) with eq|lt
    · rw [eq]
      exact Follow.rest (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter u a).1
    · exact Follow.normal a lt
  | pendingStep b i _ _ =>
    obtain ⟨j,e,rfl⟩ := (exact_graph b i v).mp m
    exact from_node b j (by
      have tab : ∀ i j, edge i j → j ≠ 0 := by unfold edge; decide
      exact tab i j e)

theorem after_cross {x z : St} (h : Follow true x z)
    (ok : Settles (CompletionStudy.flip x)) :
    Follow false (CompletionStudy.flip x) (knock z) := by
  cases h with
  | rest a => exact Follow.normal a (show 0 < 4 by decide)
  | @normal u k a hk =>
    obtain ⟨rfl,t⟩ := ((classify u a k (by omega)).mp ok).resolve_left (by omega)
    obtain ⟨b,rfl⟩ : ∃ b, u = base b := by
      rcases four u a with rfl|rfl|rfl|rfl
      · exact ⟨false,rfl⟩
      · contradiction
      · exact ⟨true,rfl⟩
      · contradiction
    change Follow false (again (base b) 3) _
    rw [(boundaries b).1]
    exact Follow.pendingStep b 0 (Or.inl rfl) (by decide)
  | pendingStep b i e j => exact absurd ok (pending_fork b i e (j rfl))

theorem at_rest {p : Bool} {x z : St} (h : Follow p x z) (hx : held x) : x = z := by
  cases h with
  | rest => rfl
  | normal a k => exact absurd hx (before_rest _ a _ k)
  | pendingStep b i e _ =>
    have tab : ∀ b i, extra i → ¬ held (true,node b i) := by unfold extra; decide
    exact absurd hx (tab b i e)

end CausalOrder
