/-
name: APFSEO_Two_fixed_orders_of_refreshing_tell_whether_a_crossing_is_safe_for_it_is_so_exactly_when_two_starts_half_a_turn_apart_are_still_apart_after_either_order
title: Two fixed orders of refreshing tell whether a crossing is safe, for it is so exactly when two starts half a turn apart are still apart after either order
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. opposite, twin_twice, update_dr, symmetric_update, probe_symmetry: the two starts and the two orders.
 2. flight_probes, extra_probes, two_probes: the test and the rule agree on every history.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoFixedListsOfGatesToRefresh
import Theorems.Thm_APFSEO_A_crossing_is_safe_exactly_when_it_wakes_the_ring_and_leaves_no_way_to_the_state_with_all_eight_gates_blank_so_shutting_out_that_one_state_gives_the_count_of_knocks
import Definitions.Def_APFSEO_TheStateWithAllGatesBlankAndHistoriesThatShutItOut

set_option autoImplicit false

namespace PhaseRetention

open CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

/-- A half turn exchanges the two stable possibilities at fixed drive. -/
theorem opposite (x : St) (a : held x) :
    twin x = knock (knock x) ∧ twin x ≠ x ∧ (twin x).2 3 ≠ x.2 3 := by
  rcases four x a with rfl|rfl|rfl|rfl <;> decide

theorem twin_twice (x : St) : twin (twin x) = x := Prod.ext rfl (twice _)

theorem update_dr (x : St) (l : List (Fin 8 → Bool)) : (applyList l x).1 = x.1 := by
  induction l generalizing x with
  | nil => rfl
  | cons q l ih => exact ih (update q x)

theorem symmetric_update (x : St) (q : Fin 8 → Bool) (h : ∀ i, q (perm i) = q i) :
    update q (twin x) = twin (update q x) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change (if q i then eightStep x.1 (swapG x.2) i else swapG x.2 i) =
    swapG (fun j => if q j then eightStep x.1 x.2 j else x.2 j) i
  rw [gate_symmetry,permutes,permutes,permutes]
  rw [h]

theorem probe_symmetry (x : St) (b : Bool) :
    applyList (probe b) (twin x) = twin (applyList (probe b) x) := by
  have h (l : List (Fin 8 → Bool)) (p : ∀ q ∈ l, ∀ i, q (perm i) = q i) (y : St) :
      applyList l (twin y) = twin (applyList l y) := by
    induction l generalizing y with
    | nil => rfl
    | cons q t ih =>
      change applyList t (update q (twin y)) = twin (applyList t (update q y))
      rw [symmetric_update _ _ (p q (by simp))]
      exact ih (fun r a => p r (by simp [a])) _
  apply h
  intro q a
  cases b <;> simp [probe] at a
  · rcases a with rfl|rfl|rfl <;> decide
  · rcases a with rfl|rfl <;> decide

theorem flight_probes (u : St) (a : held u) (k : ℕ) (hk : k ≤ 4) :
    passes (again u k) ↔ k = 0 ∨ k = 4 ∨ (k = 3 ∧ u.1 = true) := by
  rcases four u a with rfl|rfl|rfl|rfl <;> interval_cases k <;> decide +kernel

theorem extra_probes (b : Bool) (i : Fin 9) (e : extra i) (hi : i ≠ 0) :
    ¬ passes (CompletionStudy.flip (true,node b i)) := by
  rcases e with rfl|rfl|rfl|rfl
  · exact absurd rfl hi
  all_goals cases b <;> decide +kernel

theorem two_probes {x z : St} (h : Follow true x z) :
    Settles (CompletionStudy.flip x) ↔ ¬ held (CompletionStudy.flip x) ∧ passes (CompletionStudy.flip x) := by
  cases h with
  | rest a =>
    have t := fresh _ a
    exact iff_of_true t ⟨t.1,by rcases four _ a with rfl|rfl|rfl|rfl <;> decide +kernel⟩
  | @normal u k a hk =>
    change Settles (again u k) ↔ ¬ held (again u k) ∧ passes (again u k)
    have v := classify u a k (by omega)
    have w := flight_probes u a k (by omega)
    constructor
    · intro s
      exact ⟨s.1,w.mpr (Or.inr (v.mp s))⟩
    · rintro ⟨m,b⟩
      apply v.mpr
      apply (w.mp b).resolve_left
      rintro rfl
      apply m
      change eightStep (!(!u.1)) u.2 = u.2
      rw [Bool.not_not]
      exact a
  | pendingStep b i e t =>
    exact iff_of_false (pending_fork b i e (t rfl)) (fun d => extra_probes b i e (t rfl) d.2)

end PhaseRetention
