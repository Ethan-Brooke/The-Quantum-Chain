/-
name: APFSEO_If_a_crossing_is_allowed_only_when_it_wakes_a_gate_at_the_input_and_passes_the_two_orders_every_history_left_alone_settles_to_its_count_of_knocks
title: If a crossing is allowed only when it wakes a gate at the input and passes the two orders, every history left alone settles to its count of knocks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. wakes, permission, histories, count_turns, no_blank: the same histories as before, with no end and no order put in.
 2. actual_overlap: early crossings are among them.
 3. controls: each of the two conditions is needed, and each of the two orders catches a loss the other does not.
note: That a crossing must pass the two orders is a premise. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ACrossingThatWakesAnInputGateAndPassesTheTwoOrders
import Theorems.Thm_APFSEO_Two_fixed_orders_of_refreshing_tell_whether_a_crossing_is_safe_for_it_is_so_exactly_when_two_starts_half_a_turn_apart_are_still_apart_after_either_order
import Definitions.Def_APFSEO_TwoFixedListsOfGatesToRefresh

set_option autoImplicit false

namespace PhaseRetention

open CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

theorem wakes {x : St} (u : uptake x) : ¬ held (CompletionStudy.flip x) := by
  rintro e
  obtain ⟨i,_,_,h⟩ := u
  exact h (congrFun e i)

theorem permission {p : Bool} {x z : St} (h : Follow p x z) :
    permits x ↔ enabled x = true := by
  cases h with
  | rest a => rcases four _ a with rfl|rfl|rfl|rfl <;> decide +kernel
  | @normal u k a hk =>
    rcases four u a with rfl|rfl|rfl|rfl <;> interval_cases k <;> decide +kernel
  | pendingStep b i e _ =>
    rcases e with rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem histories (u x : St) (n : ℕ) :
    Motion u n x ↔ ∃ p, History u n p x := by
  constructor
  · intro h
    induction h with
    | start a => exact ⟨_,History.start a⟩
    | gate _ m ih =>
      obtain ⟨p,a⟩ := ih
      exact ⟨_,History.gate a m⟩
    | cross _ e ih =>
      obtain ⟨p,a⟩ := ih
      exact ⟨_,local_cross a ((permission (forecast a)).mp e)⟩
  · rintro ⟨p,h⟩
    induction h with
    | start a => exact Motion.start a
    | gate _ m ih => exact Motion.gate ih m
    | cross a e ih =>
      exact Motion.cross ih ((permission (forecast a)).mpr ((local_criterion a).mpr ⟨rfl,e⟩))

theorem count_turns {u x : St} {n : ℕ} (h : Motion u n x) :
    (held x ∨ Settles x) ∧ (∃ v, EndsAt x v) ∧
    ∀ v, EndsAt x v → (x.1,v) = knock^[n] u := by
  obtain ⟨_,a⟩ := (histories _ _ _).mp h
  exact arbitrary_crossings a

theorem no_blank {u x : St} {n : ℕ} (h : Motion u n x) (e : permits x) :
    ¬ canLoop (CompletionStudy.flip x) := by
  obtain ⟨_,a⟩ := (histories _ _ _).mp h
  exact excludes _ ((local_criterion a).mp ((permission (forecast a)).mp e)).2

theorem actual_overlap :
    Motion z0 2 (again z0 3) ∧ ¬ held (pulse 3 z0) :=
  ⟨(histories _ _ _).mpr ⟨_,early_history.1⟩,early_history.2⟩

/-- Both checks have content. The first can fail while the ring still
    distinguishes origins. The two schedules each catch a different loss. -/
theorem controls :
    (¬ uptake (again z0 3) ∧ passes (CompletionStudy.flip (again z0 3))) ∧
    (let y := again z0 1
     uptake (pulse 1 z0) ∧ applyList (probe true) y = applyList (probe true) (twin y) ∧
     applyList (probe false) y ≠ applyList (probe false) (twin y)) ∧
    (let y := again z0 2
     uptake (pulse 2 z0) ∧ applyList (probe false) y = applyList (probe false) (twin y) ∧
     applyList (probe true) y ≠ applyList (probe true) (twin y)) := by
  decide +kernel

end PhaseRetention
