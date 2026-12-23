/-
name: APFSEO_On_a_history_of_safe_crossings_either_order_keeps_two_opposite_starts_apart_exactly_when_the_next_crossing_is_allowed_and_the_paid_service_can_make_such_a_history
title: On a history of safe crossings either order keeps two opposite starts apart exactly when the next crossing is allowed, and the paid service can make such a history
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When do two update orders count as the same turn?" (Closet apf-seo/time-one-step-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. responds, flip_uptake, chooses: when it is not allowed the order alone fixes the end.
 2. wire_history, prepare_cut: every such history by free wires.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_For_a_ring_with_a_history_of_safe_crossings_and_a_waiting_input_gate_one_question_after_two_orders_tells_whether_two_opposite_starts_stay_apart_for_all_delays
import Theorems.Thm_APFSEO_When_two_mirror_orders_settle_a_ring_one_of_them_keeps_two_opposite_starts_apart_exactly_when_the_two_orders_agree_on_one_start
import Definitions.Def_APFSeeker_OneCrossingAndOneRound
import Definitions.Def_APFSEO_WhatARingComesToByOneOfTwoMirrorOrdersAfterACrossing

set_option autoImplicit false

namespace OneStep

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem responds {z u : St} {n : ℕ} (m : Motion u n z) (a : uptake z) (b : Bool) :
    faithful b z ↔ permits z := by
  have f := forecast_ready m a
  rw [phase_test f a,two_probes f,permits,and_iff_right (wakes a),and_iff_right a]

theorem flip_uptake {z : St} (a : uptake z) : uptake (twin z) := by
  obtain ⟨i,e,p,q⟩ := a
  have h : ∀ i : Fin 8, i = 0 ∨ i = 4 → perm i = 0 ∨ perm i = 4 := by decide
  have r : ∀ j, perm (perm j) = j := by decide
  refine ⟨perm i,h i e,?_,?_⟩
  · change eightStep z.1 (swapG z.2) (perm i) = swapG z.2 (perm i)
    rw [gate_symmetry,permutes,permutes,r]
    exact p
  · change eightStep (!z.1) (swapG z.2) (perm i) ≠ swapG z.2 (perm i)
    rw [gate_symmetry,permutes,permutes,r]
    exact q

theorem chooses {y z : St} (h : Follow true y z) (a : uptake y)
    (d : ¬ permits y) (b : Bool) :
    returnedBy b y = Blank362.target (!y.1) b := by
  have tab (t : St) (q : held t) (k : ℕ) (hk : k < 4) :
      uptake (pulse k t) → ¬ permits (pulse k t) →
      ∀ i, returnedBy i (pulse k t) = Blank362.target (!(pulse k t).1) i := by
    rcases OwnMotion.four t q with rfl|rfl|rfl|rfl <;> interval_cases k <;> decide +kernel
  cases h with
  | rest r =>
    exfalso
    apply d
    rcases OwnMotion.four _ r with rfl|rfl|rfl|rfl <;> decide +kernel
  | @normal t k p hk => exact tab t p k hk a d b
  | pendingStep c i e p =>
    rcases e with rfl|rfl|rfl|rfl
    · exact absurd rfl (p rfl)
    all_goals cases c <;> cases b <;> decide +kernel

theorem wire_history {u z : St} {n : ℕ} (m : Motion u n z)
    (p : Active C hr x w s) (e : bank s.2 1 = u) :
    ∃ l : List Lead, bank (actW s l).2 0 = bank s.2 0 ∧ bank (actW s l).2 1 = z := by
  induction m with
  | start _ => exact ⟨[],rfl,e⟩
  | @gate k y v _ d ih =>
    obtain ⟨l,r,t⟩ := ih
    obtain ⟨f,g⟩ := real_move (all_prefixes p l).2 y.1 y.2 v t d
    refine ⟨l ++ [selectMove y.2 v],?_⟩
    rw [act_append]
    exact ⟨f.trans r,g⟩
  | @cross k y _ _ ih =>
    obtain ⟨l,r,t⟩ := ih
    have lit := (all_prefixes p l).2.2
    have f := bank_step _ lit 1 0 true
    have g := bank_step _ lit 1 1 true
    rw [if_neg (by decide),r] at f
    rw [if_pos rfl,t] at g
    refine ⟨l ++ [wire 1 true],?_⟩
    rw [act_append]
    exact ⟨f,g⟩

/-- Produce an active trial from the original paid source. -/
theorem prepare_cut (p : paid C hr x w s) {u z : St} {n : ℕ} (m : Motion u n z)
    (e : bank s.2 1 = u) :
    ∃ l : List Lead, let t := actW s l
    Executes step (appendW l) s t ∧ charge (appendW l) = ∅ ∧
    Active C hr x (w.append (appendW l)) t ∧
    t.1 = s.1 ∧ bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = z := by
  obtain ⟨l,f,g⟩ := wire_history m (start_active p) e
  obtain ⟨r,h⟩ := all_prefixes (start_active p) l
  exact ⟨l,r,suffix_empty l,h,Blank362.grid s l,f,g⟩

end OneStep
