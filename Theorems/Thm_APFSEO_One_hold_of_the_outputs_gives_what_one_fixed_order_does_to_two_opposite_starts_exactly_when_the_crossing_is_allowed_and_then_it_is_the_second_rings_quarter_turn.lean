/-
name: APFSEO_One_hold_of_the_outputs_gives_what_one_fixed_order_does_to_two_opposite_starts_exactly_when_the_crossing_is_allowed_and_then_it_is_the_second_rings_quarter_turn
title: One hold of the outputs gives what one fixed order does to two opposite starts exactly when the crossing is allowed, and then it is the second rings quarter turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When do two update orders count as the same turn?" (Closet apf-seo/time-one-step-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. hold_injective, different_readings, necessary: a hold cannot bring two readings together.
 2. standard, turn_one, full_step: when it is allowed, the quarter turn does it.
 3. hold_iff: the criterion, for either order.
 4. held_twin, reflected_history, reflected_motion, from_settled, held_count, twin_count, path_result, reflects_knock: the steps.
note: That one hold should give it is a premise. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_OneHoldThatGivesTheResultOnAStartAndOnItsOpposite
import Theorems.Thm_APFSEO_When_two_mirror_orders_settle_a_ring_one_of_them_keeps_two_opposite_starts_apart_exactly_when_the_two_orders_agree_on_one_start
import Definitions.Def_APFSEO_WhatARingComesToByOneOfTwoMirrorOrdersAfterACrossing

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

open APFSib.HeldRingWorld (Hold)

open APFSib.MobiusOccupant.ContextHoldReach (Outs mono)

theorem hold_injective {n : ℕ} (h : Hold n) : Function.Injective h.act := by
  intro x y e
  funext ⟨i,j⟩
  obtain ⟨r,rfl⟩ := h.σ.surjective i
  have q := congrFun e (r,xor j (h.b r))
  cases a : h.b r <;> cases b : h.c r <;> cases j <;>
    simp [Hold.act,mono,a,b] at q <;> exact q

theorem held_twin (u : St) (a : held u) : held (twin u) := by
  rcases four u a with rfl|rfl|rfl|rfl <;> decide

theorem reflected_history {u x : St} {n : ℕ} {p : Bool} (h : History u n p x) :
    History (twin u) n p (twin x) := by
  induction h with
  | start a => exact History.start (held_twin _ a)
  | @gate k p x v _ m ih => exact History.gate (x := twin x) (v := swapG v) ih (twin_move m)
  | cross _ ok ih => exact History.cross ih (twin_return _ ok)

theorem reflected_motion {u x : St} {n : ℕ} (h : Motion u n x) :
    Motion (twin u) n (twin x) := by
  obtain ⟨p,e⟩ := (histories _ _ _).mp h
  exact (histories _ _ _).mpr ⟨p,reflected_history e⟩

theorem from_settled {u x : St} {n : ℕ} (h : Motion u n x) : held u := by
  induction h with
  | start a => exact a
  | gate _ _ ih => exact ih
  | cross _ _ ih => exact ih

theorem held_count (u : St) (hu : held u) (n : ℕ) : held (knock^[n] u) :=
  (all_counts u hu n).2

theorem twin_count (u : St) (hu : held u) (n : ℕ) :
    knock^[n] (twin u) = twin (knock^[n] u) := by
  rw [(PhaseRetention.opposite _ hu).1,(PhaseRetention.opposite _ (held_count _ hu n)).1]
  exact (Function.iterate_add_apply knock n 2 u).symm.trans
    ((congrArg (fun k => knock^[k] u) (Nat.add_comm n 2)).trans (Function.iterate_add_apply knock 2 n u))

theorem different_readings (r z : St) (h : held z) : pair r z ≠ pair r (twin z) := by
  intro e
  exact (PhaseRetention.opposite _ h).2.2 (congrFun e (1,false)).symm

theorem turn_one (r z : St) (h : held z) :
    RingExperiment.turn.act (pair r z) = pair r (knock z) := by
  obtain ⟨_,f,g⟩ := a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z h
  funext ⟨i,j⟩
  fin_cases i <;> cases j <;>
    simp [Hold.act,mono,RingExperiment.turn,pair,f,g]

theorem path_result (x : St) (b : Bool) :
    ∃ k, Path (CompletionStudy.flip x) k (returnedBy b x).2 := by
  have e (v : St) (l : List Selection) :
      (applyList l v).2 = Blank362.finish v.1 v.2 l := by
    induction l generalizing v with
    | nil => rfl
    | cons q t ih => exact ih (update q v)
  obtain ⟨k,r⟩ := mask_path (CompletionStudy.flip x) (schedule b)
  rw [e] at r
  exact ⟨k,r⟩

theorem full_step {u x z : St} {n : ℕ} (m : Motion u n x) (h : Follow true x z)
    (e : permits x) (b : Bool) : returnedBy b x = knock^[n+1] u := by
  have a := count_turns (Motion.cross m e)
  exact a.2.2 _ ⟨held_returns h b,path_result x b⟩

theorem necessary {r q x : St} {b : Bool} {f : Hold 2} (a : held q)
    (v : realizes r q x b f) : faithful b x := by
  intro e
  have d := v.1
  rw [e,← v.2] at d
  exact different_readings r q a (hold_injective f d)

theorem reflects_knock (q : St) (h : held q) : twin (knock q) = knock (twin q) := by
  rcases four q h with rfl|rfl|rfl|rfl <;> decide

theorem standard {u x z : St} {n : ℕ} (m : Motion u n x) (h : Follow true x z)
    (e : permits x) (r : St) (b : Bool) :
    realizes r (knock^[n] u) x b RingExperiment.turn := by
  have a := held_count u (from_settled m) n
  have j := full_step m h e b
  have k := full_step m h e (!b)
  rw [Function.iterate_succ_apply'] at j k
  unfold realizes
  rw [conjugate,j,k,reflects_knock _ a,turn_one r _ a,turn_one r _ (held_twin _ a)]
  exact ⟨rfl,rfl⟩

/-- The test is exactly existence of one original signed output action
    on the opposite pair for just one of the two schedules. -/
theorem hold_iff {u x z : St} {n : ℕ} (m : Motion u n x) (h : Follow true x z)
    (a : uptake x) (r : St) (b : Bool) :
    (∃ f, realizes r (knock^[n] u) x b f) ↔ permits x := by
  constructor
  · rintro ⟨f,v⟩
    have q := necessary (held_count u (from_settled m) n) v
    exact ⟨a,((two_probes h).mp ((phase_test h a b).mp q)).2⟩
  · exact fun e => ⟨_,standard m h e r b⟩

end OneStep
