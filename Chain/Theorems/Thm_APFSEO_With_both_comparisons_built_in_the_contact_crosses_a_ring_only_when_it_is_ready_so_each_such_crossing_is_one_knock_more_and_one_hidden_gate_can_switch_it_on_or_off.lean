/-
name: APFSEO_With_both_comparisons_built_in_the_contact_crosses_a_ring_only_when_it_is_ready_so_each_such_crossing_is_one_knock_more_and_one_hidden_gate_can_switch_it_on_or_off
title: With both comparisons built in, the contact crosses a ring only when it is ready, so each such crossing is one knock more, and one hidden gate can switch it on or off
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does one turn change another?" (Closet apf-seo/time-contact-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. exact_allow, update: the guard and the count.
 2. pass_expr, guarded_action, live_guarded: as one free wire.
 3. hidden_switch: two rooms alike to the plain contact.
note: The guard on the contact and when it is tried are supplied. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheGuardedContactAsARuleAndAsAWire
import Theorems.Thm_APFSEO_Whether_a_ring_is_ready_does_not_show_in_its_drive_and_two_outputs_but_it_shows_in_two_comparisons_the_outer_pair_of_gates_and_the_pair_one_gate_inward
import Theorems.Thm_APFSEO_That_contact_is_one_free_wire_on_the_live_service_and_does_to_the_two_rings_just_what_it_says
import Definitions.Def_APFSEO_WhatTheContactSeesOfARingAndTheComparisonOneGateInward
import Definitions.Def_APFSEO_TheTwoRingsOfARoomAndTheContactPutToThem

set_option autoImplicit false

namespace ContactStudy

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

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

open Seeker.Prediction312 (respects)

open Seeker.Fiber220 (toggle)

open WireCheck (see)

theorem exact_allow {a b v : St} {k : ℕ} (mb : Motion v k b) :
    allow a b = true ↔ pendingBit a = true ∧ receptive b := by
  rw [two_comparisons mb]
  simp [allow]

theorem update {u v a b : St} {n k : ℕ} (ma : Motion u n a) (mb : Motion v k b) :
    Motion v (k + if allow a b then 1 else 0) (relay (allow a b) b) ∧
    (allow a b = true → allow b a = false ∧
      checkedRoute (a,b) = route (a,b) ∧
      checkedRoute (route (a,b)) = route (a,b)) := by
  cases e : allow a b with
  | false => exact ⟨mb,fun h => Bool.noConfusion h⟩
  | true =>
    obtain ⟨r,t⟩ := (exact_allow mb).mp e
    have q := quiet_sender _ ((criterion mb).mp t)
    have h : protectedPair a b := ⟨fun _ => t, by simp [q]⟩
    obtain ⟨_,g,m,f,_⟩ := transfer ma mb r h
    have d : allow b a = false := by simp [allow,q]
    refine ⟨m,fun _ => ⟨d,?_,?_⟩⟩
    · rw [g]
      simp [checkedRoute,e,d,relay]
    · rw [g]
      simp [checkedRoute,allow,f,r,relay]

theorem pass_expr (z : Mem) (a b c : Expr) :
    see z (passExpr a b c) = (see z a && !(see z b || see z c)) := by
  change (!(!see z a || (see z b || see z c))) = _
  cases see z a <;> cases see z b <;> cases see z c <;> rfl

theorem guarded_action (s : Room) : rings (guardedPut s) = checkedRoute (rings s) := by
  apply Prod.ext
  · apply Prod.ext
    · change see s.2 (toggle (permitFromB) (.var 2)) =
        (relay (allow (rings s).2 (rings s).1) (rings s).1).1
      rw [← relayBit]
      simp only [permitFromB,pass_expr,request,flipBit,inv]
      rfl
    · change (rings (guardedPut s)).1.2 = (relay (allow (rings s).2 (rings s).1) (rings s).1).2
      rw [relayGates]
      funext i
      fin_cases i <;> rfl
  · apply Prod.ext
    · change see s.2 (toggle (permitFromA) (.var 11)) =
        (relay (allow (rings s).1 (rings s).2) (rings s).2).1
      rw [← relayBit]
      simp only [permitFromA,pass_expr,request,flipBit,inv]
      rfl
    · change (rings (guardedPut s)).2.2 = (relay (allow (rings s).1 (rings s).2) (rings s).2).2
      rw [relayGates]
      funext i
      fin_cases i <;> rfl

theorem live_guarded (p : Active C hr x w s) :
    Active C hr x (w.append (wireAt guardedContact)) (guardedPut s) := by
  have e : (guardedPut s).2.1 = s.2.1 := by funext i; fin_cases i <;> rfl
  have h : lit (guardedPut s).2 = true := by rw [ReentryStudy.lit,e]; exact p.2
  refine ⟨applyWire p.1 _ ?_,h⟩
  have a := (Bool.and_eq_true _ _).mp h
  intro i
  fin_cases i
  · exact a.1
  · exact a.2

theorem hidden_switch :
    let a := pulse 1 z2
    let b := pulse 2 z2
    let c := pulse 3 z2
    route (a,b) = (a,trigger b) ∧ route (a,c) = (a,trigger c) ∧
    checkedRoute (a,b) = (a,b) ∧ checkedRoute (a,c) = (a,trigger c) := by decide

end ContactStudy
