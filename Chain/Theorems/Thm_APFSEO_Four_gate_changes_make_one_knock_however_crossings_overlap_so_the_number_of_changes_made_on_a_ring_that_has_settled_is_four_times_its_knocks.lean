/-
name: APFSEO_Four_gate_changes_make_one_knock_however_crossings_overlap_so_the_number_of_changes_made_on_a_ring_that_has_settled_is_four_times_its_knocks
title: Four gate changes make one knock however crossings overlap, so the number of changes made on a ring that has settled is four times its knocks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. consumes_one, adds_four: what is left to do.
 2. meter_zero, meter_cross, meter_gate, meter_relay, meter_launch, meter_end: the count along a run.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheGatesThatStillDifferFromTheEndAndTheCountOfChanges
import Theorems.Thm_APFSEO_With_the_contact_tried_after_every_change_two_rings_never_settle_with_both_third_marks_drawn_whichever_gates_go
import Definitions.Def_APFSEO_RunsThatMissTheContactOnlyWhereNothingWaitsAndTheEndsThatAreShutOut

set_option autoImplicit false

namespace SerialContact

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

open ContactStudy (Rings pendingBit allow checkedRoute trigger relay receptive reached)

theorem consumes_one {x z : St} {p : Bool} (h : Follow p x z) :
    ∀ i, eightStep x.1 x.2 i ≠ x.2 i →
      remaining (changeOne x i) z + 1 = remaining x z := by
  cases h with
  | rest a => rcases four _ a with rfl|rfl|rfl|rfl <;> decide +kernel
  | @normal u k a hk =>
    rcases four u a with rfl|rfl|rfl|rfl <;> interval_cases k <;> decide +kernel
  | pendingStep b i e _ => rcases e with rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem adds_four {x z : St} {p : Bool} (h : Follow p x z) :
    enabled x = true → remaining (trigger x) (knock z) = remaining x z + 4 := by
  cases h with
  | rest a => rcases four _ a with rfl|rfl|rfl|rfl <;> decide +kernel
  | @normal u k a hk =>
    rcases four u a with rfl|rfl|rfl|rfl <;> interval_cases k <;> decide +kernel
  | pendingStep b i e _ => rcases e with rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem meter_zero (u : St) (h : held u) : meter u 0 u := by
  exact ⟨0,Motion.start h,by simp [remaining]⟩

theorem meter_cross {u a : St} {k : ℕ} (h : meter u k a) (e : enabled a = true) :
    meter u k (trigger a) := by
  obtain ⟨n,m,t⟩ := h
  obtain ⟨_,f⟩ := (histories _ _ _).mp m
  have r := forecast f
  refine ⟨n+1,Motion.cross m ((permission r).mpr e),?_⟩
  rw [Function.iterate_succ_apply',adds_four r e]
  omega

theorem meter_gate {u a : St} {k : ℕ} (h : meter u k a) (i : Fin 8)
    (d : eightStep a.1 a.2 i ≠ a.2 i) : meter u (k+1) (changeOne a i) := by
  obtain ⟨n,m,t⟩ := h
  obtain ⟨_,f⟩ := (histories _ _ _).mp m
  have r := consumes_one (forecast f) i d
  refine ⟨n,Motion.gate m (gate_change a i d),?_⟩
  omega

theorem meter_relay {u a : St} {k : ℕ} (h : meter u k a) (b : St) :
    meter u k (relay (allow b a) a) := by
  cases e : allow b a with
  | false => exact h
  | true =>
    have m := h.choose_spec.1
    exact meter_cross h ((ContactStudy.criterion m).mp ((ContactStudy.exact_allow m).mp e).2)

theorem meter_launch {u : St} (h : held u) : meter u 0 (trigger u) := by
  apply meter_cross (meter_zero _ h)
  rcases four _ h with rfl|rfl|rfl|rfl <;> decide

theorem meter_end {u a : St} {k : ℕ} (h : meter u k a) (q : held a) :
    k % 4 = 0 ∧ a = knock^[k/4] u := by
  obtain ⟨n,m,t⟩ := h
  obtain ⟨_,r⟩ := (histories _ _ _).mp m
  have e := CausalOrder.at_rest (forecast r) q
  rw [← e] at t
  have z : remaining a a = 0 := by simp [remaining]
  rw [z] at t
  rw [show k / 4 = n by omega]
  exact ⟨by omega,e⟩

end SerialContact
