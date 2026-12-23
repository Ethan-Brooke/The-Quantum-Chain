/-
name: APFSEO_Whether_a_ring_is_ready_does_not_show_in_its_drive_and_two_outputs_but_it_shows_in_two_comparisons_the_outer_pair_of_gates_and_the_pair_one_gate_inward
title: Whether a ring is ready does not show in its drive and two outputs, but it shows in two comparisons, the outer pair of gates and the pair one gate inward
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does one turn change another?" (Closet apf-seo/time-contact-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. blind, hidden, gate_two, gate_six, missing_information: one hidden gate decides.
 2. sender_window, synchronized: when a ring asks; two rings in step never do so to effect.
 3. pair_checks, two_comparisons: the test in two comparisons.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhatTheContactSeesOfARingAndTheComparisonOneGateInward
import Theorems.Thm_APFSEO_If_a_contact_crosses_a_ring_only_when_that_ring_is_ready_then_a_ring_that_is_ready_sends_nothing_back_and_one_crossing_by_the_contact_takes_it_one_knock_on
import Definitions.Def_APFSEO_TheContactOfTwoRingsThatAsksByDriveAndOutputsAndARingThatIsReadyForIt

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

theorem blind (a b : St) (h : visible a = visible b) : pendingBit a = pendingBit b := by
  simp only [visible,Prod.mk.injEq] at h
  rw [pendingBit,pendingBit,h.1,h.2.1,h.2.2]

theorem hidden (z : St) (h : held z) (i : Fin 8) (k : ℕ) (small : k < 4)
    (a : visible (pulse k z) = visible (pulse (k+1) z))
    (b : pendingBit (pulse k z) = false)
    (c : (pulse k z).2 i ≠ (pulse (k+1) z).2 i)
    (d : ∀ j, j ≠ i → (pulse k z).2 j = (pulse (k+1) z).2 j)
    (e : uptake (pulse k z)) (f : enabled (pulse k z) = false)
    (g : enabled (pulse (k+1) z) = true) : edge z i k := by
  refine ⟨a,b,c,d,e,?_,(criterion (launch _ h _ small)).mpr g⟩
  intro p
  have q := (criterion (launch _ h k (by omega))).mp ⟨e,p⟩
  simp [f] at q

theorem gate_two : edge z2 2 2 := by
  apply hidden <;> decide

theorem gate_six : edge z3 6 3 := by
  apply hidden <;> decide

/-- Even the drive and both output values together cannot decide whether an
    incoming request preserves the origin, on ordinary single-turn histories. -/
theorem missing_information :
    ¬ ∃ f : Bool × Bool × Bool → Prop, ∀ z, held z → ∀ k : ℕ, k ≤ 4 →
      (f (visible (pulse k z)) ↔ receptive (pulse k z)) := by
  rintro ⟨f,h⟩
  have a := h z2 (by decide) 2 (by decide)
  have b := h z2 (by decide) 3 (by decide)
  obtain ⟨r,_,_,_,_,u,v⟩ := gate_two
  rw [r] at a
  exact u (a.mp (b.mpr v)).2

theorem sender_window (z : St) (h : held z) (k : ℕ) (small : k ≤ 4) :
    pendingBit (pulse k z) = true ↔
      k < 2 ∨ (k = 2 ∧ z ≠ z2) ∨ (k = 3 ∧ z = z1) := by
  rcases four z h with rfl|rfl|rfl|rfl <;> interval_cases k <;> decide

/-- A matched pair sampled at the same point can never send a
    nontrivial, phase-preserving request across this contact. -/
theorem synchronized {a u : St} {n : ℕ} (m : Motion u n a) :
    protectedPair a a ↔ pendingBit a = false := by
  constructor
  · intro p
    cases h : pendingBit a with
    | false => rfl
    | true => exact h.symm.trans (transfer m m h p).1
  · intro q
    simp [protectedPair,q]

theorem pair_checks {x z : St} {p : Bool} (h : Follow p x z) :
    enabled x = true ↔ pendingBit x = false ∧ inner x = false := by
  cases h with
  | rest a => rcases four _ a with rfl|rfl|rfl|rfl <;> decide
  | @normal u k a hk =>
    rcases four u a with rfl|rfl|rfl|rfl <;> interval_cases k <;> decide
  | pendingStep b i e _ =>
    rcases e with rfl|rfl|rfl|rfl <;> cases b <;> decide

theorem two_comparisons {u x : St} {n : ℕ} (m : Motion u n x) :
    receptive x ↔ pendingBit x = false ∧ inner x = false := by
  obtain ⟨_,t⟩ := (histories _ _ _).mp m
  exact (criterion m).trans (pair_checks (forecast t))

end ContactStudy
