/-
name: APFSEO_If_a_contact_crosses_a_ring_only_when_that_ring_is_ready_then_a_ring_that_is_ready_sends_nothing_back_and_one_crossing_by_the_contact_takes_it_one_knock_on
title: If a contact crosses a ring only when that ring is ready, then a ring that is ready sends nothing back, and one crossing by the contact takes it one knock on
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does one turn change another?" (Closet apf-seo/time-contact-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. criterion, quiet_sender, change_flag: a ready ring asks for no crossing itself.
 2. transfer, receiving: one way at a time, and the way back opens only after.
 3. launch, window: on a first turn a ring is ready when done, or one change before it from two of the four starts.
note: The contact is the one of row 4086. That a ring is crossed only when ready is supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheContactOfTwoRingsThatAsksByDriveAndOutputsAndARingThatIsReadyForIt
import Theorems.Thm_APFSEO_A_return_that_one_hold_gives_with_a_fixed_ring_for_reference_changes_nothing_or_is_half_a_turn_and_the_third_mark_re_enters_exactly_in_the_second_case
import Definitions.Def_APFSEO_AReturnThatOneHoldGivesForEverySettledStart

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

theorem criterion {v y : St} {n : ℕ} (m : Motion v n y) :
    receptive y ↔ enabled y = true := by
  obtain ⟨_,t⟩ := (histories _ _ _).mp m
  rw [← permission (forecast t)]
  exact ⟨fun h => (all_delays m h.1).mpr h.2,fun h => ⟨h.1,(all_delays m h.1).mp h⟩⟩

theorem quiet_sender (y : St) (e : enabled y = true) : pendingBit y = false := by
  have t : ∀ a b c d f : Bool, matchPairs a b c d f = true →
      (a != (!(c != f))) = false := by decide
  exact t _ _ _ _ _ e

theorem change_flag (y : St) : pendingBit (trigger y) = !pendingBit y := by
  have t : ∀ a b : Bool, ((!a) != b) = !(a != b) := by decide
  exact t _ _

/-- If the first ring sends and both directions satisfy the receiving criterion,
    the return channel is initially silent, then both flags are up. -/
theorem transfer {u v a b : St} {n k : ℕ} (ma : Motion u n a) (mb : Motion v k b)
    (send : pendingBit a = true) (h : protectedPair a b) :
    pendingBit b = false ∧ route (a,b) = (a,trigger b) ∧
    Motion v (k+1) (trigger b) ∧ pendingBit (trigger b) = true ∧
    ¬ protectedPair a (trigger b) := by
  have t := h.1 send
  have q := quiet_sender _ ((criterion mb).mp t)
  have f : pendingBit (trigger b) = true := by rw [change_flag,q]; rfl
  refine ⟨q,?_,Motion.cross mb ((all_delays mb t.1).mpr t.2),f,?_⟩
  · simp [route,relay,q,send]
  · intro r
    have d := quiet_sender _ ((criterion ma).mp (r.2 f))
    simp [d] at send

theorem receiving {v b : St} {k : ℕ} (mb : Motion v k b)
    {a : St} (send : pendingBit a = true) :
    protectedPair a b ↔ enabled b = true := by
  refine ⟨fun h => (criterion mb).mp (h.1 send),fun t => ⟨fun _ => (criterion mb).mpr t,?_⟩⟩
  simp [quiet_sender b t]

theorem launch (v : St) (a : held v) (k : ℕ) (hk : k ≤ 4) :
    Motion v 1 (pulse k v) :=
  (histories _ _ _).mpr ⟨_,gate_run (History.start a) a k hk⟩

theorem window (v : St) (a : held v) (k : ℕ) (hk : k ≤ 4) :
    receptive (pulse k v) ↔ k = 4 ∨ (k = 3 ∧ v.1 = true) := by
  rw [criterion (launch v a k hk)]
  rcases four v a with rfl|rfl|rfl|rfl <;> interval_cases k <;> decide

end ContactStudy
