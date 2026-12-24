/-
name: APFSEO_That_contact_is_one_free_wire_on_the_live_service_and_does_to_the_two_rings_just_what_it_says
title: That contact is one free wire on the live service, and does to the two rings just what it says
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does one turn change another?" (Closet apf-seo/time-contact-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. flipBit, inv, relayBit, relayGates, action: the wire, read cell by cell.
 2. live_contact, before_contact: with the task kept, after any part of a first turn on each ring.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheTwoRingsOfARoomAndTheContactPutToThem
import Theorems.Thm_APFSEO_If_a_contact_crosses_a_ring_only_when_that_ring_is_ready_then_a_ring_that_is_ready_sends_nothing_back_and_one_crossing_by_the_contact_takes_it_one_knock_on
import Definitions.Def_APFSEO_TheContactOfTwoRingsThatAsksByDriveAndOutputsAndARingThatIsReadyForIt

set_option autoImplicit false

set_option linter.unusedSimpArgs false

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

theorem flipBit (z : Mem) (a b : Expr) : see z (toggle a b) = (see z a != see z b) := by
  change (!((!(see z a || see z b)) || (!(!see z a || !see z b)))) = _
  cases see z a <;> cases see z b <;> rfl

theorem inv (z : Mem) (a : Expr) : see z (.cross a) = !see z a := rfl

-- Proof of the native action follows row 4097 with the local bank projections.

theorem relayBit (b : Bool) (r : Raw) : (b != r.1) = (relay b r).1 := by
  rcases r with ⟨a,z⟩
  cases b <;> cases a <;> rfl

theorem relayGates (b : Bool) (r : Raw) : (relay b r).2 = r.2 := by
  cases b <;> rfl

theorem action (s : Room) : rings (put s) = route (rings s) := by
  apply Prod.ext
  · apply Prod.ext
    · change see s.2 (toggle (request 11 15 19) (.var 2)) =
        (relay (pendingBit (rings s).2) (rings s).1).1
      rw [← relayBit]
      simp only [request,flipBit,inv]
      rfl
    · change (rings (put s)).1.2 = (relay (pendingBit (rings s).2) (rings s).1).2
      rw [relayGates]
      funext i
      fin_cases i <;> rfl
  · apply Prod.ext
    · change see s.2 (toggle (request 2 6 10) (.var 11)) =
        (relay (pendingBit (rings s).1) (rings s).2).1
      rw [← relayBit]
      simp only [request,flipBit,inv]
      rfl
    · change (rings (put s)).2.2 = (relay (pendingBit (rings s).1) (rings s).2).2
      rw [relayGates]
      funext i
      fin_cases i <;> rfl

theorem live_contact (p : Active C hr x w s) :
    Active C hr x (w.append (wireAt contact)) (put s) := by
  have e : (put s).2.1 = s.2.1 := by funext i; fin_cases i <;> rfl
  have h : lit (put s).2 = true := by rw [ReentryStudy.lit,e]; exact p.2
  refine ⟨applyWire p.1 _ ?_,h⟩
  have a := (Bool.and_eq_true _ _).mp h
  intro i
  fin_cases i
  · exact a.1
  · exact a.2

theorem before_contact (p : Active C hr x w s) (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) :
    let t := actW s ((launchAt i).map (wire 0))
    let u := actW t ((launchAt j).map (wire 1))
    rings u = (pulse i (bank s.2 0),pulse j (bank s.2 1)) := by
  have q := (all_prefixes p ((launchAt i).map (wire 0))).2
  dsimp only [rings]
  rw [bank_list q,bank_list q]
  simp only [if_neg (show (1 : Fin 2) ≠ 0 by decide),if_pos rfl]
  rw [bank_list p,bank_list p]
  apply Prod.ext
  · interval_cases i <;> rfl
  · interval_cases j <;> rfl

end ContactStudy
