/-
name: APFSEO_ARunOfSingleGateChangesAsARunOfWires
title: A run of single gate changes as a run of wires
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: leftPart, leftMask, tap, Cut, tick, initial, trial. The first ring crossed, the second crossed, then the steps.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_OneGateChangeAtATimeOnTwoRingsWithTheContactAfterIt
import Theorems.Thm_APFSEO_Two_rings_that_change_one_gate_at_a_time_with_the_guarded_contact_tried_after_each_change_as_runs_that_can_be_joined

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

open ContactStudy (rings guardedContact guardedPut guarded_action live_guarded pre before_contact)
-- First-bank counterpart of CausalOrder.mask and masked.

def leftPart (b : Bool) : Lead := if b then refreshAt 0 else idle

def leftMask (q : Fin 8 → Bool) : Lead :=
  (idle.1,fun j => if h : 1 ≤ j.val ∧ j.val < 9 then
    (leftPart (q ⟨j.val - 1,by omega⟩)).2 j else idle.2 j)

def tap (c : Click) : Lead :=
  let q := fun i : Fin 8 => decide (i = c.2.1)
  if c.1 = 0 then leftMask q else mask q

abbrev Cut := Local × Room

def tick (v : Cut) (c : Click) : Cut :=
  let f := gate (tap c)
  let w' := v.1.append (wireAt f)
  let s' := runAt f v.2
  if c.2.2 then (w',s') else (w'.append (wireAt guardedContact),guardedPut s')

def initial (v : Cut) : Cut := (v.1.append (appendW (pre 0 0)),actW v.2 (pre 0 0))

def trial (w : Local) (s : Room) (l : List Click) : Cut :=
  l.foldl tick (initial (w,s))

end SerialContact
