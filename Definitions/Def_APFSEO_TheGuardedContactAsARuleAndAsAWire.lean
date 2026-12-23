/-
name: APFSEO_TheGuardedContactAsARuleAndAsAWire
title: The guarded contact as a rule and as a wire
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does one turn change another?" (Closet apf-seo/time-contact-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: allow, checkedRoute, passExpr, permitFromA, permitFromB, guardedContact, guardedPut. It asks both comparisons of the ring that would be crossed.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhatTheContactSeesOfARingAndTheComparisonOneGateInward
import Definitions.Def_APFSEO_TheTwoRingsOfARoomAndTheContactPutToThem
import Theorems.Thm_APFSEO_Whether_a_ring_is_ready_does_not_show_in_its_drive_and_two_outputs_but_it_shows_in_two_comparisons_the_outer_pair_of_gates_and_the_pair_one_gate_inward
import Theorems.Thm_APFSEO_That_contact_is_one_free_wire_on_the_live_service_and_does_to_the_two_rings_just_what_it_says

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

/-- Candidate contact. The original sense of a request is unchanged.
    The destination tests its own outer and inner comparisons. -/
def allow (a b : St) : Bool := pendingBit a && !(pendingBit b || inner b)

def checkedRoute (u : Rings) : Rings :=
  (relay (allow u.2 u.1) u.1,relay (allow u.1 u.2) u.2)

def passExpr (send outer inside : Expr) : Expr :=
  .cross (.beside (.cross send) (.beside outer inside))

def permitFromA := passExpr (request 2 6 10) (request 11 15 19) (request 11 14 18)

def permitFromB := passExpr (request 11 15 19) (request 2 6 10) (request 2 5 9)

def guardedContact : Wire twoModulators.dims :=
  (fun j => .var j.val,fun j =>
    if j.val = 0 then toggle permitFromB (.var 2)
    else if j.val = 9 then toggle permitFromA (.var 11)
    else .var (2+j.val))

def guardedPut (s : Room) := runAt guardedContact s

end ContactStudy
