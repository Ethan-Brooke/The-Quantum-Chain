/-
name: APFSeeker_TwoOrdersInWhichNoStateComesTwice
title: Two orders in which no state comes twice
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 363 (Closet seeker/363), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: simple, cleanW, cleanEnd. As free wires.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_WhatTheOutputsShowAtACutAndWhetherAHoldFitsTheInspection
import Theorems.Thm_APFSeeker_No_one_hold_that_goes_with_the_common_knock_agrees_at_gate_three_with_that_inspection_on_both_a_paid_cut_and_the_same_cut_half_a_turn_on

set_option autoImplicit false

namespace Order363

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

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

/-- The second pair avoids even a single repeated drive/gate state.
    Same feedback slots, same multiset of symmetric refresh masks. -/
def simple (back : Bool) : List ℕ :=
  if back then [0,255, 0,46,204,221,51, 0,204,255,255,238,243]
  else         [0,255, 0,238,51,221,46, 0,204,243,204,255,255]

def cleanW (w : Local) (b : Bool) := w.append (appendW ((simple b).map instr))

def cleanEnd (s : Room) (b : Bool) := actW s ((simple b).map instr)

end Order363
