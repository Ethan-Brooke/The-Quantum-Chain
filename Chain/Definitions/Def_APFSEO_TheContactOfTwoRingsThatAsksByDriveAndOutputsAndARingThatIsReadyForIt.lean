/-
name: APFSEO_TheContactOfTwoRingsThatAsksByDriveAndOutputsAndARingThatIsReadyForIt
title: The contact of two rings that asks by drive and outputs and a ring that is ready for it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does one turn change another?" (Closet apf-seo/time-contact-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Raw, Rings, trigger, pendingBit, relay, route, request, contact, receptive, protectedPair. Ready: it wakes, and opposite starts stay apart for all delays.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_AConditionalTurnOnTheHeldRingAndItsTwoOppositePairs
import Definitions.Def_APFSEO_AReturnThatOneHoldGivesForEverySettledStart
import Theorems.Thm_APFSEO_A_return_that_one_hold_gives_with_a_fixed_ring_for_reference_changes_nothing_or_is_half_a_turn_and_the_third_mark_re_enters_exactly_in_the_second_case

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

abbrev Raw := St

abbrev Rings := St × St

abbrev trigger := CompletionStudy.flip

-- The following five definitions are verbatim from Seeker 342, bank row 4086.

def pendingBit (r : Raw) : Bool := r.1 != (!(r.2 3 != r.2 7))

def relay (b : Bool) (r : Raw) : Raw := if b then trigger r else r

def route (u : Rings) : Rings :=
  (relay (pendingBit u.2) u.1,relay (pendingBit u.1) u.2)

def request (d i j : ℕ) : Expr := toggle (.var d) (.cross (toggle (.var i) (.var j)))

/-- One fixed wire. Only pins 0 and 9 may change. All sixteen internal
    gates are copied literally. Both tests see the incoming row. -/
def contact : Wire twoModulators.dims :=
  (fun j => .var j.val,fun j =>
    if j.val = 0 then toggle (request 11 15 19) (.var 2)
    else if j.val = 9 then toggle (request 2 6 10) (.var 11)
    else .var (2+j.val))

/-- A request lands on a receiver if it wakes a quiet input gate and
    still allows the two reflected origins to be discriminated at all delays. -/
def receptive (y : St) := uptake y ∧ recoverable (trigger y)

def protectedPair (a b : St) :=
  (pendingBit a = true → receptive b) ∧ (pendingBit b = true → receptive a)

end ContactStudy
