/-
name: APFSEO_AWireThatCrossesAsSoonAsTheSignalAllows
title: A wire that crosses as soon as the signal allows
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: sense, autoWire, advanceOne. And a round otherwise.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheSignalMadeOfTheInputAndFourGates
import Theorems.Thm_APFSEO_On_those_histories_five_bits_of_the_present_ring_tell_exactly_when_the_next_crossing_is_safe_and_no_smaller_set_of_bits_does

set_option autoImplicit false

namespace CausalOrder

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

open APFMark.Inside (runWire thenWire)

open APFMark.Wired (one_wire_after_another_is_a_wire)

open WireCheck (G Mem Wire2 see mux branch)

open ReentryStudy (gate lit)

def sense (i : Fin 2) : LawsOfForm.Expr :=
  let base := 2 + 9*i.val
  branch (.var base) fun a => branch (.var (base+3)) fun b =>
  branch (.var (base+4)) fun c => branch (.var (base+7)) fun d =>
  branch (.var (base+8)) fun e =>
    if matchPairs a b c d e then .cross .blank else .blank

def autoWire (i : Fin 2) : Wire2 :=
  (fun k => .var k.val,fun j => branch (sense i) fun b =>
    if b then (feedbackAt i).2 j else (refreshAt i).2 j)

def advanceOne (x : St) := move (enabled x) x

end CausalOrder
