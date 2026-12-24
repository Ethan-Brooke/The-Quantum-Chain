/-
name: APFSEO_ARingThatIsHighAndTwoRingsThatAreClearOfEachOther
title: A ring that is high and two rings that are clear of each other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: high, clearPair, exclusive, localPair. High: third mark drawn, drive in agreement.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_StatesReachedSafelyAndStatesOneBitAwayFromAFirstTurn
import Theorems.Thm_APFSEO_On_the_histories_of_safe_crossings_five_bits_tell_whether_a_ring_is_ready_but_if_any_one_bit_may_be_wrong_all_nine_are_needed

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

/-- A high output with its drive already in agreement. -/
def high (a : St) : Prop := pendingBit a = false ∧ a.2 3 = true

def clearPair (u : Rings) :=
  (high u.1 → pendingBit u.2 = false) ∧ (high u.2 → pendingBit u.1 = false)

def exclusive (u : Rings) := ¬(high u.1 ∧ high u.2)

def localPair (u : Rings) := reached u.1 ∧ reached u.2

end SerialContact
