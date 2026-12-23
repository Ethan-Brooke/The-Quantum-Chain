/-
name: APFSEO_OneGateChangeAtATimeOnTwoRingsWithTheContactAfterIt
title: One gate change at a time on two rings with the contact after it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Click, changeOne, localStep, moves, advance, run, valid, misses, path, fire, hub. A step may be marked as having missed the contact.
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

/-- The last bit denotes one omitted check. Every step requires a real
    change at the named gate. There are no further external drive changes. -/
abbrev Click := Fin 2 × Fin 8 × Bool

def changeOne (a : St) (i : Fin 8) : St :=
  (a.1,fun j => if j = i then eightStep a.1 a.2 j else a.2 j)

def localStep (u : Rings) (c : Click) : Rings :=
  if c.1 = 0 then (changeOne u.1 c.2.1,u.2) else (u.1,changeOne u.2 c.2.1)

def moves (u : Rings) (c : Click) : Bool :=
  let a := if c.1 = 0 then u.1 else u.2
  eightStep a.1 a.2 c.2.1 != a.2 c.2.1

def advance (u : Rings) (c : Click) : Rings :=
  if c.2.2 then localStep u c else checkedRoute (localStep u c)

def run (u : Rings) (l : List Click) := l.foldl advance u

def valid (u : Rings) : List Click → Bool
  | [] => true
  | c :: l => moves u c && valid (advance u c) l

def misses : List Click → ℕ
  | [] => 0
  | c :: l => (if c.2.2 then 1 else 0) + misses l

def path (u v : Rings) (n : ℕ) :=
  ∃ l, valid u l = true ∧ misses l = n ∧ run u l = v

def fire (u : Rings) : Rings := (trigger u.1,trigger u.2)

def hub : Rings := fire (z2,z2)

end SerialContact
