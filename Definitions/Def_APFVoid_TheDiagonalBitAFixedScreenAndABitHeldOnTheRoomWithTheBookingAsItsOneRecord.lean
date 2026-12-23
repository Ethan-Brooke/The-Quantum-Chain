/-
name: APFVoid_TheDiagonalBitAFixedScreenAndABitHeldOnTheRoomWithTheBookingAsItsOneRecord
title: The diagonal bit, a fixed screen, and a bit held on the room with the booking as its one record
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 diagonal: the bit that tells the middle histories apart. anchor, correction, screen, answer: the fixed screen and what it reads. stationary: the member that stays. lead, terminal: the wire and the question.
 held: held as installed, on the room, with the booking as the one record. ready: a booked room with a paid word to it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTwoMiddleHistoriesAndAReadingThatTheExchangeBlindDeliveryAllows
import Definitions.Def_APFVoid_ARunOfKnocksOfEitherMemberAndTheWireThatBringsBackTheHeadingFromItsLength
import Theorems.Thm_APFVoid_a_bit_held_at_both_middle_histories_along_one_knock_of_either_member_and_read_from_the_exchange_blind_delivery_does_not_tell_them_apart
import Theorems.Thm_APFVoid_after_any_finite_run_of_knocks_of_either_member_one_wire_fixed_by_its_length_brings_back_the_starting_heading_at_three_epsilon

set_option autoImplicit false

namespace Astra.HeldControl316

open LawsOfForm APFOne APFPaper1.Continuation APFSib.Basement

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead wireAt runAt see)

open Astra.SumKeeper316 Astra.ExchangeMates316 Astra.KnockAfterKeeper316

open Astra.CommonRead316 Astra.HeldCross316

def diagonal (a : Setting) := flag a.1 a.2

/-- A fixed terminal screen. Its calibration combines the extra contact at 16
    with a lookup of the current heading, independent of which member moved. -/
def anchor : Setting := (leftSign, leftSign)

def correction (j : Fin 4) : Bool :=
  (List.finRange 4).any fun k =>
    let a := (move false)^[k.val] anchor
    decide (lamp a = j) && (diagonal a != decide (k.val % 2 = 1))

def screen := xorGate (.pin 16) (askGate correction)

def answer (a : Setting) := screen.eval (bit true a.1 a.2)

def stationary (i : Bool) (a : Setting) := if i then a.1 else a.2

def lead (g : Gate) : Lead := (fun _ => .cross .blank,fun _ => g.expr)

def terminal (g : Gate) := (wireAt (lead g)).append (Astra.RawCrossed316.query 0)

/-- The one kept record in this instantiation of Way B is the original booking.
    The native words below also carry the entire paid task through each cut. -/
def held (F : Setting → Bool) (step : Room → Room) (s : Room) :=
  HeldOnD (fun _ : Unit => F ∘ CommonRead316.signs) (fun _ : Unit => booked) {()} step () s

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

def ready (C : NNReal) (hr : Respects C) (x z : Room) :=
  (∃ v : Local, paid C hr x v z) ∧ booked z

end Astra.HeldControl316
