/-
name: APFVoid_TheExchangeOfTheTwoBlocksOfInnerMarks
title: The exchange of the two blocks of inner marks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: pin, move, swap, word, whereAt, short. Each mark goes to one place.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AWireThatKeepsBothListedMarksAndSetsTheInnerOnes
import Definitions.Def_APFVoid_TheLoadFollowedByNeutralFlights
import Theorems.Thm_APFVoid_One_fixed_wire_copies_both_listed_marks_as_they_are_and_may_still_set_every_inner_mark_and_since_neither_side_can_ever_change_under_it_nothing_is_paid
import Theorems.Thm_APFVoid_Any_number_of_neutral_flights_after_the_load_keeps_every_inner_mark_and_clearing_after_four_of_them_leaves_the_same_room_as_four_empty_places

set_option autoImplicit false

noncomputable section

namespace Astra.PassBy096

open APFPaper1.Continuation APFOne LawsOfForm

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open JointReading096 (Family finalRoom grid)

open Intact096 (point path retain holds)

open NativeGuard096 (Data data)

open LineWire096 (tab unpack finish)

open Line096 (Line stop)

open Shield096 (out)

open Written096 (markedHere)

/-- Each input of the block permutation is a single existing pin. No signed
    gate, order list or contact inspection is used. -/
def pin : Fin 18 → Fin 18 :=
  ![8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7,16,17]

def move : Shield096.Setting := fun j => .var (2+(pin j).val)

def swap (t : Line) : Line := ⟨t.c,t.d,t.a,t.b⟩

def word (a b : Family) (n : ℕ) := (path a b n).append (Shield096.run move)

def whereAt (a b : Family) (n : ℕ) := out move (point a b n)

def short (a b : Family) := (word a b 4).append finish

end Astra.PassBy096
