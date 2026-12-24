/-
name: APFVoid_TheLineOfFourPlacesWrittenInTheInnerMarks
title: The line of four places written in the inner marks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: phase, box, unbox, pack, unpack, tab, test, changeAt, halt, check, put, init, placed, finish. And the words of a trial and of the stop.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AWireForAnyQuestionOfTheInnerMarksAndAnyChangeOfThem
import Definitions.Def_APFVoid_FourPlacesInALineAndATrialAtOneEdgeOfIt
import Theorems.Thm_APFVoid_Any_yes_or_no_of_the_eighteen_inner_marks_and_any_change_of_them_is_one_original_wire_and_one_listed_read_at_the_three_original_keys
import Theorems.Thm_APFVoid_Four_places_in_a_line_with_two_choices_of_the_next_meeting_at_the_fork_meet_all_four_pairs_in_just_four_steps_whichever_choice_is_made

set_option autoImplicit false

noncomputable section

namespace Astra.LineWire096

open APFPaper1.Continuation APFOne LawsOfForm

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Interface149 (eight)

open EmissionMultiplicity (W source kept)

open Line096 Crossings096 Crossings096.Tile

open JointFlight096 (Slot laps)

open JointReading096 (finalRoom)

open NativeGuard096 (Data data ask output law writes fee)

def phase (s : Seat) := s.getD 0

def box (x : Card) : Fin 4 → Bool :=
  ![face x,(payload x).isSome,eight (phase (payload x)) 3,eight (phase (payload x)) 7]

def unbox (f p u v : Bool) : Card :=
  let x : TwoInputs096.Phase := if u then (if v then 1 else 0) else (if v then 2 else 3)
  (if f then L else R) (if p then some x else none)

def pack (t : Line) : Data :=
  ![box t.a 0,box t.a 1,box t.a 2,box t.a 3,box t.b 0,box t.b 1,box t.b 2,box t.b 3,
    box t.c 0,box t.c 1,box t.c 2,box t.c 3,box t.d 0,box t.d 1,box t.d 2,box t.d 3,false,false]

def unpack (d : Data) : Line := ⟨unbox (d 0) (d 1) (d 2) (d 3),unbox (d 4) (d 5) (d 6) (d 7),
    unbox (d 8) (d 9) (d 10) (d 11),unbox (d 12) (d 13) (d 14) (d 15)⟩

def tab (s : Room) := unpack (data s)

def test (u : Try) (d : Data) := permits (unpack d) u

def changeAt (i : Edge) (d : Data) := pack (swap (unpack d) i)

def halt (d : Data) := stop (unpack d)

def check (u : Try) : W := ask (test u) (changeAt u.1)

def put (s : Room) (u : Try) := output (test u) (changeAt u.1) s

def init (t : Line) : W := ask (fun _ => true) (fun _ => pack t)

def placed (s : Room) (t : Line) := output (fun _ => true) (fun _ => pack t) s

def finish : W := (ask halt id).append HeldRoute096.clean

end Astra.LineWire096
