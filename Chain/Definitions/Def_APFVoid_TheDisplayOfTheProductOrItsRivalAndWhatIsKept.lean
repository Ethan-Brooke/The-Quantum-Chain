/-
name: APFVoid_TheDisplayOfTheProductOrItsRivalAndWhatIsKept
title: The display of the product or its rival, and what is kept
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 row, table, display: the wire that shows either reading by heading. store, out, finished, kept: the word and the room with it shown, and after the keeper. answers: the eighteen inner values.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheWordAndTheRoomAtTheThreeStopsAndTheWholeTaskProfile
import Theorems.Thm_APFVoid_at_the_three_stops_of_one_prepared_word_the_whole_original_task_reads_the_same_so_no_decoder_of_the_task_gives_the_first_two_values

set_option autoImplicit false

namespace Astra.DutyReaders316

open LawsOfForm APFOne APFPaper1.Continuation APFSib.JointSheets

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Meet317 (Local Lead wireAt runAt see)

open Astra.ExchangeMates316 Astra.SumKeeper316 Astra.KnockAfterKeeper316

open Astra.CommonRead316 Astra.HeldCross316 Astra.Interactions316

open Astra.DutyTrace316 Astra.DutyRooms316

def row (h : Fin 4) (d : Bool) : Fin 6 :=
  if h = lamp (leftSign,rightSign) then 0 else if h = lamp (move false east) then 1 else
  if h = lamp west then (if d then 2 else 3) else (if d then 4 else 5)

def table (alt : Bool) (j : Fin 18) (d : Bool) (h : Fin 4) :=
  decide (reader alt (array (representatives (row h d))) =
    headings ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩)

def display (alt : Bool) : Lead := (fun _ => .cross .blank,fun j =>
  SettingOnly316.mux (Gate.pin 16).expr (askGate (table alt j true)).expr (askGate (table alt j false)).expr)

def store (alt : Bool) (w : Local) := (watched true w).append (wireAt (display alt))

def out (alt : Bool) (s : Room) := runAt (display alt) (endRoom true s)

def finished (alt : Bool) (w : Local) := (store alt w).append keeper

def kept (alt : Bool) (s : Room) := ServingMotion.finish (out alt s)

def answers (s : Room) (j : Fin 18) := value (s.2.2 j)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

end Astra.DutyReaders316
