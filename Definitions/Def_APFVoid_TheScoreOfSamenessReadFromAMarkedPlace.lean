/-
name: APFVoid_TheScoreOfSamenessReadFromAMarkedPlace
title: The score of sameness, read from a marked place
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 pins: the three places that vary. reportedValue: one or nought by a marked place. classScore: one if two preparations are of one class.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_five_class_contact_and_its_inverse_preserve_the_whole_served_history
import Theorems.Thm_APFSeeker_the_table_wire_is_free_on_the_whole_receiver_and_has_no_literal_two_sided_reverse
import Theorems.Thm_APFSeeker_the_cells_statements_for_matched_circuit_tests
import Theorems.Thm_APFSib_on_the_original_occupant_the_coupled_knock_keeps_the_two_cell_records_the_original_word_keeps_so_the_AT51_route_is_empty_and_the_drawn_cells_keep_every_reading

set_option autoImplicit false

namespace Astra.Terminal097

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter

open APFMark.Inside (Wire twoModulators)

open Seeker

open Seeker.RingTest (D)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Return304

open Seeker.Persistence307 (paid budget finish)

open Seeker.Original097 (joint97)

open Seeker.Five097 (packed97 bits97 raw97)

open Seeker.Derivation (flatFinish flatWrite)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

def pins : Finset (Fin 18) := {4, 13, 17}

/-- The numerical report reads the output stored by the comparison word. -/
def reportedValue (z : Room) : ℝ := if bits z 0 = true then 1 else 0

noncomputable def classScore (x y u v : D) : ℝ := by
  classical
  exact if joint97 x y = joint97 u v then 1 else 0

end Astra.Terminal097
