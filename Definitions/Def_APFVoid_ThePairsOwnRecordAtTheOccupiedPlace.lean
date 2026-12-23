/-
name: APFVoid_ThePairsOwnRecordAtTheOccupiedPlace
title: The pair's own record at the occupied place
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 pairKey: the record of the opposed pair.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFPaper6_the_record_of_the_mark_of_the_pair_is_a_recorded_relation
import Theorems.Thm_APFOne_in_the_one_world_what_can_be_found_in_turn_from_the_occupants_tie_is_joint_by_the_tie_and_the_one_world_meets_every_declared_form
import Definitions.Def_APFVoid_TwoRequestsServedInARowAndWhatIsSaved
import Theorems.Thm_APFVoid_on_the_original_family_K1s_table_is_the_saving_when_two_requests_are_served_in_a_row_and_it_can_be_read_from_which_trials_still_fit

set_option autoImplicit false

namespace Astra.RelationAtK1

open APFPaper1.Continuation APFPaper6 APFPaper6.TiedGrid APFOne

open APFOne.TicksBeforePair (site)

open Astra.FamilyNecessity310 (Index key needs serves keeper)

open Astra.JointRequestK1 (request serial readPrice table)

open APFOne.OccupiedFlight (charge)

abbrev pairKey : Rec gTwo := .inl (TiedGrid.pairRec (0,0) site false)

end Astra.RelationAtK1
